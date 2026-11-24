import Fe.Sem.Machine

/-!
# Contract entry

What the compiler synthesizes around a contract's `init` and recv arms
(`crates/mir/src/runtime/synthetic.rs`), as language semantics, driven by the entry plan of the
serialized program.

* `runtime`: calldata shorter than a selector goes to the fallback arm, or reverts with no data;
  otherwise the selector, the first four bytes of calldata, picks the arm, and one no arm takes
  goes to the fallback arm or reverts with no data (`build_dispatch_root`).
* An arm's entry rejects call value unless the arm is payable (`emit_nonpayable_guard`),
  decodes the message with `core::contracts::decode_runtime_args`, runs the arm on the fields
  of the message its bindings take, and returns its result through the host's
  `ContractHost::return_value`, or halts with no data.
* `initEntry`: rejects call value unless `init` is payable; if `init` takes arguments, reverts
  with no data if the running code is shorter than the creation code's region, copies the bytes
  after it (the constructor arguments) into fresh memory and decodes them with
  `Decode::decode_payload`; runs `init` on the decoded fields.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

def nonPayable (host : Host ρ σ) : InterpM ρ σ Unit := do
  if (← liftHost (host.ctx .callValue)) != 0 then liftHost (Fe.M.revert ByteArray.empty)

/-- A reference to a fresh root object of the contract's root provider (`Evm`), which holds no
    data. -/
def rootObject (prog : Program) : InterpM ρ σ Value := do
  let ty ← expectSome "a contract with no root provider" prog.contract.runtime.rootProvider
  pure (.ref (.cell (← newCell (some (← emptyValue prog (prog.types.size + 1) ty))) []))

/-- The effect arguments the entry code passes `func` (an arm or `init`): each contract field it
    provides, where the field lies, and for one in a packed lane that a `mut` effect takes, a copy
    of the lane, which the entry stores back when the call returns
    (`docs/language/effects.md`; `synthetic.rs` passes each field as a reference). -/
def entryEffects (prog : Program) (host : Host ρ σ) (func : FuncId) :
    InterpM ρ σ (Array (Nat × Ref) × Array LaneCopy) := do
  let f ← expectSome s!"no function f{func}" prog.funcs[func]?
  let .body _ _ _ _ body := f.kind | malformed s!"{f.name} has no body"
  let mut effects := #[]
  let mut copies : Array (Nat × LaneCopy) := #[]
  for root in body.roots do
    if let .provider { provider, source := .contractField field, «mutable», .. } := root.kind then
      let r ← fieldRef prog host field
      if «mutable» && packedLane? r then
        match copies.find? (·.1 == field) with
        | some (_, copy) => effects := effects.push (provider, Ref.cell copy.cell [])
        | none =>
          let cell ← newCell (some (← loadRef prog host r root.ty))
          copies := copies.push (field, ⟨cell, r, root.ty⟩)
          effects := effects.push (provider, Ref.cell cell [])
      else effects := effects.push (provider, r)
  pure (effects, copies.map (·.2))

/-- The entry of a recv arm. -/
def armEntry (prog : Program) (host : Host ρ σ) (arm : ArmPlan) : InterpM ρ σ Empty := do
  if !arm.payable then nonPayable host
  let root ← rootObject prog
  let args ← match arm.decode with
    | some decode => do
      let .agg fields ← callFunc prog host decode #[root]
        | malformed s!"{arm.name}: decoded message is no struct"
      arm.argFields.mapM fun field => expectSome s!"{arm.name}: no field {field}" fields[field]?
    | none => pure #[]
  let (effects, held) ← entryEffects prog host arm.func
  let result ← callFunc prog host arm.func args effects held
  match arm.returnValue with
  | some returnValue => do
    let _ ← callFunc prog host returnValue #[root, result]
    malformed s!"{arm.name}: `return_value` returned"
  | none => liftHost (Fe.M.stop ByteArray.empty)

/-- The runtime entry: the entry of the arm the call's selector picks. -/
def runtime (prog : Program) (host : Host ρ σ) : InterpM ρ σ Empty := do
  let arms := prog.contract.runtime.arms
  let otherwise : InterpM ρ σ Empty := match arms.find? (·.fallback) with
    | some arm => armEntry prog host arm
    | none => liftHost (Fe.M.revert ByteArray.empty)
  if (← liftHost (host.ctx .callDataSize)) < 4 then otherwise
  else
    let selector := bytesNat (← liftHost (host.callDataRead 0 32)) / 2 ^ 224
    match arms.find? (fun arm => !arm.fallback && arm.selector == some selector) with
    | some arm => armEntry prog host arm
    | none => otherwise

/-- A `core::ptr::MemSpan` of `len` bytes at `addr`. -/
def spanValue (prog : Program) (ty : TypeId) (addr len : Nat) : InterpM ρ σ Value := do
  let info ← typeInfo prog ty
  match fieldTys info with
  | some #[ptrTy, lenTy] =>
    match (← typeInfo prog ptrTy).kind, (← typeInfo prog lenTy).kind with
    | .ptr .., .int .. => pure (.agg #[.ptr addr, .int len])
    | _, _ => unsupported s!"span of type {info.name}"
  | _ => unsupported s!"span of type {info.name}"

/-- The deployment entry: `init` on the constructor arguments, the bytes of the running code
    after its own region.  Returns the words of the immutable fields, which the deployed code
    holds after the runtime code. -/
def initEntry (prog : Program) (host : Host ρ σ) : InterpM ρ σ ByteArray := do
  let plan := prog.contract.init
  if !plan.payable then nonPayable host
  let args ← match plan.decode with
    | none => pure #[]
    | some decode => do
      let own ← liftHost (host.ctx .currentCodeRegionLen)
      let size ← liftHost (host.ctx .codeSize)
      if size < own then liftHost (Fe.M.revert ByteArray.empty)
      let len := size - own
      let tail ← liftHost (host.alloc len)
      liftHost (host.memWrite tail (← liftHost (host.codeRead own len)))
      let decoder ← callFunc prog host decode.decoderNew #[]
      let span ← spanValue prog decode.spanTy tail len
      -- `decode_payload` takes the decoder by `mut` access and the input by view.
      let .agg fields ← callFunc prog host decode.decodePayload #[decoder, span]
        | malformed "decoded constructor arguments are no tuple"
      pure fields
  if prog.contract.codeSlotCount > 0 then unsupported "immutable contract fields"
  let (effects, held) ← entryEffects prog host plan.func
  let _ ← callFunc prog host plan.func args effects held
  pure ByteArray.empty

end Fe.Sem
