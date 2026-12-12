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
  with no data if the running code is shorter than the creation code's region, and decodes the
  bytes after it (the constructor arguments) with `decode_from_bounded` from a
  `std::evm::CodeArgs` view of them, which reads them from the code where they lie; runs
  `init` on the decoded fields.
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
  pure (.ref (.cell (← newCell ty (some (← emptyValue prog (prog.types.size + 1) ty))) []))

/-- The effect arguments the entry code passes an arm or `init`, by provider: each contract
    field where it lies, as a reference (`synthetic.rs`'s `emit_entry_effect_args` makes a
    `MakeContractFieldRef` of each; no copy), and a root object, which holds no data. -/
def entryEffects (prog : Program) (host : Host ρ σ) (effects : Array EntryEffect) :
    InterpM ρ σ (Array (Nat × Ref)) :=
  effects.mapM fun effect => do
    match effect.source with
    | .contractField field => pure (effect.provider, ← fieldRef prog host field)
    | .rootProvider =>
      pure (effect.provider,
        .cell (← newCell effect.ty (some (← emptyValue prog (prog.types.size + 1) effect.ty))) [])
    | .usesParam _ => malformed s!"entry effect of provider {effect.provider}"

/-- The entry of a recv arm. -/
def armEntry (prog : Program) (host : Host ρ σ) (arm : ArmPlan)
    (runner : Runner ρ σ := run prog host) : InterpM ρ σ Empty := do
  if !arm.payable then nonPayable host
  let root ← rootObject prog
  let args ← match arm.decode with
    | some decode => do
      let .agg fields ← callFunc prog host decode #[root] (runner := runner)
        | malformed s!"{arm.name}: decoded message is no struct"
      arm.argFields.mapM fun field => expectSome s!"{arm.name}: no field {field}" fields[field]?
    | none => pure #[]
  let result ← callFunc prog host arm.func args (← entryEffects prog host arm.effects) runner
  match arm.returnValue with
  | some returnValue => do
    let _ ← callFunc prog host returnValue #[root, result] (runner := runner)
    malformed s!"{arm.name}: `return_value` returned"
  | none => liftHost (Fe.M.stop ByteArray.empty)

/-- The runtime entry: the entry of the arm the call's selector picks. -/
def runtime (prog : Program) (host : Host ρ σ) (runner : Runner ρ σ := run prog host) :
    InterpM ρ σ Empty := do
  let arms := prog.contract.runtime.arms
  let otherwise : InterpM ρ σ Empty := match arms.find? (·.fallback) with
    | some arm => armEntry prog host arm runner
    | none => liftHost (Fe.M.revert ByteArray.empty)
  if (← liftHost (host.ctx .callDataSize)) < 4 then otherwise
  else
    let selector := bytesNat (← liftHost (host.callDataRead 0 32)) / 2 ^ 224
    match arms.find? (fun arm => !arm.fallback && arm.selector == some selector) with
    | some arm => armEntry prog host arm runner
    | none => otherwise

/-- A `std::evm::CodeArgs` from `base`: a view of the running code from that offset on, which
    reads it through `.code` places, with no copy. -/
def codeArgsValue (prog : Program) (ty : TypeId) (base : Nat) : InterpM ρ σ Value := do
  let info ← typeInfo prog ty
  match oneField info with
  | some field =>
    match (← typeInfo prog field).kind with
    | .int .. => pure (.agg #[.int base])
    | _ => unsupported s!"code arguments of type {info.name}"
  | none => unsupported s!"code arguments of type {info.name}"

/-- The deployment entry: `init` on the constructor arguments, the bytes of the running code
    after its own region.  Returns the words of the immutable fields, which the deployed code
    holds after the runtime code (the deployed code is the runtime code region followed by
    them; the region's bytes are the host's). -/
def initEntry (prog : Program) (host : Host ρ σ) (runner : Runner ρ σ := run prog host) :
    InterpM ρ σ ByteArray := do
  let plan := prog.contract.init
  if !plan.payable then nonPayable host
  let args ← match plan.decode with
    | none => pure #[]
    | some decode => do
      let own ← liftHost (host.ctx .currentCodeRegionLen)
      let size ← liftHost (host.ctx .codeSize)
      if size < own then liftHost (Fe.M.revert ByteArray.empty)
      let input ← codeArgsValue prog decode.inputTy own
      let .agg fields ← callFunc prog host decode.decode #[input, .int 0, .int (size - own)] (runner := runner)
        | malformed "decoded constructor arguments are no tuple"
      plan.argFields.mapM fun field =>
        expectSome s!"init: no field {field} of the decoded arguments" fields[field]?
  -- The immutable fields' words: a buffer `init` leaves them in (`synthetic.rs` allocates it
  -- after decoding the arguments). While `init` runs, each immutable field is a cell that
  -- starts out as the zero of its type.
  let words := prog.contract.codeSlotCount * 32
  let buffer ← if words > 0 then liftHost (host.alloc words) else pure 0
  let effects ← plan.effects.mapM fun effect => do
    match effect.source with
    | .contractField index => do
      let field ← expectSome s!"no contract field {index}" prog.contract.fields[index]?
      if field.space == .code then
        let cell ← newCell field.ty (some (← zeroValue prog (prog.types.size + 1) field.ty))
        pure ((effect.provider, Ref.cell cell []), some (field, cell))
      else pure ((effect.provider, ← fieldRef prog host index), none)
    | _ => do
      let given ← expectSome "an entry effect" (← entryEffects prog host #[effect])[0]?
      pure (given, none)
  let _ ← callFunc prog host plan.func args (effects.map (·.1)) runner
  -- Each immutable field, at its word of the buffer, as it lies in memory
  -- (`serialize_init_immutables_into_buffer`).
  (effects.filterMap (·.2)).forM fun (field, cell) => do
    storeBytes prog host (prog.types.size + 1) (buffer + field.slot.val.toNat * 32) field.ty
      (← readCell cell [])
  if words > 0 then liftHost (host.memRead buffer words) else pure ByteArray.empty

end Fe.Sem
