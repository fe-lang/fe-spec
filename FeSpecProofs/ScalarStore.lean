import FeSpecProofs.Programs.ScalarStore
import Fe.Sem.Lemmas.Tactic
import Fe.Host.Reference
import Fe.Sem.Theory.HostCodec
import Fe.Sem.Contract

/-!
# FeScalarStore: the arm bodies on a generic host

`tests/fixtures/scalar_store.fe`:

```
pub contract FeScalarStore {
    mut stored: u256
    recv FeScalarStoreMsg {
        Get -> u256 uses (stored) { stored }
        Set { value } uses (mut stored) { stored = value }
    }
}
```

The golden model (`golden/scalar_store.lean`) reads and writes `Field.stored` (slot 0).  The arm
bodies take the field as an effect argument, the storage reference the entry code passes
(`entryEffects`: `fieldRef` of field 0, slot 0, no lane).

* `get_spec`, `set_spec`: on any host, each body is one host storage operation.
* `set_then_get`: on a host with the storage laws (`StorageLaws`, which the reference host and
  the EVM host satisfy), a set of `v` followed by a get returns `v` as a `u256`.

* `dispatch_spec`: the runtime entry (`runtime`) on any host: short calldata and unknown
  selectors revert with no data, the two selectors go to their arms' entries (`armEntry`).

* `get_entry_spec`, `set_entry_spec`: each arm's entry (`armEntry`), through the standard
  library's ABI decode and `return_value`, on any host: `Shallow.getEntry`, `Shallow.setEntry`,
  their host operations.
* `runtime_spec`: the whole runtime entry on any host, as host operations.
-/

namespace Fe.Proofs.ScalarStore

open Fe.IR Fe.Sem Fe.Host

variable {ρ σ : Type}

/-- Where the entry code puts the contract field `stored`: slot 0 of storage. -/
def storedRef : Ref := .host .storage 0 none

example : scalarStore.fn.«scalar_store::FeScalarStore::recv0::arm0».name = "recv arm 0 of recv block 0 of contract `FeScalarStore`" := rfl

set_option maxHeartbeats 4000000 in
/-- `Get -> u256 uses (stored)` (`recv0::arm0`): one `sload` of the field's slot, read as a `u256`. -/
theorem get_spec (host : Host ρ σ) (s : InterpState) :
    (callFunc scalarStore host scalarStore.fn.«scalar_store::FeScalarStore::recv0::arm0».id #[] #[(0, storedRef)]).result s =
      (fun w => .ok (Value.int ((w % 2 ^ 256 : Nat) : Int))) <$> host.sload 0 := by
  fe_simp [InterpM.result, callFunc, storedRef]
  fe_run [loadState_int scalarStore host _ .storage 0 lib.ty.«u256».id lib.ty.«u256» 256 false
    (by simp only [fe_prog]) (by simp only [fe_prog]), stateRead]
  rw [map_bind, map_eq_pure_bind]
  apply bind_congr; intro w
  fe_run [Nat.mod_mod]
  simp only [map_pure, Except.map]

set_option maxHeartbeats 4000000 in
/-- `Set { value } uses (mut stored)` (`recv0::arm1`): one `sstore` of the value's bit pattern. -/
theorem set_spec (host : Host ρ σ) (s : InterpState) (v : Int) :
    (callFunc scalarStore host scalarStore.fn.«scalar_store::FeScalarStore::recv0::arm1».id #[.int v] #[(0, storedRef)]).result s =
      (fun _ => .ok (Value.agg #[])) <$> host.sstore 0 (v % 2 ^ 256).toNat := by
  fe_simp [InterpM.result, callFunc, storedRef]
  fe_run [storeState_int scalarStore host _ .storage 0 lib.ty.«u256».id lib.ty.«u256» 256 false v
    (by simp only [fe_prog]) (by simp only [fe_prog]), stateWrite]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind, Except.map]

/-- A set of `v` and then a get, in a host state the storage laws hold in: the get returns `v`
    as a `u256`. -/
theorem set_then_get (host : Host ρ σ) {valid : ρ → σ → Prop} (hl : StorageLaws host valid)
    (st st' : InterpState) (v : Int) (r : ρ) (s s' : σ) (hv : valid r s)
    (hset : runM (host.sstore 0 (v % 2 ^ 256).toNat) r s = some (.ok ((), s'))) :
    runM ((callFunc scalarStore host scalarStore.fn.«scalar_store::FeScalarStore::recv0::arm1».id #[.int v] #[(0, storedRef)]).result st >>= fun _ =>
      (callFunc scalarStore host scalarStore.fn.«scalar_store::FeScalarStore::recv0::arm0».id #[] #[(0, storedRef)]).result st') r s =
      some (.ok (.ok (Value.int ((v % 2 ^ 256).toNat % 2 ^ 256 : Nat)), s')) := by
  have hget := hl.sload_sstore 0 _ r s s' hv hset
  rw [set_spec, get_spec]
  simp only [runM, ReaderT.run, StateT.run, ExceptT.run] at hset hget ⊢
  simp only [Functor.map, bind, ReaderT.bind, StateT.bind, ExceptT.bind, ExceptT.mk, StateT.map,
    ExceptT.bindCont, Option.bind, hset, hget, pure, ExceptT.pure, Nat.mod_mod]

/-- The entry plan of the `get` arm. -/
def getPlan : ArmPlan := (scalarStore.contract.runtime.arms[0]!)
/-- The entry plan of the `set` arm. -/
def setPlan : ArmPlan := (scalarStore.contract.runtime.arms[1]!)

/-- The runtime entry on any host: calldata shorter than a selector reverts with no data, the
    selector picks the `get` or `set` arm's entry, any other reverts with no data. -/
theorem dispatch_spec (host : Host ρ σ) (s : InterpState) :
    ((runtime scalarStore host).run s).run = (do
      let size ← host.ctx .callDataSize
      if size < 4 then Fe.M.revert .empty else
      let word ← host.callDataRead 0 32
      let selector := bytesNat word / 2 ^ 224
      if selector = 0x6d4ce63c then ((armEntry scalarStore host getPlan).run s).run
      else if selector = 0x60fe47b1 then ((armEntry scalarStore host setPlan).run s).run
      else Fe.M.revert .empty) := by
  simp only [runtime, go_bind, go_liftHost, bind_assoc, pure_bind]
  apply bind_congr; intro size
  by_cases hsize : size < 4
  · simp [hsize, fe_prog, go_liftHost, Fe.M.revert, Fe.M.fail]
  · simp only [hsize, ite_false, go_bind, go_liftHost, bind_assoc, pure_bind]
    apply bind_congr; intro word
    by_cases hg : bytesNat word / 2 ^ 224 = 0x6d4ce63c
    · simp [hg, fe_prog, getPlan]
    · by_cases hs : bytesNat word / 2 ^ 224 = 0x60fe47b1
      · simp [hs, fe_prog, setPlan]
      · simp only [Nat.reducePow] at hg hs
        have hg' := Ne.symm hg
        have hs' := Ne.symm hs
        simp [hg, hs, hg', hs', fe_prog, Fe.M.revert, Fe.M.fail]

/-! ## The `get` arm's entry

`armEntry` of the `get` arm, on any host: the non-payable check, `decode_runtime_args` (which
reads the calldata size and checks the message's head, empty for `Get`), the body (one `sload`),
and `<Evm as ContractHost>::return_value<Sol, u256>`: a fresh 32-byte buffer (`alloc`, zeroed),
the ABI word written into it, and `return_data` of it.  The golden model's `recv_Get` and
`Evm_return_value_Sol_u256` do the same host operations; the shallow side here is the sequence
of host operations, each with the value the program gives it. -/

namespace Shallow

/-- The `get` arm's entry as host operations. -/
def getEntry (host : Host ρ σ) {α : Type} : Fe.M ρ σ α := do
  let callValue ← host.ctx .callValue
  if callValue ≠ 0 then Fe.M.revert .empty else
  let _callDataSize ← host.ctx .callDataSize
  let stored ← host.sload 0
  let buffer ← host.alloc 32
  host.memWrite (buffer % 2 ^ 256) ⟨Array.replicate 32 0⟩
  host.memWrite (buffer % 2 ^ 256) (natBytes (stored % 2 ^ 256) 32)
  let data ← host.memRead (buffer % 2 ^ 256) 32
  Fe.M.stop data

end Shallow

theorem getPlan_eq : getPlan =
    { name := "recv_Get", func := scalarStore.fn.«scalar_store::FeScalarStore::recv0::arm0».id,
      payable := false, fallback := false, selector := some 1833756220,
      signature := some "get()", argsTy := scalarStore.ty.«scalar_store::FeScalarStoreMsg::Get».id,
      argFields := #[], decode := some scalarStore.fn.«core::contracts::decode_runtime_args<std::evm::effects::Evm, std::abi::sol::Sol, scalar_store::FeScalarStoreMsg::Get>».id,
      retTy := some lib.ty.«u256».id, returnValue := some lib.fn.«<std::evm::effects::Evm as core::contracts::ContractHost>::return_value<std::abi::sol::Sol, u256>».id,
      effects := #[{ provider := 0, ty := lib.ty.«u256».id, source := ProviderSource.contractField 0 }] } := rfl

set_option maxRecDepth 100000 in
/-- The root object `Evm`: a struct of the empty `Private` seal. -/
theorem emptyValue_evm :
    (emptyValue scalarStore 111 lib.ty.«std::evm::effects::Evm».id : InterpM ρ σ Value) = pure (.agg #[.agg #[]]) := by
  simp only [emptyValue, typeInfo, fe_prog, expectSome_some, pure_bind, List.mapM_toArray,
    List.mapM_cons, List.mapM_nil, map_pure, bind_pure_comp]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- The entry of the `get` arm on any host is `Shallow.getEntry`. -/
theorem get_entry_spec (host : Host ρ σ) (s : InterpState) :
    ((armEntry scalarStore host getPlan).run s).run = Shallow.getEntry host := by
  rw [getPlan_eq]
  fe_simp [armEntry, nonPayable, Shallow.getEntry]
  apply bind_congr; intro cv
  by_cases hcv : cv = 0
  · fe_simp [hcv, rootObject, emptyValue_evm, callFunc]
    fe_run
    apply bind_congr; intro size
    fe_run
    fe_simp [entryEffects, fieldRef, callFunc]
    fe_run [loadState_int scalarStore host _ .storage 0 lib.ty.«u256».id lib.ty.«u256» 256 false
      (by simp only [fe_prog]) (by simp only [fe_prog]), stateRead]
    apply bind_congr; intro w
    fe_run [Nat.mod_mod]
    apply bind_congr; intro p
    fe_run [Nat.mod_mod]
    apply bind_congr; intro u
    fe_run [Nat.mod_mod, storeBytes_int scalarStore host _ lib.ty.«u256».id lib.ty.«u256» 256 false ⟨32, none⟩
      (by simp only [fe_prog]) rfl rfl]
    have e1 : ∀ p : Nat, (p % 115792089237316195423570985008687907853269984665640564039457584007913129639936 + 0) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = p % 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
      intro p; omega
    simp only [e1]
    apply bind_congr; intro u2
    fe_run [Nat.mod_mod]
    apply bind_congr; intro d
    fe_run [Nat.mod_mod, halt]
  · fe_simp [hcv]

/-! ## The `set` arm's entry

`decode_runtime_args` of `Set` reads the calldata size as a `u64` (`downcast_truncate`: the
size modulo `2 ^ 64`) and checks the head against it as an `i256` difference, `size - 4 < 32`:
the cast arithmetic `Fe/Sem/Lemmas/Arith.lean` normalizes.  The decoder reads the size again and
the argument word at byte 4; the body stores it.

The truncation is std's, and `setEntry` follows it: `size % 2 ^ 64 < 36`.  The compiled bytecode
checks the full size instead (the proofs repository's `BadHead`: Sonatina removes the
`trunc i64; zext i256` of the size under its calldata-size bound), so for calldata of `2 ^ 64`
bytes or more the two differ in both directions (`2 ^ 64` bytes: this reverts, the bytecode
stores; `2 ^ 255 + 36`: this stores, the bytecode reverts).  The refinement certificate
therefore assumes calldata below `2 ^ 64` bytes (`CalldataFits`), the known calldata-size
assumption, not a new divergence. -/

namespace Shallow

/-- The `set` arm's entry as host operations. -/
def setEntry (host : Host ρ σ) {α : Type} : Fe.M ρ σ α := do
  let callValue ← host.ctx .callValue
  if callValue ≠ 0 then Fe.M.revert .empty else
  let size ← host.ctx .callDataSize
  if size % 2 ^ 64 < 36 then Fe.M.revert .empty else
  let _size ← host.ctx .callDataSize
  let word ← host.callDataRead 4 32
  host.sstore 0 (bytesNat word % 2 ^ 256)
  Fe.M.stop .empty

end Shallow

theorem setPlan_eq : setPlan =
    { name := "recv_Set", func := scalarStore.fn.«scalar_store::FeScalarStore::recv0::arm1».id,
      payable := false, fallback := false, selector := some 1627277233,
      signature := some "set(uint256)",
      argsTy := scalarStore.ty.«scalar_store::FeScalarStoreMsg::Set».id, argFields := #[0],
      decode := some scalarStore.fn.«core::contracts::decode_runtime_args<std::evm::effects::Evm, std::abi::sol::Sol, scalar_store::FeScalarStoreMsg::Set>».id, retTy := none,
      returnValue := none,
      effects := #[{ provider := 0, ty := lib.ty.«u256».id, source := ProviderSource.contractField 0 }] } := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- The entry of the `set` arm on any host is `Shallow.setEntry`. -/
theorem set_entry_spec (host : Host ρ σ) (s : InterpState) :
    ((armEntry scalarStore host setPlan).run s).run = Shallow.setEntry host := by
  rw [setPlan_eq]
  fe_simp [armEntry, nonPayable, Shallow.setEntry]
  apply bind_congr; intro cv
  by_cases hcv : cv = 0
  · fe_simp [hcv, rootObject, emptyValue_evm, callFunc]
    fe_run
    apply bind_congr; intro size
    fe_run
    by_cases hsz : size % 18446744073709551616 < 36
    · fe_run [hsz]
    · fe_run [hsz]
      apply bind_congr; intro size2
      fe_run
      apply bind_congr; intro word
      fe_simp [entryEffects, fieldRef, callFunc]
      fe_run [storeState_int scalarStore host _ .storage 0 lib.ty.«u256».id lib.ty.«u256» 256 false _
        (by simp only [fe_prog]) (by simp only [fe_prog]), stateWrite]
  · fe_simp [hcv]

/-- FeScalarStore's runtime entry on any host, as host operations. -/
theorem runtime_spec (host : Host ρ σ) (s : InterpState) :
    ((runtime scalarStore host).run s).run = (do
      let size ← host.ctx .callDataSize
      if size < 4 then Fe.M.revert .empty else
      let word ← host.callDataRead 0 32
      let selector := bytesNat word / 2 ^ 224
      if selector = 0x6d4ce63c then Shallow.getEntry host
      else if selector = 0x60fe47b1 then Shallow.setEntry host
      else Fe.M.revert .empty) := by
  rw [dispatch_spec, get_entry_spec, set_entry_spec]

end Fe.Proofs.ScalarStore
