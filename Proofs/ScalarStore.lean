import Proofs.Programs.ScalarStore
import Fe.Sem.Lemmas.Tactic
import Fe.Host.Reference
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
* `LawfulStorage`: the one host law a get after a set needs, read-after-write of a slot; the
  reference host satisfies it (`reference_lawfulStorage`).
* `set_then_get`: on a lawful host, a set of `v` followed by a get returns `v` as a `u256`.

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

example : scalarStore.fn_3.name = "recv arm 0 of recv block 0 of contract `FeScalarStore`" := rfl

set_option maxHeartbeats 4000000 in
/-- `Get -> u256 uses (stored)` (function 3): one `sload` of the field's slot, read as a `u256`. -/
theorem get_spec (host : Host ρ σ) (s : InterpState) :
    (callFunc scalarStore host 3 #[] #[(0, storedRef)]).result s =
      (fun w => .ok (Value.int ((w % 2 ^ 256 : Nat) : Int))) <$> host.sload 0 := by
  fe_simp [InterpM.result, callFunc, storedRef]
  fe_run [loadState_int scalarStore host 36 .storage 0 0 scalarStore.ty_0 256 false
    (by simp only [fe_prog]) (by simp only [fe_prog]), stateRead]
  rw [map_bind, map_eq_pure_bind]
  apply bind_congr; intro w
  fe_run [Nat.mod_mod]
  simp only [map_pure, Except.map]

set_option maxHeartbeats 4000000 in
/-- `Set { value } uses (mut stored)` (function 6): one `sstore` of the value's bit pattern. -/
theorem set_spec (host : Host ρ σ) (s : InterpState) (v : Int) :
    (callFunc scalarStore host 6 #[.int v] #[(0, storedRef)]).result s =
      (fun _ => .ok (Value.agg #[])) <$> host.sstore 0 (v % 2 ^ 256).toNat := by
  fe_simp [InterpM.result, callFunc, storedRef]
  fe_run [storeState_int scalarStore host 36 .storage 0 0 scalarStore.ty_0 256 false v
    (by simp only [fe_prog]) (by simp only [fe_prog]), stateWrite]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind, Except.map]

/-- The storage law a get after a set needs: a load of the slot just stored is the word stored,
    under any continuation. -/
structure LawfulStorage (host : Host ρ σ) : Prop where
  sload_sstore : ∀ (slot w : Nat) {β : Type} (k : Nat → Fe.M ρ σ β),
    (host.sstore slot w >>= fun _ => host.sload slot >>= k) = (host.sstore slot w >>= fun _ => k w)

theorem reference_lawfulStorage : LawfulStorage Reference.host where
  sload_sstore slot w β k := by
    funext env world
    by_cases hs : env.static = true <;>
      simp [Reference.host, Reference.changing, hs, Reference.lookup, Reference.insert, bind,
        ReaderT.bind, StateT.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, Fe.M.fail,
        read, MonadReaderOf.read, ReaderT.read, get, getThe, MonadStateOf.get, StateT.get,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, throw, throwThe,
        MonadExceptOf.throw, readThe, MonadReader.read, Option.bind, pure, ReaderT.pure, StateT.pure, ExceptT.pure,
        liftM, monadLift, MonadLift.monadLift, StateT.lift]

/-- A set of `v` and then a get, on a host with read-after-write storage: the get returns `v`
    as a `u256`. -/
theorem set_then_get (host : Host ρ σ) (hl : LawfulStorage host) (s s' : InterpState) (v : Int) :
    ((callFunc scalarStore host 6 #[.int v] #[(0, storedRef)]).result s >>= fun _ =>
      (callFunc scalarStore host 3 #[] #[(0, storedRef)]).result s') =
      (host.sstore 0 (v % 2 ^ 256).toNat >>= fun _ =>
        pure (.ok (Value.int (((v % 2 ^ 256).toNat % 2 ^ 256 : Nat) : Int)))) := by
  rw [set_spec, get_spec, map_eq_pure_bind, bind_assoc]
  simp only [pure_bind, map_eq_pure_bind]
  exact hl.sload_sstore 0 _ _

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
    { name := "recv_Get", func := 3, payable := false, fallback := false,
      selector := some 1833756220, signature := some "get()", argsTy := 8, argFields := #[],
      decode := some 4, retTy := some 0, returnValue := some 5,
      effects := #[{ provider := 0, ty := 0, source := ProviderSource.contractField 0 }] } := rfl

set_option maxRecDepth 100000 in
/-- The root object `Evm` (type 6): a struct of the empty `Private` seal. -/
theorem emptyValue_evm :
    (emptyValue scalarStore 37 6 : InterpM ρ σ Value) = pure (.agg #[.agg #[]]) := by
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
    fe_run [loadState_int scalarStore host 36 .storage 0 0 scalarStore.ty_0 256 false
      (by simp only [fe_prog]) (by simp only [fe_prog]), stateRead]
    apply bind_congr; intro w
    fe_run [Nat.mod_mod]
    apply bind_congr; intro p
    fe_run [Nat.mod_mod]
    apply bind_congr; intro u
    fe_run [Nat.mod_mod, storeBytes_int scalarStore host 36 0 scalarStore.ty_0 256 false ⟨32, none⟩
      scalarStore.types_get_0 rfl rfl]
    have e1 : ∀ p : Nat, (p % 115792089237316195423570985008687907853269984665640564039457584007913129639936 + 0) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = p % 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
      intro p; omega
    have e2 : ∀ w : Nat, (((w % 115792089237316195423570985008687907853269984665640564039457584007913129639936 : Nat) : Int) % 115792089237316195423570985008687907853269984665640564039457584007913129639936).toNat = w % 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
      intro w; omega
    simp only [e1, e2]
    apply bind_congr; intro u2
    fe_run [Nat.mod_mod]
    apply bind_congr; intro d
    fe_run [Nat.mod_mod, halt]
  · fe_simp [hcv]

/-! ## The `set` arm's entry

`decode_runtime_args` of `Set` reads the calldata size as a `u64` (`downcast_saturate`) and
checks the head against it as an `i256` difference, `size - 4 < 32`: the cast arithmetic
`Fe/Sem/Lemmas/Arith.lean` normalizes.  The decoder reads the size again and the argument word
at byte 4; the body stores it. -/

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
    { name := "recv_Set", func := 6, payable := false, fallback := false,
      selector := some 1627277233, signature := some "set(uint256)", argsTy := 9,
      argFields := #[0], decode := some 7, retTy := none, returnValue := none,
      effects := #[{ provider := 0, ty := 0, source := ProviderSource.contractField 0 }] } := rfl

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
      fe_run [storeState_int scalarStore host 36 .storage 0 0 scalarStore.ty_0 256 false _
        (by simp only [fe_prog]) (by simp only [fe_prog]), stateWrite]
      apply bind_congr; intro u
      fe_run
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
