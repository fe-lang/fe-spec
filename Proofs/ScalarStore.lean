import Proofs.Programs.ScalarStore
import Fe.Sem.Lemmas.Tactic
import Fe.Host.Reference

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

What is not proved here, the entry (`runtime`) with its ABI decode and `return_value`, is
described in `docs/design.md` ("Proofs").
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

end Fe.Proofs.ScalarStore
