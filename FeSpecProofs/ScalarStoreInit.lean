import FeSpecProofs.ScalarStore
import FeSpecProofs.EntryLemmas

/-!
# FeScalarStore: the deployment entry on a generic host

`tests/fixtures/scalar_store.fe`:

```
init(initial: u256) uses (mut stored) {
    stored = initial
}
```

`initEntry` (`Fe/Sem/Contract.lean`): the non-payable check, the code-region check (the running
code must be at least as long as the creation code's own region), `<(u256,) as Decode>::decode_from_bounded<CodeArgs>`
from `codeArgsValue` at `own` over `size - own` bytes, `init`, and the immutables (none: an empty result).

* `init_entry_spec`: `initEntry` on any host is `Shallow.init`, returning no immutables.
-/

namespace Fe.Proofs.ScalarStore

open Fe.IR Fe.Sem Fe.Host

variable {ρ σ : Type}

/-- An integer loaded from bytes (`bytesRead`): its `memory.size` bytes, big-endian. -/
private theorem loadBytes_int (prog : Program) (host : Host ρ σ) (fuel : Nat)
    (space : AddressSpace) (addr : Nat) (ty : TypeId) (info : TypeInfo) (bits : Nat)
    (signed : Bool) (layout : MemLayout) (h : prog.types[ty]? = some info)
    (hk : info.kind = .int bits signed) (hm : info.memory = some layout) :
    loadBytes prog host fuel space addr ty =
      (do
        let bs ← bytesRead host space addr layout.size
        pure (.int ((⟨bits, signed⟩ : IntTy).ofPattern (bytesNat bs)))) := by
  rw [loadBytes, typeInfo, h, expectSome_some, pure_bind, memLayout, hm, expectSome_some,
    pure_bind]
  simp only [hk, bind_assoc, pure_bind]

/-- The constructor arguments' view (`std::evm::calldata::CodeArgs`): its base offset in code. -/
theorem codeArgsValue_codeArgs (base : Nat) :
    (codeArgsValue scalarStore lib.ty.«std::evm::calldata::CodeArgs».id base : InterpM ρ σ Value) =
      pure (.agg #[.int base]) := by
  delta codeArgsValue
  dsimp only [typeInfo, oneField, fieldTys]
  rw [show scalarStore.types[lib.ty.«std::evm::calldata::CodeArgs».id]? =
    some lib.ty.«std::evm::calldata::CodeArgs» from by simp only [fe_prog], expectSome_some, pure_bind]
  dsimp only [lib.ty.«std::evm::calldata::CodeArgs»]
  rw [List.map_toArray, List.map_cons, List.map_nil]
  dsimp only [Option.map, Array.toList]
  rw [show scalarStore.types[lib.ty.«u256».id]? = some lib.ty.«u256» from by simp only [fe_prog],
    expectSome_some, pure_bind]
  dsimp only [lib.ty.«u256»]

namespace Shallow

/-- FeScalarStore's deployment entry as host operations. -/
def init (host : Host ρ σ) : Fe.M ρ σ Unit := do
  let callValue ← host.ctx .callValue
  if callValue ≠ 0 then Fe.M.revert .empty else
  let own ← host.ctx .currentCodeRegionLen
  let size ← host.ctx .codeSize
  if size < own then Fe.M.revert .empty else
  if (size - own) % 2 ^ 256 < 32 then Fe.M.revert .empty else
  let word ← host.codeRead (own % 2 ^ 256) 32
  host.sstore 0 (bytesNat word % 2 ^ 256)

end Shallow

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- The deployment entry of FeScalarStore on any host is `Shallow.init`, with no immutables. -/
theorem init_entry_spec (host : Host ρ σ) (s : InterpState) :
    (initEntry scalarStore host).result s =
      (fun _ => .ok ByteArray.empty) <$> Shallow.init host := by
  fe_simp [InterpM.result, initEntry, nonPayable, Shallow.init]
  simp only [map_bind]
  apply bind_congr; intro cv
  by_cases hcv : cv = 0
  · fe_simp [hcv]
    try simp only [map_bind]
    apply bind_congr; intro own
    try simp only [map_bind]
    apply bind_congr; intro size
    by_cases hs : size < own
    · fe_simp [hs]
    · have hge : ¬ ((size : Int) - (own : Int) < 0) := by omega
      fe_simp [hs, codeArgsValue_codeArgs, callFunc]
      fe_run [hge]
      by_cases hl : (size - own) % 2 ^ 256 < 32
      · have hl' : (((((size : Int) - (own : Int)) % 115792089237316195423570985008687907853269984665640564039457584007913129639936).toNat : Nat) : Int) < 32 := by omega
        fe_run [hge, hl, hl']
      · have hl' : ¬ (((((size : Int) - (own : Int)) % 115792089237316195423570985008687907853269984665640564039457584007913129639936).toNat : Nat) : Int) < 32 := by omega
        have hown : (((own : Int) + 0) % 115792089237316195423570985008687907853269984665640564039457584007913129639936).toNat =
          own % 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by omega
        fe_run [hge, hl, hl', hown, loadBytes_int scalarStore host _ .code _ lib.ty.«u256».id
          lib.ty.«u256» 256 false ⟨32, none⟩ (by simp only [fe_prog]) (by simp only [fe_prog])
          (by simp only [fe_prog]), bytesRead]
        simp only [map_bind]
        apply bind_congr; intro word
        fe_run [hge, hl, hl', hown, fieldRef, List.filterMap_toArray', List.filterMap_cons,
          List.filterMap_nil, storeState_int scalarStore host _ .storage 0 lib.ty.«u256».id
          lib.ty.«u256» 256 false _ (by simp only [fe_prog]) (by simp only [fe_prog]), stateWrite]
        simp only [map_eq_pure_bind, bind_assoc, pure_bind, Except.map]
  · fe_simp [hcv]

end Fe.Proofs.ScalarStore
