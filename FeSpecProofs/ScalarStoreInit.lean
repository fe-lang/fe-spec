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
code must be at least as long as the creation code's own region), the constructor arguments (the
code after the region) copied into fresh memory, `<(u256) as Decode>::decode_payload` of them,
`init`, and the immutables (none: an empty result).

The golden model's `init_entry` (`golden/scalar_store.lean`) takes the arguments as bytes, so
it starts at the `alloc`; from there it does the same: `alloc`, the bytes written, `Sol_decoder_new`,
`tuple_decode_payload_Sol_u256_SolDecoder_MemSlice_u8` (`SolDecoder::read_word`: revert with no
data if the span's length, as `MemSlice::size` truncates it to `u64`, is below `32`; otherwise
`MemSlice::word_at 0`, a `read_padded_word` of `min(len, 32) = 32` bytes), and `init`'s one
`store Field.stored initial` (slot 0).  `Shallow.init` is that sequence of host operations.

* `init_entry_spec`: `initEntry` on any host is `Shallow.init`, returning no immutables.
-/

namespace Fe.Proofs.ScalarStore

open Fe.IR Fe.Sem Fe.Host

variable {ρ σ : Type}

/-- The constructor arguments' span (`core::ptr::MemSlice<u8>`): its pointer and length.
    `spanValue` matches on an array literal, so it is reduced by `dsimp` and evaluation. -/
theorem spanValue_memSlice (addr len : Nat) :
    (spanValue scalarStore lib.ty.«core::ptr::MemSlice<u8>».id addr len : InterpM ρ σ Value) = pure (.agg #[.ptr addr, .int len]) := by
  delta spanValue
  dsimp only [typeInfo, fieldTys]
  rw [show scalarStore.types[lib.ty.«core::ptr::MemSlice<u8>».id]? = some lib.ty.«core::ptr::MemSlice<u8>» from by simp only [fe_prog], expectSome_some, pure_bind]
  dsimp only [lib.ty.«core::ptr::MemSlice<u8>»]
  rw [List.map_toArray, List.map_cons, List.map_cons, List.map_nil]
  dsimp only
  exact rfl

namespace Shallow

/-- FeScalarStore's deployment entry as host operations.  The `read_padded_word` intrinsic pads
    what the host's `memRead` returns to 32 bytes (`word ++ zeros`); on a host whose `memRead`
    returns the bytes asked for, that is `bytesNat word`. -/
def init (host : Host ρ σ) : Fe.M ρ σ Unit := do
  let callValue ← host.ctx .callValue
  if callValue ≠ 0 then Fe.M.revert .empty else
  let own ← host.ctx .currentCodeRegionLen
  let size ← host.ctx .codeSize
  if size < own then Fe.M.revert .empty else
  let tail ← host.alloc (size - own)
  let args ← host.codeRead own (size - own)
  host.memWrite tail args
  if (size - own) % 2 ^ 64 < 32 then Fe.M.revert .empty else
  let word ← host.memRead (tail % 2 ^ 256) 32
  host.sstore 0 (bytesNat (word ++ ⟨Array.replicate (32 - word.size) 0⟩) % 2 ^ 256)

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
    · fe_simp [hs, callFunc, spanValue_memSlice]
      try simp only [map_bind]
      apply bind_congr; intro tail
      apply bind_congr; intro code
      apply bind_congr; intro u
      fe_run [spanValue_memSlice]
      by_cases hl : (((size - own) % 18446744073709551616 : Nat) : Int) < 32
      · have hl' : (size - own) % 18446744073709551616 < 32 := by omega
        fe_run [hl, hl']
      · have hl' : ¬ (size - own) % 18446744073709551616 < 32 := by omega
        have hz : ¬ (((size - own) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 : Nat) : Int) ≤ 0 := by omega
        have hmin : min ((size - own) % 115792089237316195423570985008687907853269984665640564039457584007913129639936) 32 = 32 := by omega
        fe_run [hl, hl', hz, hmin, Nat.add_zero]
        simp only [map_bind]
        apply bind_congr; intro word
        fe_run [hl, hl', hz, hmin, Nat.add_zero, fieldRef, List.filterMap_toArray', List.filterMap_cons,
          List.filterMap_nil, storeState_int scalarStore host _ .storage 0 lib.ty.«u256».id lib.ty.«u256» 256 false _
            (by simp only [fe_prog]) (by simp only [fe_prog]), stateWrite]
        simp only [map_eq_pure_bind, bind_assoc, pure_bind, Except.map]
  · fe_simp [hcv]

end Fe.Proofs.ScalarStore
