import Fe.Sem.Lemmas.Monad
import Fe.Sem.Layout

/-!
# Codec lemmas

The host codecs recurse over types with fuel (`prog.types.size + 1`).  Unfolding them with a
numeral for the fuel makes `simp` unroll every level in every arm, so instead these lemmas state
one level for a scalar, for any fuel.  A proof rewrites with them, from the program's type
lookups (`fe_prog`).
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- An integer in a whole slot: the low `bits` of its word. -/
theorem loadState_int (prog : Program) (host : Host ρ σ) (fuel : Nat)
    (space : AddressSpace) (slot : Nat) (ty : TypeId) (info : TypeInfo) (bits : Nat)
    (signed : Bool) (h : prog.types[ty]? = some info) (hk : info.kind = .int bits signed) :
    (loadState prog host fuel space slot none ty) =
      (do let w ← stateRead host space slot
          pure (.int ((⟨bits, signed⟩ : IntTy).ofPattern (w % 2 ^ bits)))) := by
  rw [loadState, typeInfo, h, expectSome_some, pure_bind]
  simp only [hk]

/-- An integer stored in a whole slot: its bit pattern. -/
theorem storeState_int (prog : Program) (host : Host ρ σ) (fuel : Nat)
    (space : AddressSpace) (slot : Nat) (ty : TypeId) (info : TypeInfo) (bits : Nat)
    (signed : Bool) (n : Int) (h : prog.types[ty]? = some info)
    (hk : info.kind = .int bits signed) :
    (storeState prog host fuel space slot none ty (.int n)) =
      stateWrite host space slot ((⟨bits, signed⟩ : IntTy).pattern n) := by
  rw [storeState, typeInfo, h, expectSome_some, pure_bind]
  simp only [hk]

/-- An integer stored in memory: its bit pattern as its `memory.size` bytes, big-endian. -/
theorem storeBytes_int (prog : Program) (host : Host ρ σ) (fuel : Nat) (ty : TypeId)
    (info : TypeInfo) (bits : Nat) (signed : Bool) (layout : MemLayout)
    (h : prog.types[ty]? = some info) (hk : info.kind = .int bits signed)
    (hm : info.memory = some layout) (addr : Nat) (n : Int) :
    storeBytes prog host fuel addr ty (.int n) =
      liftHost (host.memWrite addr (natBytes ((⟨bits, signed⟩ : IntTy).pattern n) layout.size)) := by
  rw [storeBytes, typeInfo, h, expectSome_some, pure_bind, memLayout, hm, expectSome_some,
    pure_bind]
  simp only [hk]

end Fe.Sem
