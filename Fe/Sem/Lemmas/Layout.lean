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
    (loadState (M := InterpM ρ σ) prog host (fuel + 1) space slot none ty) =
      (do let w ← stateRead host space slot
          pure (.int ((⟨bits, signed⟩ : IntTy).ofPattern (w % 2 ^ bits)))) := by
  simp only [loadState, typeInfo, h, expectSome_some, pure_bind, hk]

/-- An integer stored in a whole slot: its bit pattern. -/
theorem storeState_int (prog : Program) (host : Host ρ σ) (fuel : Nat)
    (space : AddressSpace) (slot : Nat) (ty : TypeId) (info : TypeInfo) (bits : Nat)
    (signed : Bool) (n : Int) (h : prog.types[ty]? = some info)
    (hk : info.kind = .int bits signed) :
    (storeState (M := InterpM ρ σ) prog host (fuel + 1) space slot none ty (.int n)) =
      stateWrite host space slot ((⟨bits, signed⟩ : IntTy).pattern n) := by
  -- Lean generates no equations for `storeState` (a match on an array literal, `#[x]`), so
  -- it is unfolded definitionally, one level.
  delta storeState
  dsimp only [Nat.brecOn, Nat.rec]
  delta storeState._f
  dsimp only
  rw [typeInfo, h, expectSome_some, pure_bind]
  rw [hk]

end Fe.Sem
