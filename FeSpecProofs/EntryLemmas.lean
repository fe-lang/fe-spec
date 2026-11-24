import Fe.Sem.Lemmas.Tactic

/-!
# Lemmas for entry proofs

General facts the entry proofs of `Proofs/ScalarStoreInit.lean` and `Proofs/ERC20*.lean` need,
candidates for the lemma library (`Fe/Sem/Lemmas/*`).
-/

namespace Fe.Sem

open Fe.IR

/-- A type whose storage has no lanes is no newtype of a lane (`newtype?` matches on an array
    literal, so `simp` cannot unfold it; this case is decided before the match). -/
@[fe_sem] theorem newtype?_noLanes (n : String) (k : TyKind) (m : Option MemLayout) (sl : Nat)
    (f : Option (Array Placement)) (fl : Array Bool) (p : Option AddressSpace)
    (d dg nd : Bool) (di : Option FuncId) :
    newtype? ⟨n, k, m, some ⟨sl, f, none, fl⟩, p, d, dg, nd, di⟩ = none := rfl

/-- A drop part with no flags is initialized. -/
@[fe_sem] theorem allM_empty {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (p : α → m Bool) : (#[] : Array α).allM p 0 0 = pure true := by
  simp [Array.allM, Array.anyM, Array.anyM.loop]

@[fe_sem] theorem filterMapM_nil' {m : Type → Type} [Monad m] {α β : Type} (f : α → m (Option β)) :
    List.filterMapM f [] = pure [] := rfl

/-- The type of the part at the empty path: the type itself. -/
@[fe_sem] theorem partTy_empty {ρ σ : Type} (prog : Program) (ty : TypeId) :
    (partTy prog ty #[] : InterpM ρ σ TypeId) = pure ty := rfl

/-- A `forM` over no indices does nothing. -/
@[fe_sem] theorem forM_zero {m : Type → Type} [Monad m] {α : Type} (f : α → m PUnit)
    (as : Array α) : as.forM f 0 0 = pure ⟨⟩ := by
  simp [Array.forM, Array.foldlM, Array.foldlM.loop]

end Fe.Sem
