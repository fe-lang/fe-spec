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

/-! `deliver` matches on an array literal (`.agg #[.int at_, .int offset]`), so Lean makes no
equations for it and `simp` cannot unfold it; these are its cases, by evaluation. -/

@[fe_sem] theorem deliver_dropped {ρ σ : Type} (prog : Program) (host : Fe.Host.Host ρ σ)
    (fr : Frame) (v : Value) :
    (deliver prog host fr v .dropped : InterpM ρ σ (List Item × Frame)) = pure ([], fr) := by
  delta deliver
  exact rfl

/-- A located map entry: a walk from the entry's slot. -/
@[fe_sem] theorem deliver_located {ρ σ : Type} (prog : Program) (host : Fe.Host.Host ρ σ)
    (fr : Frame) (entry : EntryLocate) (space : AddressSpace) (steps : List Step) (then_ : Then)
    (at_ offset : Int) :
    (deliver prog host fr (.agg #[.int at_, .int offset]) (.located entry space steps then_) :
      InterpM ρ σ (List Item × Frame)) =
      pure ([.walk (pinRef prog entry.entryTy (match entry.codec with
        | some codec => Ref.entryLane (entry.space.getD space) at_.toNat offset.toNat codec.get
            codec.set entry.entryTy []
        | none => Ref.host (entry.space.getD space) at_.toNat none)) entry.entryTy steps then_], fr) := by
  delta deliver
  exact rfl

end Fe.Sem
