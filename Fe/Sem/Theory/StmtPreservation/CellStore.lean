import Fe.Sem.Theory.StmtPreservation.SetTyped
import Fe.Sem.Theory.StmtPreservation.Store

/-!
# A write into a cell keeps the cells typed

`writeCell id path x` with `x` of the type the cell's type has at `path` keeps `cellViolation`
`none`, changes no cell's type, and leaves every cell that held a value holding one
(`StoreExt`), so every frame stays typed (`FrameOk.ext`).
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- What a successful `writeCell` does. -/
theorem writeCell_run (id : Nat) (path : List CellStep) (x : Value) (st : InterpState) (r : ρ)
    (s : σ) (u : Unit) (st' : InterpState) (s' : σ)
    (h : RunsTo (writeCell id path x : InterpM ρ σ Unit) st r s u st' s') :
    s' = s ∧ ∃ hid : id < st.cells.size,
      (∃ w w', st.cells[id] = some w ∧ w.set path x = .ok w' ∧
        st' = { st with cells := st.cells.set id (some w') hid }) ∨
      (st.cells[id] = none ∧ path = [] ∧ st' = { st with cells := st.cells.set id (some x) hid }) := by
  unfold writeCell at h
  obtain ⟨st₀, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  rw [runI_getThe] at h₁
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h₁
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h₁
  split at h₂
  · rename_i hid
    split at h₂
    · rename_i w hw
      split at h₂
      · rename_i w' hset
        rw [runI_set] at h₂
        simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h₂
        obtain ⟨⟨-, rfl⟩, rfl⟩ := h₂
        exact ⟨rfl, hid, .inl ⟨w, w', hw, hset, rfl⟩⟩
      · split at h₂
        · exact absurd h₂ (runsTo_obligation _ _ _ _ _ _ _ _)
        · exact absurd h₂ (runsTo_malformed _ _ _ _ _ _ _)
    · rename_i hw
      split at h₂
      · rename_i hp
        rw [runI_set] at h₂
        simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h₂
        obtain ⟨⟨-, rfl⟩, rfl⟩ := h₂
        exact ⟨rfl, hid, .inr ⟨hw, List.isEmpty_iff.mp hp, rfl⟩⟩
      · exact absurd h₂ (runsTo_obligation _ _ _ _ _ _ _ _)
  · exact absurd h₂ (runsTo_malformed _ _ _ _ _ _ _)

/-- A write of a value of the type a cell's type has at `path` keeps the cells typed, and the
    store an extension. -/
theorem writeCell_ok {prog : Program} (hdepth : TypeDepth prog) {st : InterpState}
    (hcells : CellsOk prog st) {id : Nat} {path : List CellStep} {x : Value} {T t : TypeId}
    (hT : st.tys[id]? = some T) (hpath : cellPathTy prog T path = some t)
    (hx : hasType prog st.tys (typeFuel prog) t x = true) {r : ρ} {s : σ} {u : Unit}
    {st' : InterpState} {s' : σ}
    (h : RunsTo (writeCell id path x : InterpM ρ σ Unit) st r s u st' s') :
    s' = s ∧ CellsOk prog st' ∧ StoreExt st st' := by
  obtain ⟨rfl, hid, hcase⟩ := writeCell_run _ _ _ _ _ _ _ _ _ h
  -- In both cases, cell `id` comes to hold a value of `T`, and no other cell changes.
  obtain ⟨y, rfl, hy⟩ : ∃ y, st' = { st with cells := st.cells.set id (some y) hid } ∧
      hasType prog st.tys (typeFuel prog) T y = true := by
    rcases hcase with ⟨w, w', hw, hset, rfl⟩ | ⟨-, rfl, rfl⟩
    · refine ⟨w', rfl, ?_⟩
      have hw' := hcells.2 id w T (by rw [Array.getElem?_eq_getElem hid, hw]) hT
      obtain ⟨f, hf⟩ := set_typed prog st.tys path T t w x w' _ _ hw' hpath hx hset
      exact hasType_typeFuel_of_depth hdepth hf
    · refine ⟨x, rfl, ?_⟩
      simp only [cellPathTy, Option.some.injEq] at hpath
      subst hpath
      exact hx
  refine ⟨rfl, ⟨by simp [hcells.1], fun j z ty hz hty => ?_⟩, TysExt.refl _, fun j z hz => ?_⟩
  · simp only [Array.getElem?_set] at hz
    split at hz
    · rename_i hj
      subst hj
      simp only [Option.some.injEq] at hz
      subst hz
      rw [hT, Option.some.injEq] at hty
      subst hty
      exact hy
    · exact hcells.2 j z ty hz hty
  · simp only [Array.getElem?_set]
    split
    · exact ⟨y, rfl⟩
    · exact ⟨z, hz⟩

end Fe.Sem
