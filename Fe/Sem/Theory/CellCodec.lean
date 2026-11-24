import Fe.Sem.Theory.Run
import Fe.Sem.Theory.Value

/-!
# Values in cells

What `storeRef` writes where a cell reference reaches, `loadRef` reads back, and a write at one
path of a cell leaves a successful read of a disjoint path, or of another cell, as it was.
-/

set_option linter.unusedSimpArgs false

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

theorem runI_get (st : InterpState) (r : ρ) (s : σ) :
    runI (getThe InterpState : InterpM ρ σ InterpState) st r s = some (.ok (.ok (st, st), s)) := rfl

theorem runI_set (st st₀ : InterpState) (r : ρ) (s : σ) :
    runI (MonadStateOf.set st : InterpM ρ σ PUnit) st₀ r s = some (.ok (.ok (⟨⟩, st), s)) := rfl

/-- A successful `expect` is its value. -/
theorem runI_expect {α : Type} (e : Except String α) (st st' : InterpState) (r : ρ) (s s' : σ)
    (a : α) (h : runI (expect e : InterpM ρ σ α) st r s = some (.ok (.ok (a, st'), s'))) :
    e = .ok a ∧ st' = st ∧ s' = s := by
  cases e with
  | error => exact absurd h (runI_throw_ne _ _ _ _ _ _ _)
  | ok b =>
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨rfl, rfl, rfl⟩

/-- What a successful `writeCell` leaves in the cells: the cell written holds a value that reads
    back the value written at the path; every other cell is as it was. -/
theorem writeCell_inv (id : Nat) (path : List CellStep) (x : Value) (st st' : InterpState)
    (r : ρ) (s s' : σ)
    (h : runI (writeCell id path x : InterpM ρ σ Unit) st r s = some (.ok (.ok ((), st'), s'))) :
    s' = s ∧ (∃ w, st'.cells[id]? = some (some w) ∧ w.get path = .ok x ∧
      (∀ v, st.cells[id]? = some (some v) → v.set path x = .ok w)) ∧
      st'.cells.size = st.cells.size ∧ ∀ j, j ≠ id → st'.cells[j]? = st.cells[j]? := by
  unfold writeCell at h
  rw [runI_bind_ok _ _ _ _ _ _ _ _ (runI_get st r s)] at h
  split at h
  · rename_i hid
    split at h
    · rename_i v hv
      split at h
      case h_2 => split at h <;> exact absurd h (runI_throw_ne _ _ _ _ _ _ _)
      rename_i w hw'
      have hset := h
      rw [runI_set] at hset
      simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hset
      obtain ⟨⟨-, rfl⟩, rfl⟩ := hset
      refine ⟨rfl, ⟨w, by simp [Array.getElem?_set_self, hid], Value.get_set _ _ _ _ hw', ?_⟩, by simp,
        fun j hj => Array.getElem?_set_ne hid (Ne.symm hj)⟩
      intro v' hv'
      rw [Array.getElem?_eq_getElem hid, hv] at hv'
      cases hv'
      exact hw'
    · rename_i hnone
      split at h
      · rename_i hp
        rw [runI_set] at h
        simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨-, rfl⟩, rfl⟩ := h
        have : path = [] := by simpa using hp
        subst this
        refine ⟨rfl, ⟨x, by simp [Array.getElem?_set_self, hid], rfl, ?_⟩, by simp,
          fun j hj => Array.getElem?_set_ne hid (Ne.symm hj)⟩
        intro v' hv'
        rw [Array.getElem?_eq_getElem hid, hnone] at hv'
        cases hv'
      · exact absurd h (runI_throw_ne _ _ _ _ _ _ _)
  · exact absurd h (runI_throw_ne _ _ _ _ _ _ _)

/-- A cell holding `w` reads, at a path, what `w.get` gives there. -/
theorem readCell_eq (id : Nat) (path : List CellStep) (st : InterpState) (r : ρ) (s : σ)
    (w x : Value) (hw : st.cells[id]? = some (some w)) (hx : w.get path = .ok x) :
    runI (readCell id path : InterpM ρ σ Value) st r s = some (.ok (.ok (x, st), s)) := by
  unfold readCell
  rw [runI_bind_ok _ _ _ _ _ _ _ _ (runI_get st r s)]
  simp only [hw, hx]
  rfl

/-- Round-trip in a cell, through the functions the machine calls: a value stored where a cell
    reference reaches is read back there. -/
theorem storeRef_loadRef_cell (prog : Program) (host : Host ρ σ) (id : Nat)
    (path : List CellStep) (ty : TypeId) (x : Value) (st st' : InterpState) (r : ρ) (s s' : σ)
    (h : runI (storeRef prog host (.cell id path) ty x) st r s = some (.ok (.ok ((), st'), s'))) :
    runI (loadRef prog host (.cell id path) ty) st' r s' = some (.ok (.ok (x, st'), s')) := by
  obtain ⟨rfl, ⟨w, hw, hget, -⟩, -, -⟩ := writeCell_inv id path x st st' r s s' h
  exact readCell_eq id path st' r _ w x hw hget

/-- Frame rule in cells: a store where a cell reference reaches leaves every successful read of
    another cell, and of a path of the same cell disjoint from it (they part at some step), as it
    was. -/
theorem storeRef_cell_frame (prog : Program) (host : Host ρ σ) (id : Nat) (path : List CellStep)
    (ty ty' : TypeId) (x : Value) (st st' : InterpState) (r : ρ) (s s' : σ)
    (h : runI (storeRef prog host (.cell id path) ty x) st r s = some (.ok (.ok ((), st'), s')))
    (id' : Nat) (path' : List CellStep) (y : Value)
    (hy : runI (loadRef prog host (.cell id' path') ty') st r s = some (.ok (.ok (y, st), s)))
    (hapart : id' ≠ id ∨ ∃ pre s1 s2 r1 r2, path = pre ++ s1 :: r1 ∧ path' = pre ++ s2 :: r2 ∧
      s1.slot ≠ s2.slot) :
    runI (loadRef prog host (.cell id' path') ty') st' r s' = some (.ok (.ok (y, st'), s')) := by
  obtain ⟨hs, ⟨w, hw, -, hset⟩, -, hother⟩ := writeCell_inv id path x st st' r s s' h
  subst hs
  -- What the read saw.
  have hy' : ∃ v, st.cells[id']? = some (some v) ∧ v.get path' = .ok y := by
    unfold loadRef readCell at hy
    rw [runI_bind_ok _ _ _ _ _ _ _ _ (runI_get st r _)] at hy
    split at hy
    · rename_i v hv
      split at hy
      · rename_i y' hg
        obtain ⟨rfl, -, -⟩ := runI_pure _ _ _ _ _ _ _ hy
        exact ⟨v, hv, hg⟩
      · split at hy <;> exact absurd hy (runI_throw_ne _ _ _ _ _ _ _)
    · exact absurd hy (runI_throw_ne _ _ _ _ _ _ _)
    · exact absurd hy (runI_throw_ne _ _ _ _ _ _ _)
  obtain ⟨v, hv, hg⟩ := hy'
  rcases hapart with hne | ⟨pre, s1, s2, r1, r2, rfl, rfl, hslot⟩
  · rw [← hother id' hne] at hv
    exact readCell_eq id' path' st' r s' v y hv hg
  · by_cases hid : id' = id
    · subst hid
      exact readCell_eq id' _ st' r s' w y hw
        (Value.get_set_disjoint s1 s2 r1 r2 x hslot pre v w y (hset v hv) hg)
    · rw [← hother id' hid] at hv
      exact readCell_eq id' _ st' r s' v y hv hg

end Fe.Sem
