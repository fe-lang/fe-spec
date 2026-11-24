import Fe.Sem.Theory.StmtPreservation.Walk
import Fe.Sem.Theory.StmtPreservation.Items

/-!
# Preservation for stores into host locations

A `walk` work item that stores a value through a place lying in contract state or memory (its
start a host reference, no `Entry` on its steps) writes host state only, which no typing reads:
the frame is left with `finish` in place of the item.  (A store into a cell is not preserved by
the invariant as defined: `Counterexample.lean`.)
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

theorem itemValues_with_work (prog : Program) (fr : Frame) (work : List Item) (item : Item) :
    itemValues prog { fr with work } item = itemValues prog fr item := by
  unfold itemValues; rfl

/-- The innermost frame with its next work item replaced by one that holds no value, reference or
    lane copy. -/
theorem frameOk_replace_item {prog : Program} {st : InterpState} {fuel : Nat}
    {fr : Frame} {item new : Item} {items : List Item} (hwork : fr.work = item :: items)
    (hnew : itemValues prog fr new = [] ∧ itemRefs prog new = [] ∧ itemCopies new = #[])
    (h : FrameOk prog st fuel fr) : FrameOk prog st fuel { fr with work := new :: items } := by
  have h' := frameOk_drop_item hwork h
  refine ⟨h.env, h.roots, fun copy hcopy => h'.copies copy ?_, fun i hi => ?_, h.sessions⟩
  · rw [mem_frameLaneCopies] at hcopy ⊢
    simp only [workCopies_cons, hnew.2.2, Array.empty_append] at hcopy
    exact hcopy
  · rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨by rw [itemValues_with_work, hnew.1]; simp, by simp [hnew.2.1]⟩
    · exact h'.work i hi

theorem stepWork_walk_store_host (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (space : AddressSpace) (addr : Nat) (lane : Option Lane) (ty : TypeId)
    (steps : List Step) (vty : TypeId) (v : Value) (items : List Item) (hsteps : NoEntry steps)
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (hviol : Machine.violation prog st m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = .walk (.host space addr lane) ty steps (.store vty v) :: items)
    (hrun : RunsTo (stepWork prog host m fr rest (.walk (.host space addr lane) ty steps
      (.store vty v)) items) st r s m' st' s') :
    Machine.violation prog st' m' = none := by
  simp only [stepWork] at hrun
  obtain ⟨⟨r₁, ty₁, steps₁⟩, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨rfl, rfl, hhost, rfl⟩ :=
    spec_walkPlain_host prog fr steps (.host space addr lane) ty hsteps trivial _ _ _ _ _ _ h₁
  cases r₁ with
  | host space₁ addr₁ lane₁ =>
    simp only [afterPlace] at h₂
    obtain ⟨⟨work, fr₁⟩, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₃
    obtain ⟨u, st₃, s₃, h₄, h₅⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
    obtain rfl := keepsCells_storeRef_host _ _ _ _ _ _ _ _ _ _ _ _ _ h₄
    obtain ⟨hw, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₅
    simp only [Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact violation_top hviol hm _
      (fun h => frameOk_replace_item (new := .finish) hwork ⟨rfl, rfl, rfl⟩ h)
      fun h => frameShape_prepend h hwork .finish [] (by simp [gotOk]) rfl
  | _ => exact absurd hhost id

end Fe.Sem

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

theorem runI_getThe (st : InterpState) (r : ρ) (s : σ) :
    runI (getThe InterpState : InterpM ρ σ InterpState) st r s = some (.ok (.ok (st, st), s)) := rfl

theorem keepsCells_readCell (id : Nat) (path : List CellStep) :
    KeepsCells (readCell id path : InterpM ρ σ Value) := by
  intro st r s a st' s' h
  unfold readCell at h
  obtain ⟨st₀, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  rw [runI_getThe] at h₁
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h₁
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h₁
  split at h₂
  · split at h₂
    · exact (runI_pure _ _ _ _ _ _ _ h₂).2.1
    · split at h₂
      · exact absurd h₂ (runI_obligation _ _ _ _ _ _ _ _)
      · exact absurd h₂ (runI_malformed _ _ _ _ _ _ _)
  · exact absurd h₂ (runI_obligation _ _ _ _ _ _ _ _)
  · exact absurd h₂ (runI_malformed _ _ _ _ _ _ _)

/-- The store-back of a lane copy of a slot's lane (a host reference): the slot is written, and
    the copy is held, until `release`, by the item that replaces `storeBacks`. -/
theorem stepWork_storeBacks_host (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (copy : LaneCopy) (copies : List LaneCopy) (items : List Item)
    (space : AddressSpace) (addr : Nat) (lane : Option Lane) (hloc : copy.loc = .host space addr lane)
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (hviol : Machine.violation prog st m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = .storeBacks (copy :: copies) :: items)
    (hrun : RunsTo (stepWork prog host m fr rest (.storeBacks (copy :: copies)) items) st r s m'
      st' s') :
    Machine.violation prog st' m' = none := by
  simp only [stepWork] at hrun
  obtain ⟨work, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
  unfold storeBackItems at h₁
  obtain ⟨v, st₂, s₂, h₁, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₁
  obtain rfl := keepsCells_readCell _ _ _ _ _ _ _ _ h₁
  rw [hloc] at h₃
  simp only at h₃
  obtain ⟨u, st₄, s₄, h₄, h₅⟩ := runI_bind _ _ _ _ _ _ _ _ h₃
  obtain rfl := keepsCells_storeRef_host _ _ _ _ _ _ _ _ _ _ _ _ _ h₄
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₅
  refine violation_top hviol hm _ (fun h => ⟨h.env, h.roots, fun c hc => h.copies c ?_, ?_, h.sessions⟩)
    fun h => by
      simpa using frameShape_prepend h hwork (.release copy) [.storeBacks copies]
        (by simp [gotOk]) rfl
  · rw [mem_frameLaneCopies] at hc ⊢
    rw [hwork]
    simp only [List.nil_append, workCopies_cons, itemCopies, Array.mem_append] at hc ⊢
    have hlist : ∀ c, c ∈ (copy :: copies).toArray ↔ c = copy ∨ c ∈ copies.toArray := by
      intro c; simp only [List.mem_toArray, List.mem_cons]
    rw [hlist]
    rcases hc with hc | hc | hc | hc
    · exact .inl hc
    · exact .inr (.inl (.inl (by simpa using hc)))
    · exact .inr (.inl (.inr hc))
    · exact .inr (.inr hc)
  · intro item hitem
    simp only [List.nil_append, List.mem_cons] at hitem
    rcases hitem with rfl | rfl | hitem
    · exact ⟨by simp [itemValues], by simp [itemRefs]⟩
    · exact ⟨by simp [itemValues], by simp [itemRefs]⟩
    · have := h.work item (by rw [hwork]; exact List.mem_cons_of_mem _ hitem)
      exact ⟨by rw [itemValues_with_work]; exact this.1, this.2⟩

end Fe.Sem
