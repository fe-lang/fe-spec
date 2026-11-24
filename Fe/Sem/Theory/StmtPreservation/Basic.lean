import Fe.Sem.Theory.Preservation

/-!
# Preservation for statements and work items: the invariant, part by part

`frameViolation` and `Machine.violation` restated as propositions, one per check, so that a step
that changes one part of the innermost frame needs to show that part again and nothing else.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- A root cell, of type `ty`: it exists, and holds nothing yet or a value of `ty`. -/
def CellOk (prog : Program) (cells : Array (Option Value)) (id : Nat) (ty : TypeId) : Prop :=
  match cells[id]? with
  | some (some x) => hasType prog cells (typeFuel prog cells) ty x = true
  | some none => True
  | none => False

/-- Every root that is a whole cell holds a value of the root's type, or nothing yet. -/
def RootsOk (prog : Program) (cells : Array (Option Value)) (fr : Frame) : Prop :=
  ∀ (i id : Nat) (info : RootInfo), fr.roots[i]? = some (some (.cell id [])) →
    fr.body.roots[i]? = some info → CellOk prog cells id info.ty

/-- The lane copies `frameViolation` checks in a frame. -/
def frameLaneCopies (fr : Frame) : Array LaneCopy :=
  fr.borrows.map (·.2) ++ ((fr.pending.map (·.copies)).getD #[]) ++
    fr.sessions.flatMap (·.2.2) ++ workCopies fr.work

/-- A lane copy: its cell holds a value of its type, and the place it copies is a reference of
    that type. -/
def CopyOk (prog : Program) (cells : Array (Option Value)) (copy : LaneCopy) : Prop :=
  (∃ x, cells[copy.cell]? = some (some x) ∧
    hasType prog cells (typeFuel prog cells) copy.ty x = true) ∧
  refHasType prog cells (typeFuel prog cells) copy.ty copy.loc = true

def CopiesOk (prog : Program) (cells : Array (Option Value)) (fr : Frame) : Prop :=
  ∀ copy ∈ frameLaneCopies fr, CopyOk prog cells copy

/-- The values and references a work item holds are of their types. -/
def ItemOk (prog : Program) (cells : Array (Option Value)) (fr : Frame) (item : Item) : Prop :=
  (∀ p ∈ itemValues prog fr item, hasType prog cells (typeFuel prog cells) p.1 p.2 = true) ∧
  (∀ p ∈ itemRefs item, refHasType prog cells (typeFuel prog cells) p.1 p.2 = true)

def WorkOk (prog : Program) (cells : Array (Option Value)) (fr : Frame) : Prop :=
  ∀ item ∈ fr.work, ItemOk prog cells fr item

def SessionsOk (prog : Program) (cells : Array (Option Value)) (fuel : Nat) (fr : Frame) : Prop :=
  ∀ e ∈ fr.sessions, frameViolation prog cells fuel e.2.1 = none

/-- The invariant of a frame, part by part. -/
structure FrameOk (prog : Program) (cells : Array (Option Value)) (fuel : Nat) (fr : Frame) :
    Prop where
  env : EnvTyped prog cells fr
  roots : RootsOk prog cells fr
  copies : CopiesOk prog cells fr
  work : WorkOk prog cells fr
  sessions : SessionsOk prog cells fuel fr

theorem orElse_eq_none {α : Type} (a b : Option α) : (a <|> b) = none ↔ a = none ∧ b = none := by
  cases a <;> simp

theorem cellCheck_none (prog : Program) (cells : Array (Option Value)) (id : Nat) (ty : TypeId)
    (msg₁ : Value → String) (msg₂ : String) :
    (match cells[id]? with
      | some (some x) => if hasType prog cells (typeFuel prog cells) ty x then none else some (msg₁ x)
      | some none => none
      | none => some msg₂) = none ↔ CellOk prog cells id ty := by
  unfold CellOk
  rcases cells[id]? with _ | _ | x <;> simp

theorem frameViolation_eq_none (prog : Program) (cells : Array (Option Value)) (fuel : Nat)
    (fr : Frame) : frameViolation prog cells (fuel + 1) fr = none ↔ FrameOk prog cells fuel fr := by
  simp only [frameViolation, orElse_eq_none]
  constructor
  · rintro ⟨hown, hroots, hcopies, hwork, hsess⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i x info hx hinfo
      rw [Array.findSome?_eq_none_iff] at hown
      have hmem : ((some x, info), i) ∈ (fr.env.zip fr.body.values).zipIdx := by
        rw [Array.mem_zipIdx_iff_getElem?, Array.getElem?_zip_eq_some]
        exact ⟨hx, hinfo⟩
      have := hown _ hmem
      simp only at this
      split at this <;> simp_all
    · intro i id info hr hinfo
      rw [Array.findSome?_eq_none_iff] at hroots
      have hmem : ((some (Ref.cell id []), info), i) ∈ (fr.roots.zip fr.body.roots).zipIdx := by
        rw [Array.mem_zipIdx_iff_getElem?, Array.getElem?_zip_eq_some]
        exact ⟨hr, hinfo⟩
      exact (cellCheck_none _ _ _ _ _ _).1 (hroots _ hmem)
    · intro copy hcopy
      rw [Array.findSome?_eq_none_iff] at hcopies
      have := hcopies copy hcopy
      unfold CopyOk
      split at this
      · rename_i x hx
        rw [orElse_eq_none] at this
        obtain ⟨h1, h2⟩ := this
        rw [hx] at h1
        simp only at h1
        refine ⟨⟨x, hx, ?_⟩, ?_⟩
        · split at h1 <;> simp_all
        · split at h2 <;> simp_all
      · simp at this
    · intro item hitem
      rw [List.findSome?_eq_none_iff] at hwork
      have := hwork item hitem
      rw [orElse_eq_none, List.findSome?_eq_none_iff, List.findSome?_eq_none_iff] at this
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · have := this.1 p hp
        split at this <;> simp_all
      · have := this.2 p hp
        split at this <;> simp_all
    · intro e he
      rw [Array.findSome?_eq_none_iff] at hsess
      exact hsess e he
  · rintro ⟨henv, hroots, hcopies, hwork, hsess⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Array.findSome?_eq_none_iff]
      rintro ⟨⟨v, info⟩, i⟩ hmem
      rw [Array.mem_zipIdx_iff_getElem?, Array.getElem?_zip_eq_some] at hmem
      cases v with
      | none => rfl
      | some x => simp [henv i x info hmem.1 hmem.2]
    · rw [Array.findSome?_eq_none_iff]
      rintro ⟨⟨r, info⟩, i⟩ hmem
      rw [Array.mem_zipIdx_iff_getElem?, Array.getElem?_zip_eq_some] at hmem
      simp only
      split
      · rename_i id
        exact (cellCheck_none _ _ _ _ _ _).2 (hroots i id info hmem.1 hmem.2)
      · rfl
    · rw [Array.findSome?_eq_none_iff]
      intro copy hcopy
      obtain ⟨⟨x, hx, hty⟩, href⟩ := hcopies copy hcopy
      simp [hx, hty, href]
    · rw [List.findSome?_eq_none_iff]
      intro item hitem
      obtain ⟨hv, hr⟩ := hwork item hitem
      rw [orElse_eq_none, List.findSome?_eq_none_iff, List.findSome?_eq_none_iff]
      exact ⟨fun p hp => by simp [hv p hp], fun p hp => by simp [hr p hp]⟩
    · rw [Array.findSome?_eq_none_iff]
      exact hsess

/-- The machine has no violation exactly when each of its frames is well-typed. -/
theorem violation_eq_none (prog : Program) (cells : Array (Option Value)) (m : Machine) :
    Machine.violation prog cells m = none ↔ ∀ fr ∈ m.frames, FrameOk prog cells 1023 fr := by
  simp only [Machine.violation, List.findSome?_eq_none_iff]
  exact forall₂_congr fun fr _ => frameViolation_eq_none prog cells 1023 fr

/-- A machine whose frames are `fr :: rest`, of which `rest` keeps its typing and `fr` becomes
    `fr'`, is typed when `fr'` is. -/
theorem violation_cons (prog : Program) (cells : Array (Option Value)) (fr : Frame)
    (rest : List Frame) :
    Machine.violation prog cells { frames := fr :: rest } = none ↔
      FrameOk prog cells 1023 fr ∧ ∀ f ∈ rest, FrameOk prog cells 1023 f := by
  rw [violation_eq_none]
  simp

end Fe.Sem
