import Fe.Sem.Theory.Preservation

/-!
# Preservation for statements and work items: the invariant, part by part

`frameViolation` and `Machine.violation` restated as propositions, one per check, so that a step
that changes one part of the innermost frame needs to show that part again and nothing else.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- Every cell holds nothing or a value of its type: `cellViolation`, as a proposition. -/
def CellsOk (prog : Program) (st : InterpState) : Prop :=
  st.tys.size = st.cells.size ∧
    ∀ (id : Nat) x ty, st.cells[id]? = some (some x) → st.tys[id]? = some ty →
      hasType prog st.tys (typeFuel prog) ty x = true

/-- Every root that is set is a reference of the root's type. -/
def RootsOk (prog : Program) (tys : Array TypeId) (fr : Frame) : Prop :=
  ∀ (i : Nat) (r : Ref) (info : RootInfo), fr.roots[i]? = some (some r) →
    fr.body.roots[i]? = some info → refHasType prog tys info.ty r = true

/-- The lane copies `frameViolation` checks in a frame. -/
def frameLaneCopies (fr : Frame) : Array LaneCopy :=
  fr.borrows.map (·.2) ++ ((fr.pending.map (·.copies)).getD #[]) ++
    fr.sessions.flatMap (·.2.2) ++ workCopies fr.work

/-- A lane copy: its cell is of the copy's type and holds a value, and the place it copies is a
    reference of that type. -/
def CopyOk (prog : Program) (st : InterpState) (copy : LaneCopy) : Prop :=
  st.tys[copy.cell]? = some copy.ty ∧ (∃ x, st.cells[copy.cell]? = some (some x)) ∧
    refHasType prog st.tys copy.ty copy.loc = true

def CopiesOk (prog : Program) (st : InterpState) (fr : Frame) : Prop :=
  ∀ copy ∈ frameLaneCopies fr, CopyOk prog st copy

/-- The values and references a work item holds are of their types. -/
def ItemOk (prog : Program) (tys : Array TypeId) (fr : Frame) (item : Item) : Prop :=
  (∀ p ∈ itemValues prog fr item, hasType prog tys (typeFuel prog) p.1 p.2 = true) ∧
  (∀ p ∈ itemRefs prog item, refHasType prog tys p.1 p.2 = true)

def WorkOk (prog : Program) (tys : Array TypeId) (fr : Frame) : Prop :=
  ∀ item ∈ fr.work, ItemOk prog tys fr item

def SessionsOk (prog : Program) (st : InterpState) (fuel : Nat) (fr : Frame) : Prop :=
  ∀ e ∈ fr.sessions, frameViolation prog st fuel e.2.1 = none

/-- The invariant of a frame, part by part. -/
structure FrameOk (prog : Program) (st : InterpState) (fuel : Nat) (fr : Frame) : Prop where
  env : EnvTyped prog st.tys fr
  roots : RootsOk prog st.tys fr
  copies : CopiesOk prog st fr
  work : WorkOk prog st.tys fr
  sessions : SessionsOk prog st fuel fr

theorem orElse_eq_none {α : Type} (a b : Option α) : (a <|> b) = none ↔ a = none ∧ b = none := by
  cases a <;> simp

theorem cellViolation_eq_none (prog : Program) (st : InterpState) :
    cellViolation prog st = none ↔ CellsOk prog st := by
  unfold cellViolation CellsOk
  by_cases hs : st.tys.size = st.cells.size
  · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and,
      Array.findSome?_eq_none_iff]
    constructor
    · intro h id x ty hx hty
      have hmem : ((some x, ty), id) ∈ (st.cells.zip st.tys).zipIdx := by
        rw [Array.mem_zipIdx_iff_getElem?, Array.getElem?_zip_eq_some]
        exact ⟨hx, hty⟩
      have := h _ hmem
      simp only at this
      split at this <;> simp_all
    · rintro h ⟨⟨v, ty⟩, i⟩ hmem
      rw [Array.mem_zipIdx_iff_getElem?, Array.getElem?_zip_eq_some] at hmem
      cases v with
      | none => rfl
      | some x => simp [h i x ty hmem.1 hmem.2]
  · simp [hs]

theorem frameViolation_eq_none (prog : Program) (st : InterpState) (fuel : Nat)
    (fr : Frame) : frameViolation prog st (fuel + 1) fr = none ↔ FrameOk prog st fuel fr := by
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
    · intro i r info hr hinfo
      rw [Array.findSome?_eq_none_iff] at hroots
      have hmem : ((some r, info), i) ∈ (fr.roots.zip fr.body.roots).zipIdx := by
        rw [Array.mem_zipIdx_iff_getElem?, Array.getElem?_zip_eq_some]
        exact ⟨hr, hinfo⟩
      have := hroots _ hmem
      simp only at this
      split at this <;> simp_all
    · intro copy hcopy
      rw [Array.findSome?_eq_none_iff] at hcopies
      have := hcopies copy hcopy
      unfold CopyOk
      split at this
      · rename_i ty x hty hx
        split at this
        · simp at this
        · split at this
          · rename_i hne href
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
            subst hne
            exact ⟨hty, ⟨x, hx⟩, href⟩
          · simp at this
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
      cases r with
      | none => rfl
      | some r => simp [hroots i r info hmem.1 hmem.2]
    · rw [Array.findSome?_eq_none_iff]
      intro copy hcopy
      obtain ⟨hty, ⟨x, hx⟩, href⟩ := hcopies copy hcopy
      simp [hx, hty, href]
    · rw [List.findSome?_eq_none_iff]
      intro item hitem
      obtain ⟨hv, hr⟩ := hwork item hitem
      rw [orElse_eq_none, List.findSome?_eq_none_iff, List.findSome?_eq_none_iff]
      exact ⟨fun p hp => by simp [hv p hp], fun p hp => by simp [hr p hp]⟩
    · rw [Array.findSome?_eq_none_iff]
      exact hsess

/-- The machine's shape, `Machine.violation`'s checks before the typing of its frames, for a
    machine `fr :: rest`: every caller waits for a call, and every frame has its shape. -/
structure ShapeOk (fr : Frame) (rest : List Frame) : Prop where
  callers : ∀ f ∈ rest, f.pending.isSome = true
  top : frameShapeViolation true fr = none
  others : ∀ f ∈ rest, frameShapeViolation false f = none

theorem findSome_zipIdx_shape (rest : List Frame) (k : Nat) (hk : 0 < k) :
    (rest.zipIdx k).findSome? (fun (p : Frame × Nat) => frameShapeViolation (p.2 == 0) p.1) = none ↔
      ∀ f ∈ rest, frameShapeViolation false f = none := by
  induction rest generalizing k with
  | nil => simp
  | cons f rest ih =>
    simp only [List.zipIdx_cons, List.findSome?_cons]
    have hne : (k == 0) = false := by simp; omega
    rw [hne]
    cases h : frameShapeViolation false f with
    | some _ => simp [h]
    | none =>
      simp only [ih (k + 1) (by omega), List.mem_cons, forall_eq_or_imp, h, true_and]

theorem shapes_none (fr : Frame) (rest : List Frame) :
    ((fr :: rest).zipIdx.findSome? fun (p : Frame × Nat) => frameShapeViolation (p.2 == 0) p.1) =
      none ↔ frameShapeViolation true fr = none ∧ ∀ f ∈ rest, frameShapeViolation false f = none := by
  rw [List.zipIdx_cons, List.findSome?_cons]
  cases h : frameShapeViolation (0 == 0) fr with
  | some _ => simp_all
  | none =>
    simp only [beq_self_eq_true] at h
    simp only [true_and]
    exact findSome_zipIdx_shape rest _ (by omega)

theorem callers_none (rest : List Frame) :
    (rest.findSome? fun f => if f.pending.isSome then (none : Option String)
      else some s!"f{f.func}: a caller waiting for no call") = none ↔
      ∀ f ∈ rest, f.pending.isSome = true := by
  rw [List.findSome?_eq_none_iff]
  exact forall₂_congr fun f _ => by split <;> simp_all

/-- A machine `fr :: rest` has no violation exactly when it has its shape, its cells are typed
    and each of its frames is. -/
theorem violation_cons (prog : Program) (st : InterpState) (m : Machine) (fr : Frame)
    (rest : List Frame) (hm : m.frames = fr :: rest) :
    Machine.violation prog st m = none ↔
      ShapeOk fr rest ∧ CellsOk prog st ∧ FrameOk prog st 1023 fr ∧
        ∀ f ∈ rest, FrameOk prog st 1023 f := by
  obtain ⟨frames⟩ := m
  simp only at hm
  subst hm
  have hframes : (List.findSome? (frameViolation prog st 1024) (fr :: rest)) = none ↔
      FrameOk prog st 1023 fr ∧ ∀ f ∈ rest, FrameOk prog st 1023 f := by
    rw [List.findSome?_eq_none_iff, List.forall_mem_cons, frameViolation_eq_none]
    exact and_congr_right fun _ => forall₂_congr fun f _ => frameViolation_eq_none prog st 1023 f
  unfold Machine.violation
  simp only [orElse_eq_none, cellViolation_eq_none, List.isEmpty_cons, Bool.false_eq_true,
    ↓reduceIte, true_and, List.drop_succ_cons, List.drop_zero]
  rw [shapes_none, callers_none, hframes]
  constructor
  · rintro ⟨hc, hca, ⟨ht, hsh⟩, hf⟩
    exact ⟨⟨hca, ht, hsh⟩, hc, hf⟩
  · rintro ⟨⟨hca, ht, hsh⟩, hc, hf⟩
    exact ⟨hc, hca, ⟨ht, hsh⟩, hf⟩

end Fe.Sem
