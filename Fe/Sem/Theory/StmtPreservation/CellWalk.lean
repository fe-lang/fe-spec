import Fe.Sem.Theory.StmtPreservation.CellStore
import Fe.Sem.Theory.StmtPreservation.Args

/-!
# Walks from a cell

A place walk (`walkPlain`) from a reference into a cell stays in the cell, and the type it ends
at is the one the cell's type has at the path it ends at (`cellPathTy`): a reference into a cell
of the type the walk starts from (`refHasType`) gives one of the type it ends at.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- The cell step a place step becomes in a cell. -/
def StepCell : Step → CellStep → Prop
  | .field i, cs => cs = .field i
  | .variantField v i, cs => cs = .variant v i
  | .index _, cs => ∃ n, cs = .index n
  | .entry _, _ => False

/-- The type one cell step reaches from `ty`. -/
def cellStepTy (prog : Program) (ty : TypeId) (step : CellStep) : Option TypeId := do
  let info ← prog.types[ty]?
  match info.kind, step with
  | .tuple fields, .field i | .closure fields, .field i => fields[i]?
  | .struct fields, .field i => (·.ty) <$> fields[i]?
  | .array elem _, .index _ => some elem
  | .enum variants, .variant v i => variants[v]? >>= (·.fields[i]?)
  | _, _ => none

theorem cellPathTy_cons (prog : Program) (ty : TypeId) (step : CellStep) (rest : List CellStep) :
    cellPathTy prog ty (step :: rest) =
      (cellStepTy prog ty step).bind fun t => cellPathTy prog t rest := by
  simp only [cellPathTy, cellStepTy, bind, Option.bind]
  cases prog.types[ty]? with
  | none => rfl
  | some info =>
    simp only
    split <;> rename_i heq <;> simp only [heq] <;> rfl

theorem cellPathTy_append (prog : Program) (p q : List CellStep) :
    ∀ ty : TypeId,
      cellPathTy prog ty (p ++ q) = (cellPathTy prog ty p).bind fun t => cellPathTy prog t q := by
  induction p with
  | nil => intro ty; simp [cellPathTy]
  | cons step p ih =>
    intro ty
    rw [List.cons_append, cellPathTy_cons, cellPathTy_cons, Option.bind_assoc]
    simp only [ih]

/-- The type `stepTy` gives is the one a cell's type has one step on. -/
theorem stepTy_cell (prog : Program) (ty : TypeId) (step : Step) (st : InterpState) (r : ρ)
    (s : σ) (part : TypeId) (st' : InterpState) (s' : σ)
    (h : RunsTo (stepTy prog ty step : InterpM ρ σ TypeId) st r s part st' s') :
    st' = st ∧ s' = s ∧ ∀ cs, StepCell step cs → cellStepTy prog ty cs = some part := by
  unfold stepTy at h
  obtain ⟨info, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨hty, rfl, rfl⟩ := typeInfo_run h₁
  obtain ⟨iname, kind, _⟩ := info
  cases step with
  | entry key =>
    cases kind <;> exact absurd h₂ (runI_unsupported _ _ _ _ _ _ _)
  | field i =>
    cases kind
    case tuple fs | closure fs =>
      obtain ⟨hx, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₂
      exact ⟨rfl, rfl, fun cs hcs => by subst hcs; simp [cellStepTy, hty, hx]⟩
    case struct fs =>
      dsimp only at h₂
      rw [map_eq_pure_bind] at h₂
      obtain ⟨fi, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
      obtain ⟨hx, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₂
      obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₃
      exact ⟨rfl, rfl, fun cs hcs => by subst hcs; simp [cellStepTy, hty, hx]⟩
    all_goals exact absurd h₂ (runI_malformed _ _ _ _ _ _ _)
  | variantField v i =>
    cases kind
    case enum vs =>
      obtain ⟨variant, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
      obtain ⟨hv, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₂
      obtain ⟨hx, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₃
      exact ⟨rfl, rfl, fun cs hcs => by subst hcs; simp [cellStepTy, hty, hv, hx]⟩
    all_goals exact absurd h₂ (runI_malformed _ _ _ _ _ _ _)
  | index ix =>
    cases kind
    case array elem len =>
      obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
      exact ⟨rfl, rfl, fun cs ⟨n, hcs⟩ => by subst hcs; simp [cellStepTy, hty]⟩
    all_goals exact absurd h₂ (runI_malformed _ _ _ _ _ _ _)

/-- The cell steps place steps become, step by step. -/
def StepsCell : List Step → List CellStep → Prop
  | [], [] => True
  | step :: steps, cs :: css => StepCell step cs ∧ StepsCell steps css
  | _, _ => False

/-- A step of a place from a cell reference stays in the cell, one cell step on. -/
theorem spec_refStep_cell (prog : Program) (fr : Frame) (id : Nat) (path : List CellStep)
    (ty : TypeId) (step : Step) :
    Spec (refStep prog fr (.cell id path) ty step : InterpM ρ σ (Ref × TypeId)) fun p =>
      ∃ cs, StepCell step cs ∧ p.1 = .cell id (path ++ [cs]) ∧ cellStepTy prog ty cs = some p.2 := by
  intro st r s p st' s' h
  unfold refStep at h
  obtain ⟨part, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨rfl, rfl, hpart⟩ := stepTy_cell _ _ _ _ _ _ _ _ _ h₁
  obtain ⟨info, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨-, rfl, rfl⟩ := typeInfo_run h₂
  dsimp only at h₃
  cases step with
  | field i =>
    simp only [pure_bind] at h₃
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₃
    exact ⟨rfl, rfl, _, rfl, rfl, hpart _ rfl⟩
  | variantField v i =>
    simp only [pure_bind] at h₃
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₃
    exact ⟨rfl, rfl, _, rfl, rfl, hpart _ rfl⟩
  | index ix =>
    simp only [map_eq_pure_bind, bind_assoc, pure_bind] at h₃
    obtain ⟨n, st₅, s₅, h₅, h₆⟩ := runI_bind _ _ _ _ _ _ _ _ h₃
    obtain ⟨rfl, rfl, -⟩ := spec_indexNat _ _ _ _ _ _ _ _ h₅
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₆
    exact ⟨rfl, rfl, _, ⟨n, rfl⟩, rfl, hpart _ ⟨n, rfl⟩⟩
  | entry key =>
    obtain ⟨cs, st₄, s₄, h₃, -⟩ := runI_bind _ _ _ _ _ _ _ _ h₃
    exact absurd h₃ (runI_unsupported _ _ _ _ _ _ _)

/-- A walk from a cell reference with no `Entry` stays in the cell, along cell steps that the
    walk's steps become, at the type the cell's type has there. -/
theorem spec_walkPlain_cell (prog : Program) (fr : Frame) (id : Nat) :
    ∀ (steps : List Step) (path : List CellStep) (ty : TypeId), NoEntry steps →
      Spec (walkPlain prog fr (.cell id path) ty steps : InterpM ρ σ (Ref × TypeId × List Step))
        fun p => p.2.2 = [] ∧ ∃ css, StepsCell steps css ∧
          p.1 = .cell id (path ++ css) ∧ cellPathTy prog ty css = some p.2.1
  | [], path, ty, _ => by
    unfold walkPlain
    exact spec_pure _ ⟨rfl, [], trivial, by simp, rfl⟩
  | step :: more, path, ty, hno => by
    cases step with
    | entry key => exact absurd (List.mem_cons_self) (hno key)
    | field i | variantField v i | index index =>
      unfold walkPlain
      refine spec_bind (spec_refStep_cell _ _ _ _ _ _) fun p hp => ?_
      obtain ⟨cs, hcs, hp1, hty⟩ := hp
      obtain ⟨r₁, ty₁⟩ := p
      simp only at hp1 hty
      subst hp1
      intro st r s q st' s' h
      obtain ⟨rfl, rfl, hq, css, hcss, hr, hpath⟩ := spec_walkPlain_cell prog fr id more
        (path ++ [cs]) ty₁ (fun key hk => hno key (List.mem_cons_of_mem _ hk)) _ _ _ _ _ _ h
      refine ⟨rfl, rfl, hq, cs :: css, ⟨hcs, hcss⟩, by simp [hr], ?_⟩
      rw [cellPathTy_cons, hty]
      exact hpath

/-- A store's value is of the type its place has: the type a walk of `steps` from `ty` ends at,
    along whichever cell steps they become.  (An invariant clause `Machine.violation` does not
    state: `itemValues` types the stored value by `vty` and `itemRefs` the walk's start by `ty`,
    but nothing ties `vty` to `ty` and `steps`.  The checker's rule for `Store` gives it where the
    item is made.) -/
def StorePlaceTy (prog : Program) (ty : TypeId) (steps : List Step) (vty : TypeId) : Prop :=
  ∀ css, StepsCell steps css → cellPathTy prog ty css = some vty

/-- A store through a place in a cell: the cell is written, the frame is left with `finish` in
    place of the item. -/
theorem stepWork_walk_store_cell (prog : Program) (host : Host ρ σ) (hdepth : TypeDepth prog)
    (m : Machine) (fr : Frame) (rest : List Frame) (id : Nat) (path : List CellStep) (ty : TypeId)
    (steps : List Step) (vty : TypeId) (v : Value) (items : List Item) (hsteps : NoEntry steps)
    (hplace : StorePlaceTy prog ty steps vty)
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (hviol : Machine.violation prog st m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = .walk (.cell id path) ty steps (.store vty v) :: items)
    (hrun : RunsTo (stepWork prog host m fr rest (.walk (.cell id path) ty steps
      (.store vty v)) items) st r s m' st' s') :
    Machine.violation prog st' m' = none := by
  obtain ⟨⟨hca, ht, hsh⟩, hc, hfr, hrest⟩ := (violation_cons _ _ _ _ _ hm).1 hviol
  have hitem := hfr.work _ (by rw [hwork]; exact List.mem_cons_self)
  have hv : hasType prog st.tys (typeFuel prog) vty v = true := hitem.1 (vty, v) (by simp [itemValues])
  have href : refHasType prog st.tys ty (.cell id path) = true := hitem.2 (ty, .cell id path) (by simp [itemRefs])
  simp only [refHasType] at href
  obtain ⟨T, hT, hpathT⟩ : ∃ T, st.tys[id]? = some T ∧ cellPathTy prog T path = some ty := by
    cases h : st.tys[id]? with
    | none => simp [h] at href
    | some T => rw [h] at href; exact ⟨T, rfl, by simpa using href⟩
  simp only [stepWork] at hrun
  obtain ⟨⟨r₁, ty₁, steps₁⟩, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨rfl, rfl, rfl, css, hcss, hr₁, hty₁⟩ :=
    spec_walkPlain_cell prog fr id steps path ty hsteps _ _ _ _ _ _ h₁
  simp only at hr₁ hty₁
  subst hr₁
  simp only [afterPlace, storeRef] at h₂
  obtain ⟨⟨work, fr₁⟩, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₃
  obtain ⟨u, st₃, s₃, h₄, h₅⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨hw, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₅
  simp only [Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  have hpath : cellPathTy prog T (path ++ css) = some vty := by
    rw [cellPathTy_append, hpathT]
    exact hplace css hcss
  obtain ⟨rfl, hc', hext⟩ := writeCell_ok hdepth hc hT hpath hv h₄
  refine (violation_cons _ _ _ _ _ rfl).2 ⟨⟨hca, ?_, hsh⟩, hc', ?_, fun f hf => (hrest f hf).ext hext⟩
  · exact (frameShape_iff _ _).2
      (frameShape_prepend ((frameShape_iff _ _).1 ht) hwork .finish [] (by simp [gotOk]) rfl)
  · exact (frameOk_replace_item (new := .finish) hwork ⟨rfl, rfl, rfl⟩ hfr).ext hext

/-- The innermost frame with its next work item replaced by one whose values are typed and that
    holds no reference or lane copy. -/
theorem frameOk_replace_typed {prog : Program} {st : InterpState} {fuel : Nat}
    {fr : Frame} {item new : Item} {items : List Item} (hwork : fr.work = item :: items)
    (hnew : itemRefs prog new = [] ∧ itemCopies new = #[])
    (hok : ∀ p ∈ itemValues prog fr new, hasType prog st.tys (typeFuel prog) p.1 p.2 = true)
    (h : FrameOk prog st fuel fr) : FrameOk prog st fuel { fr with work := new :: items } := by
  have h' := frameOk_drop_item hwork h
  refine ⟨h.env, h.roots, fun copy hcopy => h'.copies copy ?_, fun i hi => ?_, h.sessions⟩
  · rw [mem_frameLaneCopies] at hcopy ⊢
    simp only [workCopies_cons, hnew.2, Array.empty_append] at hcopy
    exact hcopy
  · rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨by rw [itemValues_with_work]; exact hok, by simp [hnew.1]⟩
    · exact h'.work i hi

/-- A load through a place in a cell: the part of the cell's value the place reaches is
    defined. -/
theorem stepWork_walk_load_cell (prog : Program) (host : Host ρ σ) (hdepth : TypeDepth prog)
    (m : Machine) (fr : Frame) (rest : List Frame) (id : Nat) (path : List CellStep) (ty : TypeId)
    (steps : List Step) (result : ValueId) (lty : TypeId) (items : List Item)
    (hsteps : NoEntry steps)
    (hplace : ∀ info, fr.body.values[result]? = some info → StorePlaceTy prog ty steps info.ty)
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (hviol : Machine.violation prog st m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = .walk (.cell id path) ty steps (.load result lty) :: items)
    (hrun : RunsTo (stepWork prog host m fr rest (.walk (.cell id path) ty steps
      (.load result lty)) items) st r s m' st' s') :
    Machine.violation prog st' m' = none := by
  obtain ⟨⟨hca, ht, hsh⟩, hc, hfr, hrest⟩ := (violation_cons _ _ _ _ _ hm).1 hviol
  have hitem := hfr.work _ (by rw [hwork]; exact List.mem_cons_self)
  have href : refHasType prog st.tys ty (.cell id path) = true :=
    hitem.2 (ty, .cell id path) (by simp [itemRefs])
  simp only [refHasType] at href
  obtain ⟨T, hT, hpathT⟩ : ∃ T, st.tys[id]? = some T ∧ cellPathTy prog T path = some ty := by
    cases h : st.tys[id]? with
    | none => simp [h] at href
    | some T => rw [h] at href; exact ⟨T, rfl, by simpa using href⟩
  simp only [stepWork] at hrun
  obtain ⟨⟨r₁, ty₁, steps₁⟩, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hst₁, hs₁, rfl, css, hcss, hr₁, hty₁⟩ :=
    spec_walkPlain_cell prog fr id steps path ty hsteps _ _ _ _ _ _ h₁
  subst st₁ s₁
  simp only at hr₁ hty₁
  subst hr₁
  simp only [afterPlace, loadRef] at h₂
  obtain ⟨⟨work, fr₁⟩, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨x, st₃, s₃, h₄, h₅⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨hw, hst₃, hs₃⟩ := runI_pure _ _ _ _ _ _ _ h₅
  simp only [Prod.mk.injEq] at hw
  obtain ⟨hw1, hw2⟩ := hw
  subst work fr₁ st₂ s₂
  obtain ⟨hm', hst', hs'⟩ := runI_pure _ _ _ _ _ _ _ h₃
  subst m' st' s'
  obtain ⟨w, hw, hget⟩ := readCell_inv _ _ _ _ _ _ _ _ h₄
  have hst₃ := keepsCells_readCell _ _ _ _ _ _ _ _ h₄
  subst st₃
  have hxty : ∀ info, fr.body.values[result]? = some info →
      hasType prog st.tys (typeFuel prog) info.ty x = true := by
    intro info hinfo
    have hpath : cellPathTy prog T (path ++ css) = some info.ty := by
      rw [cellPathTy_append, hpathT]
      exact hplace info hinfo css hcss
    have hwty := hc.2 id w T hw hT
    obtain ⟨f, hf⟩ := get_typed prog st.tys (path ++ css) T info.ty w x _ hwty hget hpath
    exact hasType_typeFuel_of_depth hdepth hf
  refine (violation_cons _ _ _ _ _ rfl).2 ⟨⟨hca, ?_, hsh⟩, hc, ?_, hrest⟩
  · exact (frameShape_iff _ _).2
      (frameShape_prepend ((frameShape_iff _ _).1 ht) hwork (.define result x) [] (by simp [gotOk])
        rfl)
  · refine frameOk_replace_typed hwork ⟨rfl, rfl⟩ (fun p hp => ?_) hfr
    simp only [itemValues] at hp
    split at hp
    · rename_i info hinfo
      simp only [List.mem_singleton] at hp
      subst hp
      exact hxty info hinfo
    · simp at hp

/-- A borrow of a place in a cell: the access to the place is defined. -/
theorem stepWork_walk_borrow_cell (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (id : Nat) (path : List CellStep) (ty : TypeId) (steps : List Step)
    (result : ValueId) (bty : TypeId) (isMut : Bool) (items : List Item) (hsteps : NoEntry steps)
    (hplace : ∀ info, fr.body.values[result]? = some info → ∃ tinfo kd target,
      prog.types[info.ty]? = some tinfo ∧ tinfo.kind = .capability kd target ∧
      StorePlaceTy prog ty steps target)
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (hviol : Machine.violation prog st m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = .walk (.cell id path) ty steps (.borrow result bty isMut) :: items)
    (hrun : RunsTo (stepWork prog host m fr rest (.walk (.cell id path) ty steps
      (.borrow result bty isMut)) items) st r s m' st' s') :
    Machine.violation prog st' m' = none := by
  obtain ⟨⟨hca, ht, hsh⟩, hc, hfr, hrest⟩ := (violation_cons _ _ _ _ _ hm).1 hviol
  have hitem := hfr.work _ (by rw [hwork]; exact List.mem_cons_self)
  have href : refHasType prog st.tys ty (.cell id path) = true :=
    hitem.2 (ty, .cell id path) (by simp [itemRefs])
  simp only [refHasType] at href
  obtain ⟨T, hT, hpathT⟩ : ∃ T, st.tys[id]? = some T ∧ cellPathTy prog T path = some ty := by
    cases h : st.tys[id]? with
    | none => simp [h] at href
    | some T => rw [h] at href; exact ⟨T, rfl, by simpa using href⟩
  simp only [stepWork] at hrun
  obtain ⟨⟨r₁, ty₁, steps₁⟩, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hst₁, hs₁, rfl, css, hcss, hr₁, hty₁⟩ :=
    spec_walkPlain_cell prog fr id steps path ty hsteps _ _ _ _ _ _ h₁
  subst st₁ s₁
  simp only at hr₁ hty₁
  subst hr₁
  simp only [afterPlace, packedLane?, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    wholeRef] at h₂
  obtain ⟨⟨work, fr₁⟩, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨hw, hst₂, hs₂⟩ := runI_pure _ _ _ _ _ _ _ h₂
  simp only [Prod.mk.injEq] at hw
  obtain ⟨hw1, hw2⟩ := hw
  subst work fr₁ st₂ s₂
  obtain ⟨hm', hst', hs'⟩ := runI_pure _ _ _ _ _ _ _ h₃
  subst m' st' s'
  refine (violation_cons _ _ _ _ _ rfl).2 ⟨⟨hca, ?_, hsh⟩, hc, ?_, hrest⟩
  · exact (frameShape_iff _ _).2
      (frameShape_prepend ((frameShape_iff _ _).1 ht) hwork (.define result _) [] (by simp [gotOk])
        rfl)
  · refine frameOk_replace_typed hwork ⟨rfl, rfl⟩ (fun p hp => ?_) hfr
    simp only [itemValues] at hp
    split at hp
    · rename_i info hinfo
      simp only [List.mem_singleton] at hp
      subst hp
      obtain ⟨tinfo, kd, target, htinfo, hkind, hpl⟩ := hplace info hinfo
      obtain ⟨k, hk⟩ := typeFuel_succ prog
      rw [hk]
      refine hasType_of_cap htinfo hkind ?_
      simp only [refHasType, hT, beq_iff_eq]
      rw [cellPathTy_append, hpathT]
      exact hpl css hcss
    · simp at hp

end Fe.Sem
