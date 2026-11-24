import Fe.Sem.Theory.StmtPreservation.Store

/-!
# Preservation for the work items of a drop

`dropParts`, `dropPart` and `destroy` replace their item by items that hold nothing the invariant
types (`dropPart`, `destroy`), or the same values (`dropParts` of the parts left).  Covered here:
drops of a value (`DropSrc.value`), except a part passed to a destructor (`DropRead.call`, whose
argument's typing needs the destructor's parameter type); `dropParts` and a `dropPart` with no
variant checks left, of either source.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

theorem mem_workCopies (c : LaneCopy) :
    ∀ l : List Item, c ∈ workCopies l ↔ ∃ i ∈ l, c ∈ itemCopies i
  | [] => by simp [workCopies_nil]
  | a :: l => by
    rw [workCopies_cons, Array.mem_append, mem_workCopies c l]
    simp

/-- Each item of `new` holds only values, references and lane copies that `item` holds. -/
def Covered (prog : Program) (fr : Frame) (item : Item) (new : List Item) : Prop :=
  ∀ i ∈ new, (∀ p ∈ itemValues prog fr i, p ∈ itemValues prog fr item) ∧
    (∀ p ∈ itemRefs prog i, p ∈ itemRefs prog item) ∧ (∀ c ∈ itemCopies i, c ∈ itemCopies item)

/-- An item that holds nothing the invariant types. -/
def Inert (prog : Program) (fr : Frame) (i : Item) : Prop :=
  itemValues prog fr i = [] ∧ itemRefs prog i = [] ∧ itemCopies i = #[] ∧ i.waits = false ∧
    gotOk i = true

theorem covered_of_inert {prog : Program} {fr : Frame} {item : Item} {new : List Item}
    (h : ∀ i ∈ new, Inert prog fr i) : Covered prog fr item new := by
  intro i hi
  obtain ⟨h1, h2, h3, -⟩ := h i hi
  refine ⟨?_, ?_, ?_⟩ <;> simp [h1, h2, h3]

/-- The innermost frame with its next work item replaced by items it covers. -/
theorem frameOk_replace {prog : Program} {st : InterpState} {fuel : Nat}
    {fr : Frame} {item : Item} {items new : List Item} (hwork : fr.work = item :: items)
    (hnew : Covered prog fr item new)
    (h : FrameOk prog st fuel fr) : FrameOk prog st fuel { fr with work := new ++ items } := by
  have hitem := h.work item (by rw [hwork]; exact List.mem_cons_self)
  refine ⟨h.env, h.roots, fun copy hcopy => h.copies copy ?_, fun i hi => ?_, h.sessions⟩
  · rw [mem_frameLaneCopies] at hcopy ⊢
    rw [hwork, workCopies_cons, Array.mem_append]
    simp only [workCopies_append, Array.mem_append] at hcopy
    rcases hcopy with hcopy | hcopy | hcopy
    · exact .inl hcopy
    · obtain ⟨i, hi, hc⟩ := (mem_workCopies copy new).1 hcopy
      exact .inr (.inl ((hnew i hi).2.2 copy hc))
    · exact .inr (.inr hcopy)
  · rw [List.mem_append] at hi
    rcases hi with hi | hi
    · obtain ⟨hv, hr, -⟩ := hnew i hi
      refine ⟨fun p hp => ?_, fun p hp => hitem.2 p (hr p hp)⟩
      rw [itemValues_with_work] at hp
      exact hitem.1 p (hv p hp)
    · have := h.work i (by rw [hwork]; exact List.mem_cons_of_mem _ hi)
      exact ⟨by rw [itemValues_with_work]; exact this.1, this.2⟩

/-- A step that replaces the innermost frame's next work item by items it covers. -/
theorem violation_replace {prog : Program} {st : InterpState} {m : Machine}
    {fr : Frame} {rest : List Frame} {item : Item} {items new : List Item}
    (hviol : Machine.violation prog st m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = item :: items) (hnew : Covered prog fr item new)
    (hgot : ∀ i ∈ new, gotOk i = true) (hwait : ∀ i ∈ new, i.waits = false)
    (hws : WorkShape fr.work) (hcall : ∀ f args, item ≠ .call f args) :
    Machine.violation prog st { m with frames := { fr with work := new ++ items } :: rest } = none :=
  violation_top hviol hm _ (frameOk_replace hwork hnew) fun h => frameShape_work h _ (fun i hi => by
    rcases List.mem_append.1 hi with hi | hi
    · exact hgot i hi
    · have := h.got
      rw [hwork] at this
      exact this i (List.mem_cons_of_mem _ hi)) (by
    cases new with
    | nil => rw [hwork] at hws; exact hws.head hcall
    | cons x new => simp [hwait x List.mem_cons_self])

/-- `violation_replace` for items that hold nothing. -/
theorem violation_replace_inert {prog : Program} {st : InterpState} {m : Machine}
    {fr : Frame} {rest : List Frame} {item : Item} {items new : List Item}
    (hviol : Machine.violation prog st m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = item :: items) (hnew : ∀ i ∈ new, Inert prog fr i)
    (hws : WorkShape fr.work) (hcall : ∀ f args, item ≠ .call f args) :
    Machine.violation prog st { m with frames := { fr with work := new ++ items } :: rest } = none :=
  violation_replace hviol hm hwork (covered_of_inert hnew) (fun i hi => (hnew i hi).2.2.2.2)
    (fun i hi => (hnew i hi).2.2.2.1) hws hcall

theorem stepWork_dropPart_nil (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (part : DropPartWork) (items : List Item) (hchecks : part.checks = [])
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (hviol : Machine.violation prog st m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = .dropPart part :: items) (hws : WorkShape fr.work)
    (hrun : RunsTo (stepWork prog host m fr rest (.dropPart part) items) st r s m' st' s') :
    Machine.violation prog st' m' = none := by
  simp only [stepWork, hchecks] at hrun
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hrun
  exact violation_replace_inert (new := [_]) hviol hm hwork
    (fun i hi => by
      simp only [List.mem_singleton] at hi; subst hi; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) hws (by simp)

theorem spec_list_foldlM {α β : Type} (f : β → α → InterpM ρ σ β)
    (hf : ∀ b a, Spec (f b a) fun _ => True) :
    ∀ (l : List α) (init : β), Spec (l.foldlM f init) fun _ => True
  | [], _ => spec_pure _ trivial
  | a :: l, init => spec_bind (hf init a) fun b _ => spec_list_foldlM f hf l b

theorem spec_projectValue (fr : Frame) (v : Value) (step : Step) :
    Spec (projectValue fr v step : InterpM ρ σ Value) fun _ => True := by
  unfold projectValue
  repeat' (first
    | with_reducible exact spec_value _ _
    | (unfold projectValue.indexValue)
    | spec_step
    | trivial)

theorem spec_tag (v : Value) : Spec (v.tag : InterpM ρ σ Nat) fun _ => True := by
  unfold Value.tag
  split
  · exact spec_pure _ trivial
  · exact spec_malformed _

/-- `afterDropRead` for a variant check or a variant's fields gives items that hold nothing. -/
theorem spec_afterDropRead (prog : Program) (fr : Frame) (read : DropRead) (got : Nat ⊕ Value)
    (hread : ∀ drop, read ≠ .call drop) :
    Spec (afterDropRead prog read got : InterpM ρ σ (List Item))
      fun l => ∀ i ∈ l, Inert prog fr i := by
  have htag : Spec (match got with
      | .inl tag => pure tag
      | .inr v => v.tag : InterpM ρ σ Nat) fun _ => True := by
    split
    · exact spec_pure _ trivial
    · exact spec_tag _
  unfold afterDropRead
  cases read with
  | check variant part =>
    refine spec_bind htag fun t _ => spec_pure _ ?_
    intro i hi
    split at hi
    · simp only [List.mem_singleton] at hi; subst hi; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp at hi
  | call drop => exact absurd rfl (hread drop)
  | fields src path ty =>
    refine spec_bind htag fun t _ => spec_bind (spec_typeInfo _ _) fun info _ => ?_
    split
    · refine spec_bind (spec_expectSome _ _) fun variant _ => spec_pure _ ?_
      intro i hi
      simp only [List.mem_map] at hi
      obtain ⟨_, _, rfl⟩ := hi
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact spec_malformed _

theorem spec_readForDrop_value (prog : Program) (fr : Frame) (v : Value) (path : List Step)
    (ty : TypeId) (read : DropRead) (hread : ∀ drop, read ≠ .call drop) :
    Spec (readForDrop prog fr (.value v) path ty read : InterpM ρ σ (List Item × Frame))
      fun p => p.2 = fr ∧ ∀ i ∈ p.1, Inert prog fr i := by
  unfold readForDrop
  exact spec_bind (spec_list_foldlM _ (fun _ _ => spec_projectValue _ _ _) _ _) fun x _ =>
    spec_bind (spec_afterDropRead prog fr read _ hread) fun l hl => spec_pure _ ⟨rfl, hl⟩

/-- A variant check on the way to a part of a dropped value. -/
theorem stepWork_dropPart_value (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (part : DropPartWork) (v : Value) (len variant : Nat) (ty : TypeId)
    (checks : List (Nat × Nat × TypeId)) (items : List Item) (hsrc : part.src = .value v)
    (hchecks : part.checks = (len, variant, ty) :: checks)
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (hviol : Machine.violation prog st m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = .dropPart part :: items) (hws : WorkShape fr.work)
    (hrun : RunsTo (stepWork prog host m fr rest (.dropPart part) items) st r s m' st' s') :
    Machine.violation prog st' m' = none := by
  simp only [stepWork, hchecks, hsrc] at hrun
  obtain ⟨⟨work, fr₁⟩, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨rfl, rfl, rfl, hinert⟩ := spec_readForDrop_value prog fr v _ ty _
    (fun _ h => by cases h) _ _ _ _ _ _ h₁
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
  exact violation_replace_inert hviol hm hwork hinert hws (by simp)

/-- `destroy` of a part of a dropped value, unless the part is passed to its type's destructor. -/
theorem stepWork_destroy_value (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (v : Value) (path : List Step) (ty : TypeId) (fieldWise : Bool)
    (items : List Item)
    (hnocall : ∀ info, prog.types[ty]? = some info → info.dropImpl = none ∨ fieldWise = true)
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (hviol : Machine.violation prog st m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = .destroy (.value v) path ty fieldWise :: items) (hws : WorkShape fr.work)
    (hrun : RunsTo (stepWork prog host m fr rest (.destroy (.value v) path ty fieldWise) items) st r s
      m' st' s') :
    Machine.violation prog st' m' = none := by
  simp only [stepWork] at hrun
  obtain ⟨info, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hinfo, hst, hs⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₁
  rw [hst, hs] at h₂
  have finish : ∀ x : InterpM ρ σ (List Item × Frame),
      Spec x (fun p => p.2 = fr ∧ ∀ i ∈ p.1, Inert prog fr i) →
      RunsTo (x >>= fun p => pure { m with frames := { p.2 with work := p.1 ++ items } :: rest })
        st r s m' st' s' →
      Machine.violation prog st' m' = none := by
    intro x hx hr
    obtain ⟨⟨work, fr₁⟩, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ hr
    obtain ⟨rfl, rfl, rfl, hinert⟩ := hx _ _ _ _ _ _ h₂
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₃
    exact violation_replace_inert hviol hm hwork hinert hws (by simp)
  have destroys : ∀ (l : List Item), (∀ i ∈ l, ∃ src p t, i = .destroy src p t false) →
      ∀ i ∈ l, Inert prog fr i := by
    intro l hl i hi
    obtain ⟨_, _, _, rfl⟩ := hl i hi
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  split at h₂
  · exact finish _ (spec_pure _ ⟨rfl, by simp⟩) h₂
  · split at h₂
    · rcases hnocall info hinfo with h | h <;> simp_all
    · split at h₂
      · exact finish _ (spec_readForDrop_value prog fr v path ty (.fields (.value v) path ty)
          (fun _ h => by cases h)) h₂
      · refine finish _ (spec_pure _ ⟨rfl, destroys _ fun i hi => ?_⟩) h₂
        simp only [List.mem_map] at hi
        obtain ⟨_, _, rfl⟩ := hi
        exact ⟨_, _, _, rfl⟩
      · obtain ⟨tys, st₃, s₃, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
        obtain ⟨-, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₃
        refine finish _ (spec_pure _ ⟨rfl, destroys _ fun i hi => ?_⟩) h₄
        simp only [List.mem_map] at hi
        obtain ⟨_, _, rfl⟩ := hi
        exact ⟨_, _, _, rfl⟩

theorem spec_list_allM {α : Type} (p : α → InterpM ρ σ Bool) (hp : ∀ a, Spec (p a) fun _ => True) :
    ∀ l : List α, Spec (l.allM p) fun _ => True
  | [] => spec_pure _ trivial
  | a :: l => by
    rw [List.allM_cons]
    refine spec_bind (hp a) fun b _ => ?_
    split
    · exact spec_list_allM p hp l
    · exact spec_pure _ trivial

theorem spec_list_filterMapM {α β : Type} (f : α → InterpM ρ σ (Option β))
    (hf : ∀ a, Spec (f a) fun _ => True) : ∀ l : List α, Spec (l.filterMapM f) fun _ => True
  | [] => by rw [List.filterMapM_nil]; exact spec_pure _ trivial
  | a :: l => by
    rw [List.filterMapM_cons]
    refine spec_bind (hf a) fun b _ => ?_
    split
    · exact spec_list_filterMapM f hf l
    · exact spec_bind (spec_list_filterMapM f hf l) fun _ _ => spec_pure _ trivial

theorem spec_partTy (prog : Program) (ty : TypeId) (path : Array DropStep) :
    Spec (partTy prog ty path : InterpM ρ σ TypeId) fun _ => True :=
  spec_array_foldlM _ (fun _ _ => spec_stepTy _ _ _) _ _

/-- `dropParts`: the next part, if its flags say it is initialized, then the parts left. -/
theorem stepWork_dropParts_cons (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (src : DropSrc) (ty : TypeId) (part : DropPart) (parts : List DropPart)
    (fieldWise : Bool) (items : List Item)
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (hviol : Machine.violation prog st m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = .dropParts src ty (part :: parts) fieldWise :: items) (hws : WorkShape fr.work)
    (hrun : RunsTo (stepWork prog host m fr rest (.dropParts src ty (part :: parts) fieldWise) items)
      st r s m' st' s') :
    Machine.violation prog st' m' = none := by
  simp only [stepWork] at hrun
  obtain ⟨flagged, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨rfl, rfl, -⟩ := (by
    rw [← Array.allM_toList]
    exact spec_list_allM _ (fun _ => spec_expectSome _ _) _ :
      Spec (part.flags.allM fun flag => expectSome s!"no drop flag {flag}" fr.flags[flag]? :
        InterpM ρ σ Bool) fun _ => True) _ _ _ _ _ _ h₁
  obtain ⟨checks, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨rfl, rfl, -⟩ := spec_list_filterMapM _ (fun a => by
    split
    · exact spec_bind (spec_partTy _ _ _) fun _ _ => spec_pure _ trivial
    · exact spec_pure _ trivial) _ _ _ _ _ _ _ h₂
  obtain ⟨pty, st₃, s₃, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₃
  obtain ⟨rfl, rfl, -⟩ := spec_partTy _ _ _ _ _ _ _ _ _ h₃
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₄
  have hcov : ∀ pth : List Step, Covered prog fr (.dropParts src ty (part :: parts) fieldWise)
      ((if flagged then [Item.dropPart ⟨src, pth, pty, checks, fieldWise && part.path.isEmpty⟩]
        else []) ++ [.dropParts src ty parts fieldWise]) := by
    intro pth i hi
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · split at hi
      · simp only [List.mem_singleton] at hi
        subst hi
        exact ⟨by simp [itemValues], by simp [itemRefs], by simp [itemCopies]⟩
      · simp at hi
    · exact ⟨fun p hp => by cases src <;> simp_all [itemValues], by simp [itemRefs],
        by simp [itemCopies]⟩
  rw [show ∀ (a : List Item) b c, a ++ b :: c = (a ++ [b]) ++ c from by simp]
  exact violation_replace hviol hm hwork (hcov _)
    (by cases flagged <;> simp [gotOk]) (by cases flagged <;> simp [Item.waits]) hws (by simp)

end Fe.Sem

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- The frame with its work replaced by items whose values and references are typed, and which
    hold no lane copy. -/
theorem frameOk_set_work {prog : Program} {st : InterpState} {fuel : Nat} {fr : Frame}
    (h : FrameOk prog st fuel fr) (new : List Item) (hok : ∀ i ∈ new, ItemOk prog st.tys fr i)
    (hcopies : ∀ i ∈ new, itemCopies i = #[]) : FrameOk prog st fuel { fr with work := new } := by
  refine ⟨h.env, h.roots, fun copy hcopy => h.copies copy ?_, fun i hi => ?_, h.sessions⟩
  · rw [mem_frameLaneCopies] at hcopy ⊢
    rcases hcopy with hcopy | hcopy
    · exact .inl hcopy
    · obtain ⟨i, hi, hc⟩ := (mem_workCopies copy new).1 hcopy
      rw [hcopies i hi] at hc
      simp at hc
  · obtain ⟨h1, h2⟩ := hok i hi
    exact ⟨by rw [itemValues_with_work]; exact h1, h2⟩

theorem valueTy_run (fr : Frame) (v : ValueId) (st : InterpState) (r : ρ) (s : σ) (ty : TypeId)
    (st' : InterpState) (s' : σ) (h : RunsTo (fr.valueTy v : InterpM ρ σ TypeId) st r s ty st' s') :
    ∃ info, fr.body.values[v]? = some info ∧ info.ty = ty ∧ st' = st ∧ s' = s := by
  unfold Frame.valueTy at h
  rw [map_eq_pure_bind] at h
  obtain ⟨info, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨hinfo, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₁
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
  exact ⟨info, hinfo, rfl, rfl, rfl⟩

/-- `Drop` of a value or a place: the work of destroying its parts, then `finish`. -/
theorem statementWork_drop (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (statement : Statement) (target : DropTarget)
    (hkind : statement.kind = .drop target) (st : InterpState) (r : ρ) (s : σ)
    (m' : Machine) (st' : InterpState) (s' : σ) (hviol : Machine.violation prog st m = none)
    (hm : m.frames = fr :: rest)
    (hrun : RunsTo (statementWork prog host m fr rest statement) st r s m' st' s') :
    Machine.violation prog st' m' = none := by
  simp only [statementWork, hkind] at hrun
  obtain ⟨drops, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨-, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₁
  obtain ⟨parts, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨rfl, rfl, -⟩ := spec_map (P := fun _ => True) (spec_expectSome _ _) _ _ _ _ _ _ h₂
  split at h₃
  · rename_i v
    obtain ⟨ty, st₃, s₃, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₃
    obtain ⟨info, hinfo, rfl, rfl, rfl⟩ := valueTy_run _ _ _ _ _ _ _ _ h₃
    obtain ⟨x, st₄, s₄, h₄, h₅⟩ := runI_bind _ _ _ _ _ _ _ _ h₄
    obtain ⟨hx, rfl, rfl⟩ := value_run _ _ _ _ _ _ _ _ h₄
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₅
    refine violation_top hviol hm _ (fun h => frameOk_set_work h _ ?_ ?_)
      fun h => frameShape_work h _ (by simp [GotOk, gotOk]) (by simp [Item.waits])
    · intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl
      · refine ⟨fun p hp => ?_, by simp [itemRefs]⟩
        simp only [itemValues, List.mem_singleton] at hp
        subst hp
        exact h.env _ _ _ hx hinfo
      · exact ⟨by simp [itemValues], by simp [itemRefs]⟩
    · intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl <;> rfl
  · obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₃
    refine violation_top hviol hm _ (fun h => frameOk_set_work h _ ?_ ?_)
      fun h => frameShape_work h _ (by simp [GotOk, gotOk]) (by simp [Item.waits])
    · intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl <;> exact ⟨by simp [itemValues], by simp [itemRefs]⟩
    · intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl <;> rfl

end Fe.Sem
