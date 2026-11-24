import Fe.Sem.Theory.StmtPreservation.Frame

/-!
# Preservation for the work items that need no cell or host

`stepWork` on `define`, `finish`, `release`, and the ends of `storeBacks` and `dropParts`: the
innermost frame changes, nothing else does.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- A machine whose innermost frame `fr` becomes `fr'`, typed if `fr` was, is typed. -/
theorem violation_top {prog : Program} {cells : Array (Option Value)} {m : Machine} {fr : Frame}
    {rest : List Frame} (hviol : Machine.violation prog cells m = none) (hm : m.frames = fr :: rest)
    (fr' : Frame) (hfr : FrameOk prog cells 1023 fr → FrameOk prog cells 1023 fr') :
    Machine.violation prog cells { m with frames := fr' :: rest } = none := by
  rw [violation_eq_none] at hviol ⊢
  rw [hm] at hviol
  intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · exact hfr (hviol _ List.mem_cons_self)
  · exact hviol f (List.mem_cons_of_mem _ hf)

/-- The innermost frame with its work `items` in place of `item :: items`. -/
theorem frameOk_drop_item {prog : Program} {cells : Array (Option Value)} {fuel : Nat} {fr : Frame}
    {item : Item} {items : List Item} (hwork : fr.work = item :: items)
    (h : FrameOk prog cells fuel fr) : FrameOk prog cells fuel { fr with work := items } := by
  refine ⟨h.env, h.roots, fun copy hcopy => h.copies copy ?_, fun i hi => ?_, h.sessions⟩
  · rw [mem_frameLaneCopies] at hcopy ⊢
    rw [hwork, workCopies_cons, Array.mem_append]
    rcases hcopy with hcopy | hcopy
    · exact .inl hcopy
    · exact .inr (.inr hcopy)
  · have := h.work i (by rw [hwork]; exact List.mem_cons_of_mem _ hi)
    exact this

theorem stepWork_finish (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (items : List Item) (st : InterpState) (r : ρ) (s : σ) (m' : Machine)
    (st' : InterpState) (s' : σ) (hviol : Machine.violation prog st.cells m = none)
    (hm : m.frames = fr :: rest)
    (hrun : RunsTo (stepWork prog host m fr rest .finish items) st r s m' st' s') :
    Machine.violation prog st'.cells m' = none := by
  simp only [stepWork] at hrun
  obtain ⟨fr', st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨rfl, rfl, flags, rfl⟩ := next_run _ _ _ _ _ _ _ h₁
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
  exact violation_top hviol hm _ fun h => frameOk_next h _ _

theorem stepWork_define (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (result : ValueId) (v : Value) (items : List Item) (st : InterpState)
    (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (hviol : Machine.violation prog st.cells m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = .define result v :: items)
    (hrun : RunsTo (stepWork prog host m fr rest (.define result v) items) st r s m' st' s') :
    Machine.violation prog st'.cells m' = none := by
  simp only [stepWork] at hrun
  obtain ⟨fr₁, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨rfl, rfl, hv, rfl⟩ := define_run _ _ _ _ _ _ _ _ _ h₁
  obtain ⟨fr₂, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨rfl, rfl, flags, rfl⟩ := next_run _ _ _ _ _ _ _ h₂
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₃
  refine violation_top hviol hm _ fun h => frameOk_next (frameOk_define h _ _ hv ?_) _ _
  intro info hinfo
  have := (h.work _ (by rw [hwork]; exact List.mem_cons_self)).1
  simp only [itemValues, hinfo, List.mem_singleton, forall_eq] at this
  exact this

/-- A step that only drops the innermost frame's next work item keeps the machine typed. -/
theorem violation_drop_item {prog : Program} {cells : Array (Option Value)} {m : Machine}
    {fr : Frame} {rest : List Frame} {item : Item} {items : List Item}
    (hviol : Machine.violation prog cells m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = item :: items) :
    Machine.violation prog cells { m with frames := { fr with work := items } :: rest } = none :=
  violation_top hviol hm _ (frameOk_drop_item hwork)

theorem stepWork_release (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (copy : LaneCopy) (items : List Item) (st : InterpState) (r : ρ) (s : σ)
    (m' : Machine) (st' : InterpState) (s' : σ) (hviol : Machine.violation prog st.cells m = none)
    (hm : m.frames = fr :: rest) (hwork : fr.work = .release copy :: items)
    (hrun : RunsTo (stepWork prog host m fr rest (.release copy) items) st r s m' st' s') :
    Machine.violation prog st'.cells m' = none := by
  simp only [stepWork] at hrun
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hrun
  exact violation_drop_item hviol hm hwork

theorem stepWork_storeBacks_nil (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (items : List Item) (st : InterpState) (r : ρ) (s : σ)
    (m' : Machine) (st' : InterpState) (s' : σ) (hviol : Machine.violation prog st.cells m = none)
    (hm : m.frames = fr :: rest) (hwork : fr.work = .storeBacks [] :: items)
    (hrun : RunsTo (stepWork prog host m fr rest (.storeBacks []) items) st r s m' st' s') :
    Machine.violation prog st'.cells m' = none := by
  simp only [stepWork] at hrun
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hrun
  exact violation_drop_item hviol hm hwork

theorem stepWork_dropParts_nil (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (src : DropSrc) (ty : TypeId) (fieldWise : Bool) (items : List Item)
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (hviol : Machine.violation prog st.cells m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = .dropParts src ty [] fieldWise :: items)
    (hrun : RunsTo (stepWork prog host m fr rest (.dropParts src ty [] fieldWise) items) st r s m'
      st' s') :
    Machine.violation prog st'.cells m' = none := by
  simp only [stepWork] at hrun
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hrun
  exact violation_drop_item hviol hm hwork

end Fe.Sem

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- An item that waits for a call's result (`located`, `got`, `setWord`, `dropped`) is no item
    `stepWork` does: `deliver` takes it, when the call returns. -/
def Item.waits : Item → Prop
  | .located .. | .got .. | .setWord .. | .dropped => True
  | _ => False

theorem stepWork_waits (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (item : Item) (items : List Item) (hwait : item.waits) (st : InterpState)
    (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ) :
    ¬ RunsTo (stepWork prog host m fr rest item items) st r s m' st' s' := by
  cases item <;> simp only [Item.waits] at hwait <;> exact runI_malformed _ _ _ _ _ _ _

end Fe.Sem
