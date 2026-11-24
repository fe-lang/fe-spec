import Fe.Sem.Theory.StmtPreservation.Frame

/-!
# Preservation for the work items that need no cell or host

`stepWork` on `define`, `finish`, `release`, and the ends of `storeBacks` and `dropParts`: the
innermost frame changes, nothing else does.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- A root located, or one a definition locates (`frameShapeViolation`'s roots check). -/
def rootLocated (p : Option Ref × RootInfo) : Bool :=
  p.1.isSome || match p.2.kind with
    | .temporary _ | .capabilityRepresentation _ => true
    | _ => false

def RootsLocated (fr : Frame) : Prop := ∀ p ∈ fr.roots.zip fr.body.roots, rootLocated p = true

/-- A codec result only for a packed element (`frameShapeViolation`'s work check). -/
def gotOk : Item → Bool
  | .got (.entryLane ..) _ => true
  | .got _ _ => false
  | _ => true

def GotOk (work : List Item) : Prop := ∀ item ∈ work, gotOk item = true

/-- `frameShapeViolation`, as a proposition. -/
structure FrameShape (innermost : Bool) (fr : Frame) : Prop where
  env : fr.env.size = fr.body.values.size
  roots : fr.roots.size = fr.body.roots.size
  flags : fr.flags.size = (fr.body.drops.map (·.flags.size)).getD 0
  block : fr.block < fr.body.blocks.size
  located : RootsLocated fr
  got : GotOk fr.work
  head : innermost = true → (fr.work.head?.map Item.waits).getD false = false

theorem frameShape_iff (innermost : Bool) (fr : Frame) :
    frameShapeViolation innermost fr = none ↔ FrameShape innermost fr := by
  unfold frameShapeViolation
  constructor
  · intro h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    rename_i h1 h2 h3 h4 h5 h6 h7
    simp only [bne_iff_ne, ne_eq, Decidable.not_not, Nat.not_le, Bool.not_eq_true',
      Bool.not_eq_false] at h1 h2 h3 h4 h5 h6
    refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩
    · rw [Array.all_eq_true_iff_forall_mem] at h5
      rintro ⟨r, ⟨kind⟩⟩ hp
      have := h5 _ hp
      cases kind <;> simp_all [rootLocated]
    · rw [List.all_eq_true] at h6
      intro item hi
      have := h6 _ hi
      cases item <;> try (simp [gotOk]; done)
      rename_i r _
      cases r <;> simp_all [gotOk]
    · intro hi
      simp only [hi, Bool.not_eq_true] at h7
      simpa using h7
  · intro h
    split; · rename_i hc; simp [h.env] at hc
    split; · rename_i hc; simp [h.roots] at hc
    split; · rename_i hc; simp [h.flags] at hc
    split; · rename_i hc; exact absurd hc (Nat.not_le.mpr h.block)
    split
    · rename_i hc
      rw [Bool.not_eq_true', ← Bool.not_eq_true, Array.all_eq_true_iff_forall_mem] at hc
      refine absurd ?_ hc
      rintro ⟨r, ⟨kind⟩⟩ hp
      have := h.located _ hp
      cases kind <;> simp_all [rootLocated]
    split
    · rename_i hc
      rw [Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true] at hc
      refine absurd ?_ hc
      intro item hi
      have := h.got _ hi
      cases item <;> try (simp; done)
      rename_i r _
      cases r <;> simp_all [gotOk]
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp [h.head hc.1] at hc
    · rfl

/-- A frame's shape survives the end of its statement. -/
theorem frameShape_next {inn : Bool} {fr : Frame} (h : FrameShape inn fr) (stmt : Nat)
    (flags : Array Bool) (hflags : flags.size = fr.flags.size) :
    FrameShape inn { fr with stmt, work := [], flags } :=
  ⟨h.env, h.roots, hflags.trans h.flags, h.block, h.located, by simp [GotOk], fun _ => rfl⟩

/-- A frame's shape survives new work whose codec results are for packed elements and whose
    head waits for no call. -/
theorem frameShape_work {inn : Bool} {fr : Frame} (h : FrameShape inn fr) (work : List Item)
    (hgot : GotOk work) (hhead : (work.head?.map Item.waits).getD false = false) :
    FrameShape inn { fr with work } :=
  ⟨h.env, h.roots, h.flags, h.block, h.located, hgot, fun _ => hhead⟩

/-- A frame's shape survives putting non-empty work whose head waits for no call and that holds
    no stray codec result in place of its next item. -/
theorem frameShape_prepend {inn : Bool} {fr : Frame} {item : Item} {items : List Item}
    (h : FrameShape inn fr) (hwork : fr.work = item :: items) (x : Item) (new : List Item)
    (hgot : ∀ i ∈ x :: new, gotOk i = true) (hx : x.waits = false) :
    FrameShape inn { fr with work := x :: new ++ items } := by
  refine frameShape_work h _ (fun i hi => ?_) (by simp [hx])
  rcases List.mem_append.1 hi with hi | hi
  · exact hgot i hi
  · have := h.got
    rw [hwork] at this
    exact this i (List.mem_cons_of_mem _ hi)

theorem definedRoots_size (fr : Frame) (v : ValueId) (h : fr.roots.size = fr.body.roots.size) :
    (definedRoots fr v).size = fr.roots.size := by
  simp [definedRoots, h]

/-- A frame's shape survives a definition. -/
theorem frameShape_define {inn : Bool} {fr : Frame} (h : FrameShape inn fr) (v : ValueId)
    (x : Value) (hv : v < fr.env.size) :
    FrameShape inn { fr with env := fr.env.set v (some x) hv, roots := definedRoots fr v } := by
  refine ⟨by simp [h.env], by simp [definedRoots_size fr v h.roots, h.roots], h.flags, h.block,
    ?_, h.got, h.head⟩
  rintro ⟨r, info⟩ hp
  rw [Array.mem_iff_getElem?] at hp
  obtain ⟨i, hi⟩ := hp
  rw [Array.getElem?_zip_eq_some] at hi
  obtain ⟨hr, hinfo⟩ := hi
  have hz : (fr.roots.zip fr.body.roots)[i]? = some (fr.roots[i]?.getD none, info) := by
    have hlt : i < fr.body.roots.size := (Array.getElem?_eq_some_iff.mp hinfo).1
    rw [Array.getElem?_zip_eq_some]
    refine ⟨?_, hinfo⟩
    have := h.roots
    rw [Array.getElem?_eq_getElem (by omega : i < fr.roots.size)]
    simp
  have hloc := h.located _ (Array.mem_of_getElem? hz)
  unfold definedRoots at hr
  rw [Array.getElem?_map, hz, Option.map_some, Option.some.injEq] at hr
  subst hr
  unfold rootLocated at hloc ⊢
  dsimp only at hloc ⊢
  split <;> (try split) <;> simp_all

/-- Where waiting items are: each comes right after a call (whose callee frame, once pushed,
    makes the frame no longer innermost). An invariant `Machine.violation` does not state, which
    the shape check of the innermost frame needs to survive a step that drops a work item. -/
def WorkShape (work : List Item) : Prop :=
  ∀ (i : Nat) (item : Item), work[i + 1]? = some item → item.waits = true →
    ∃ f args, work[i]? = some (.call f args)

theorem WorkShape.tail {item : Item} {items : List Item} (h : WorkShape (item :: items)) :
    WorkShape items :=
  fun i it hi hw => by simpa using h (i + 1) it (by simpa using hi) hw

theorem WorkShape.head {item : Item} {items : List Item} (h : WorkShape (item :: items))
    (hcall : ∀ f args, item ≠ .call f args) : (items.head?.map Item.waits).getD false = false := by
  cases items with
  | nil => rfl
  | cons it items =>
    cases hw : it.waits
    · simp [hw]
    · obtain ⟨f, args, hf⟩ := h 0 it rfl hw
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
      exact absurd hf (hcall f args)

theorem GotOk.tail {item : Item} {items : List Item} (h : GotOk (item :: items)) : GotOk items :=
  fun i hi => h i (List.mem_cons_of_mem _ hi)

/-- The result check between the innermost frame and its caller reads only the innermost
    frame's function. -/
theorem results_top {prog : Program} {fr fr' : Frame} {rest : List Frame}
    (h : ∀ p ∈ (fr :: rest).zip rest, ResultOk prog p.1 p.2) (hfunc : fr'.func = fr.func) :
    ∀ p ∈ (fr' :: rest).zip rest, ResultOk prog p.1 p.2 := by
  cases rest with
  | nil => simp
  | cons c cs =>
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp h
    rcases hp with rfl | hp
    · have := h (fr, c) (.inl rfl)
      unfold ResultOk at this ⊢
      rw [hfunc]
      exact this
    · exact h p (.inr hp)

/-- A machine whose innermost frame `fr` becomes `fr'`, typed and shaped if `fr` was, is typed. -/
theorem violation_top {prog : Program} {st : InterpState} {m : Machine} {fr : Frame}
    {rest : List Frame} (hviol : Machine.violation prog st m = none) (hm : m.frames = fr :: rest)
    (fr' : Frame) (hfr : FrameOk prog st fr → FrameOk prog st fr')
    (hshape : FrameShape true fr → FrameShape true fr') (hfunc : fr'.func = fr.func := by rfl) :
    Machine.violation prog st { m with frames := fr' :: rest } = none := by
  obtain ⟨⟨hres, hca, ht, hsh⟩, hc, hf, hr⟩ := (violation_cons _ _ _ _ _ hm).1 hviol
  refine (violation_cons _ _ _ _ _ rfl).2 ⟨⟨results_top hres hfunc, hca, ?_, hsh⟩, hc, hfr hf, hr⟩
  exact (frameShape_iff _ _).2 (hshape ((frameShape_iff _ _).1 ht))

/-- The innermost frame with its work `items` in place of `item :: items`. -/
theorem frameOk_drop_item {prog : Program} {st : InterpState} {fr : Frame}
    {item : Item} {items : List Item} (hwork : fr.work = item :: items)
    (h : FrameOk prog st fr) : FrameOk prog st { fr with work := items } := by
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
    (st' : InterpState) (s' : σ) (hviol : Machine.violation prog st m = none)
    (hm : m.frames = fr :: rest)
    (hrun : RunsTo (stepWork prog host m fr rest .finish items) st r s m' st' s') :
    Machine.violation prog st' m' = none := by
  simp only [stepWork] at hrun
  obtain ⟨fr', st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨rfl, rfl, flags, hflags, rfl⟩ := next_run _ _ _ _ _ _ _ h₁
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
  exact violation_top hviol hm _ (fun h => frameOk_next h _ _) fun h => frameShape_next h _ _ hflags

theorem stepWork_define (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (result : ValueId) (v : Value) (items : List Item) (st : InterpState)
    (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (hviol : Machine.violation prog st m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = .define result v :: items)
    (hrun : RunsTo (stepWork prog host m fr rest (.define result v) items) st r s m' st' s') :
    Machine.violation prog st' m' = none := by
  simp only [stepWork] at hrun
  obtain ⟨fr₁, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨rfl, rfl, hv, rfl⟩ := define_run _ _ _ _ _ _ _ _ _ h₁
  obtain ⟨fr₂, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨rfl, rfl, flags, hflags, rfl⟩ := next_run _ _ _ _ _ _ _ h₂
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₃
  refine violation_top hviol hm _ (fun h => frameOk_next (frameOk_define h _ _ hv ?_) _ _)
    fun h => frameShape_next (frameShape_define h _ _ hv) _ _ hflags
  intro info hinfo
  have := (h.work _ (by rw [hwork]; exact List.mem_cons_self)).1
  simp only [itemValues, hinfo, List.mem_singleton, forall_eq] at this
  exact this

/-- A step that only drops the innermost frame's next work item, no call, keeps the machine
    typed, given where its waiting items are. -/
theorem violation_drop_item {prog : Program} {st : InterpState} {m : Machine}
    {fr : Frame} {rest : List Frame} {item : Item} {items : List Item}
    (hviol : Machine.violation prog st m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = item :: items) (hws : WorkShape fr.work)
    (hcall : ∀ f args, item ≠ .call f args) :
    Machine.violation prog st { m with frames := { fr with work := items } :: rest } = none := by
  rw [hwork] at hws
  refine violation_top hviol hm _ (frameOk_drop_item hwork) fun h => frameShape_work h _ ?_ ?_
  · have := h.got
    rw [hwork] at this
    exact this.tail
  · exact hws.head hcall

theorem stepWork_release (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (copy : LaneCopy) (items : List Item) (st : InterpState) (r : ρ) (s : σ)
    (m' : Machine) (st' : InterpState) (s' : σ) (hviol : Machine.violation prog st m = none)
    (hm : m.frames = fr :: rest) (hwork : fr.work = .release copy :: items) (hws : WorkShape fr.work)
    (hrun : RunsTo (stepWork prog host m fr rest (.release copy) items) st r s m' st' s') :
    Machine.violation prog st' m' = none := by
  simp only [stepWork] at hrun
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hrun
  exact violation_drop_item hviol hm hwork hws (by simp)

theorem stepWork_storeBacks_nil (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (items : List Item) (st : InterpState) (r : ρ) (s : σ)
    (m' : Machine) (st' : InterpState) (s' : σ) (hviol : Machine.violation prog st m = none)
    (hm : m.frames = fr :: rest) (hwork : fr.work = .storeBacks [] :: items) (hws : WorkShape fr.work)
    (hrun : RunsTo (stepWork prog host m fr rest (.storeBacks []) items) st r s m' st' s') :
    Machine.violation prog st' m' = none := by
  simp only [stepWork] at hrun
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hrun
  exact violation_drop_item hviol hm hwork hws (by simp)

theorem stepWork_dropParts_nil (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (src : DropSrc) (ty : TypeId) (fieldWise : Bool) (items : List Item)
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (hviol : Machine.violation prog st m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = .dropParts src ty [] fieldWise :: items) (hws : WorkShape fr.work)
    (hrun : RunsTo (stepWork prog host m fr rest (.dropParts src ty [] fieldWise) items) st r s m'
      st' s') :
    Machine.violation prog st' m' = none := by
  simp only [stepWork] at hrun
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hrun
  exact violation_drop_item hviol hm hwork hws (by simp)

end Fe.Sem

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

theorem stepWork_waits (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (item : Item) (items : List Item) (hwait : item.waits = true) (st : InterpState)
    (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ) :
    ¬ RunsTo (stepWork prog host m fr rest item items) st r s m' st' s' := by
  cases item <;> simp [Item.waits] at hwait <;> exact runsTo_malformed _ _ _ _ _ _ _

end Fe.Sem

namespace Fe.Sem

open Fe.IR

/-- A frame with the same function, body and sessions runs a body of the program if the frame did:
    the `Frame.ofProgram` half of `Machine.Invariant` survives every step that changes only the
    innermost frame's other fields. -/
theorem ofProgram_with {prog : Program} {fr fr' : Frame} (hf : fr'.func = fr.func)
    (hb : fr'.body = fr.body) (hs : fr'.sessions = fr.sessions) (h : Frame.ofProgram prog fr) :
    Frame.ofProgram prog fr' := by
  obtain ⟨func, body, block, stmt, env, roots, borrows, pending, ⟨ss⟩, work, flags⟩ := fr
  obtain ⟨func', body', block', stmt', env', roots', borrows', pending', ⟨ss'⟩, work', flags'⟩ := fr'
  simp only [Array.mk.injEq] at hf hb hs
  subst hf hb hs
  simpa only [Frame.ofProgram] using h

/-- `Machine.Invariant` after a step that changes only the innermost frame, keeping its function,
    body and sessions. -/
theorem invariant_top {prog : Program} {st st' : InterpState} {m : Machine} {fr fr' : Frame}
    {rest : List Frame} (hinv : Machine.Invariant prog st m) (hm : m.frames = fr :: rest)
    (hviol : Machine.violation prog st' { m with frames := fr' :: rest } = none)
    (hf : fr'.func = fr.func) (hb : fr'.body = fr.body) (hs : fr'.sessions = fr.sessions) :
    Machine.Invariant prog st' { m with frames := fr' :: rest } := by
  refine ⟨hviol, fun f hfm => ?_⟩
  rcases List.mem_cons.1 hfm with rfl | hfm
  · exact ofProgram_with hf hb hs (hinv.2 fr (by rw [hm]; exact List.mem_cons_self))
  · exact hinv.2 f (by rw [hm]; exact List.mem_cons_of_mem _ hfm)

end Fe.Sem
