import Fe.Sem.Theory.Progress.Work

/-!
# The shape of machines, and its preservation

`Machine.Shaped prog m`: the structural facts `Machine.violation` does not check and the
no-`malformed` lemmas need (the class (s) obligations of the inventory): the machine has a frame,
every frame (and every frame suspended in a session) runs a body of the program at one of its
blocks with arrays of the body's sizes and only temporaries unset among its roots, and every
frame but the innermost waits on a call.

Preservation: the frame operations `step` is built from keep a frame shaped (`Frame.define`,
`setRoot`, `applyFlags`, `next`, `jump`, and the record updates of work, pending call, borrows
and sessions), and the three ways `step` changes the frame list (replace the innermost frame,
push a callee, pop the innermost frame) keep the machine shaped.

Not in the predicate yet (the inventory's other structural items): definedness of SSA values
(waits for the bounded `checkDefinedBeforeUse`, C1) and the work-item shape.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- A frame is shaped: `FrameWf`, and so is every frame suspended in its sessions. -/
inductive FrameShaped (prog : Program) : Frame → Prop
  | mk (fr : Frame) (wf : FrameWf prog fr)
      (sessions : ∀ x ∈ fr.sessions.toList, FrameShaped prog x.2.1) : FrameShaped prog fr

structure Machine.Shaped (prog : Program) (m : Machine) : Prop where
  nonempty : m.frames ≠ []
  frames : ∀ fr ∈ m.frames, FrameShaped prog fr
  callers : ∀ fr ∈ m.frames.tail, fr.pending.isSome

theorem FrameShaped.wf {prog : Program} {fr : Frame} (h : FrameShaped prog fr) : FrameWf prog fr := by
  cases h; assumption

theorem FrameShaped.sessions {prog : Program} {fr : Frame} (h : FrameShaped prog fr) :
    ∀ x ∈ fr.sessions.toList, FrameShaped prog x.2.1 := by
  cases h; assumption

theorem Machine.Shaped.wf {prog : Program} {m : Machine} (h : m.Shaped prog) : MachineWf prog m :=
  ⟨h.nonempty, fun fr hfr => (h.frames fr hfr).wf, h.callers⟩

/-! ## Frame operations -/

section
variable {prog : Program}

/-- A frame that differs from a shaped one only in fields the shape does not look at (its
    statement, work, pending call, borrows), with the same sessions, is shaped. -/
theorem FrameShaped.of_same {fr fr' : Frame} (h : FrameShaped prog fr) (hfunc : fr'.func = fr.func)
    (hbody : fr'.body = fr.body) (hblock : fr'.block = fr.block) (henv : fr'.env.size = fr.env.size)
    (hroots : fr'.roots = fr.roots) (hflags : fr'.flags.size = fr.flags.size)
    (hsessions : ∀ x ∈ fr'.sessions.toList, FrameShaped prog x.2.1) : FrameShaped prog fr' := by
  have wf := h.wf
  refine .mk fr' ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ hsessions
  · rw [hfunc, hbody]; exact wf.body
  · rw [hbody, hblock]; exact wf.block
  · rw [henv, hbody]; exact wf.envSize
  · rw [hroots, hbody]; exact wf.rootsSize
  · intro drops hd; rw [hflags]; exact wf.flagsSize drops (hbody ▸ hd)
  · intro i info hi hr; rw [hbody] at hi; rw [hroots] at hr; exact wf.rootsSome i info hi hr

theorem FrameShaped.with_work {fr : Frame} (h : FrameShaped prog fr) (work : List Item) :
    FrameShaped prog { fr with work } :=
  h.of_same rfl rfl rfl rfl rfl rfl h.sessions

theorem FrameShaped.with_pending {fr : Frame} (h : FrameShaped prog fr) (pending : Option Pending) :
    FrameShaped prog { fr with pending } :=
  h.of_same rfl rfl rfl rfl rfl rfl h.sessions

theorem FrameShaped.with_borrows {fr : Frame} (h : FrameShaped prog fr)
    (borrows : Array (ValueId × LaneCopy)) : FrameShaped prog { fr with borrows } :=
  h.of_same rfl rfl rfl rfl rfl rfl h.sessions

/-- Dropping a session keeps the frame shaped; adding one needs the suspended frame shaped. -/
theorem FrameShaped.with_sessions {fr : Frame} (h : FrameShaped prog fr)
    (sessions : Array (ValueId × Frame × Array LaneCopy))
    (hs : ∀ x ∈ sessions.toList, FrameShaped prog x.2.1) : FrameShaped prog { fr with sessions } :=
  h.of_same rfl rfl rfl rfl rfl rfl hs

theorem FrameShaped.filter_sessions {fr : Frame} (h : FrameShaped prog fr)
    (p : ValueId × Frame × Array LaneCopy → Bool) :
    FrameShaped prog { fr with sessions := fr.sessions.filter p } :=
  h.with_sessions _ fun x hx => h.sessions x (by
    rw [Array.toList_filter] at hx; exact (List.mem_filter.mp hx).1)

theorem FrameShaped.push_session {fr : Frame} (h : FrameShaped prog fr) (x : ValueId × Frame × Array LaneCopy)
    (hx : FrameShaped prog x.2.1) : FrameShaped prog { fr with sessions := fr.sessions.push x } :=
  h.with_sessions _ fun y hy => by
    rw [Array.toList_push, List.mem_append] at hy
    rcases hy with hy | hy
    · exact h.sessions y hy
    · simp at hy; subst hy; exact hx

/-- `Frame.define` keeps the frame shaped: it sets one value and unsets only temporaries and
    capability representations. -/
theorem FrameShaped.define {fr fr' : Frame} {v : ValueId} {x : Value} (h : FrameShaped prog fr)
    {st : InterpState} {r : ρ} {s : σ} {st' : InterpState} {s' : σ}
    (hret : Returns (fr.define v x : InterpM ρ σ Frame) st r s fr' st' s') : FrameShaped prog fr' := by
  have wf := h.wf
  unfold Frame.define at hret
  split at hret
  · rename_i hv
    obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
    subst heq
    refine .mk _ ⟨wf.body, wf.block, by simp [wf.envSize], ?_, wf.flagsSize, ?_⟩ h.sessions
    · simp [Array.size_zip, wf.rootsSize]
    · intro i info hi hr
      simp only at hi hr
      have hib : i < fr.body.roots.size := (Array.getElem?_eq_some_iff.mp hi).1
      have hinfo : fr.body.roots[i] = info := (Array.getElem?_eq_some_iff.mp hi).2
      have hir : i < fr.roots.size := wf.rootsSize ▸ hib
      have hz : i < (fr.roots.zip fr.body.roots).size := by rw [Array.size_zip]; omega
      rw [Array.getElem?_map, Array.getElem?_eq_getElem hz, Array.getElem_zip] at hr
      simp only [Option.map_some, Option.some.injEq, hinfo] at hr
      split at hr
      · rename_i source hk; exact .inl ⟨source, hk⟩
      · rename_i source hk; exact .inr ⟨source, hk⟩
      · exact wf.rootsSome i info hi (by rw [Array.getElem?_eq_getElem hir, hr])
  · exact absurd hret (fun h' => by rw [Returns, runI_malformed] at h'; cases h')

theorem FrameShaped.setRoot {fr fr' : Frame} {root : RootId} {ref : Ref} (h : FrameShaped prog fr)
    {st : InterpState} {r : ρ} {s : σ} {st' : InterpState} {s' : σ}
    (hret : Returns (fr.setRoot root ref : InterpM ρ σ Frame) st r s fr' st' s') : FrameShaped prog fr' := by
  have wf := h.wf
  unfold Frame.setRoot at hret
  split at hret
  · rename_i hlt
    obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
    subst heq
    refine .mk _ ⟨wf.body, wf.block, wf.envSize, by simp [wf.rootsSize], wf.flagsSize, ?_⟩ h.sessions
    intro i info hi hr
    by_cases hir : i = root
    · subst hir; simp at hr
    · rw [Array.getElem?_set_ne hlt (Ne.symm hir)] at hr
      exact wf.rootsSome i info hi hr
  · exact absurd hret (fun h' => by rw [Returns, runI_malformed] at h'; cases h')

theorem Returns.unique {α : Type} {x : InterpM ρ σ α} {st : InterpState} {r : ρ} {s : σ} {a b : α}
    {st₁ st₂ : InterpState} {s₁ s₂ : σ} (ha : Returns x st r s a st₁ s₁) (hb : Returns x st r s b st₂ s₂) :
    a = b := by
  rw [Returns] at ha hb
  rw [ha] at hb
  cases hb
  rfl

/-- The flag updates keep a frame shaped (`checkDrops`: each update's flag is in range). -/
theorem FrameShaped.applyFlags {fr fr' : Frame} {point : DropPoint} (h : FrameShaped prog fr)
    (hflags : ∀ drops, fr.body.drops = some drops → ∀ u ∈ drops.updates.toList, u.flag < fr.flags.size)
    {st : InterpState} {r : ρ} {s : σ} {st' : InterpState} {s' : σ}
    (hret : Returns (fr.applyFlags point : InterpM ρ σ Frame) st r s fr' st' s') : FrameShaped prog fr' := by
  obtain ⟨fr'', h'', henv, hbody, hblock, hfl⟩ := fr.applyFlags_returns point hflags st r s
  have := Returns.unique hret h''
  subst this
  -- `applyFlags` changes only the flags.
  unfold Frame.applyFlags at h''
  cases hd : fr.body.drops with
  | none =>
    simp only [hd] at h''
    obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ h''
    subst heq; exact h
  | some drops =>
    simp only [hd] at h''
    obtain ⟨flags, _, _, -, hp⟩ := runI_bind _ _ _ _ _ _ _ _ h''
    obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hp
    subst heq
    exact h.of_same rfl rfl rfl rfl rfl hfl h.sessions

/-- `Frame.next` keeps a frame shaped. -/
theorem FrameShaped.next {fr fr' : Frame} (h : FrameShaped prog fr)
    (hflags : ∀ drops, fr.body.drops = some drops → ∀ u ∈ drops.updates.toList, u.flag < fr.flags.size)
    {st : InterpState} {r : ρ} {s : σ} {st' : InterpState} {s' : σ}
    (hret : Returns (fr.next : InterpM ρ σ Frame) st r s fr' st' s') : FrameShaped prog fr' := by
  unfold Frame.next at hret
  obtain ⟨statement, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  obtain ⟨fr₁, _, _, h₁, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hp
  subst heq
  have hs := h.applyFlags hflags h₁
  exact hs.of_same rfl rfl rfl rfl rfl rfl hs.sessions

/-- Defining block parameters keeps a frame shaped. -/
theorem FrameShaped.define_params {st : InterpState} {r : ρ} {s : σ} :
    ∀ (pairs : List (ValueId × Value)) (fr fr' : Frame) (st' : InterpState) (s' : σ), FrameShaped prog fr →
      Returns (pairs.foldlM (init := fr) fun fr (param, arg) => fr.define param arg : InterpM ρ σ Frame)
        st r s fr' st' s' → FrameShaped prog fr' ∧ fr'.flags = fr.flags ∧ fr'.body = fr.body
  | [], fr, fr', _, _, h, hret => by
    obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
    subst heq; exact ⟨h, rfl, rfl⟩
  | (param, arg) :: pairs, fr, fr', st', s', h, hret => by
    simp only [List.foldlM_cons] at hret
    obtain ⟨fr₁, st₁, s₁, h₁, hrest⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    have hs₁ := h.define h₁
    -- A run from `st₁` of the rest: `define` changes no state.
    have hst : st₁ = st ∧ s₁ = s := by
      unfold Frame.define at h₁
      split at h₁
      · obtain ⟨-, h2, h3⟩ := runI_pure _ _ _ _ _ _ _ h₁; exact ⟨h2, h3⟩
      · exact absurd h₁ (fun h' => by rw [runI_malformed] at h'; cases h')
    obtain ⟨rfl, rfl⟩ := hst
    have hfl : fr₁.flags = fr.flags ∧ fr₁.body = fr.body := by
      unfold Frame.define at h₁
      split at h₁
      · obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ h₁; subst heq; exact ⟨rfl, rfl⟩
      · exact absurd h₁ (fun h' => by rw [runI_malformed] at h'; cases h')
    obtain ⟨hs, hf, hb⟩ := FrameShaped.define_params pairs fr₁ fr' st' s' hs₁ hrest
    exact ⟨hs, hf.trans hfl.1, hb.trans hfl.2⟩

/-- `jump` keeps a frame shaped, given the target block is the body's (`checkBody`:
    `successor`) and the flag updates are in range (`checkDrops`). -/
theorem FrameShaped.jump {fr fr' : Frame} {target : Successor} (h : FrameShaped prog fr)
    (htarget : target.block < fr.body.blocks.size)
    (hflags : ∀ drops, fr.body.drops = some drops → ∀ u ∈ drops.updates.toList, u.flag < fr.flags.size)
    {st : InterpState} {r : ρ} {s : σ} {st' : InterpState} {s' : σ}
    (hret : Returns (Fe.Sem.jump fr target : InterpM ρ σ Frame) st r s fr' st' s') : FrameShaped prog fr' := by
  unfold Fe.Sem.jump at hret
  obtain ⟨block, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  simp only at hret
  split at hret
  · obtain ⟨_, _, _, hm, -⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    rw [runI_malformed] at hm; cases hm
  obtain ⟨args, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  obtain ⟨fr₁, _, _, h₁, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  rw [← Array.foldlM_toList] at h₁
  obtain ⟨hs₁, hf₁, hb₁⟩ := FrameShaped.define_params _ fr fr₁ _ _ h h₁
  have hs₂ : FrameShaped prog { fr₁ with block := target.block, stmt := 0, work := [] } := by
    have wf := hs₁.wf
    refine .mk _ ⟨wf.body, by simp only; rw [hb₁]; exact htarget, wf.envSize, wf.rootsSize,
      wf.flagsSize, wf.rootsSome⟩ hs₁.sessions
  exact hs₂.applyFlags (fun drops hd u hu => by
    simp only at hd ⊢; rw [hf₁]; exact hflags drops (hb₁ ▸ hd) u hu) hret

/-! ## The frame list -/

/-- Replacing the innermost frame by a shaped one. -/
theorem Machine.Shaped.replace {m : Machine} {fr : Frame} {rest : List Frame} (h : m.Shaped prog)
    (hframes : m.frames = fr :: rest) (fr' : Frame) (hfr' : FrameShaped prog fr') :
    Machine.Shaped prog { m with frames := fr' :: rest } := by
  refine ⟨by simp, ?_, ?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hfr'
    · exact h.frames f (hframes ▸ List.mem_cons_of_mem _ hf)
  · intro f hf
    exact h.callers f (by rw [hframes]; exact hf)

/-- Pushing a shaped callee onto a caller that now waits on it. -/
theorem Machine.Shaped.push {m : Machine} {fr : Frame} {rest : List Frame} (h : m.Shaped prog)
    (hframes : m.frames = fr :: rest) (callee fr' : Frame) (hcallee : FrameShaped prog callee)
    (hfr' : FrameShaped prog fr') (hpending : fr'.pending.isSome) :
    Machine.Shaped prog { m with frames := callee :: fr' :: rest } := by
  refine ⟨by simp, ?_, ?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hcallee
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hfr'
    · exact h.frames f (hframes ▸ List.mem_cons_of_mem _ hf)
  · intro f hf
    simp only [List.tail_cons] at hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hpending
    · exact h.callers f (by rw [hframes]; exact hf)

/-- Popping the innermost frame, its caller replaced by a shaped one. -/
theorem Machine.Shaped.pop {m : Machine} {fr caller : Frame} {rest : List Frame} (h : m.Shaped prog)
    (hframes : m.frames = fr :: caller :: rest) (caller' : Frame) (hcaller : FrameShaped prog caller') :
    Machine.Shaped prog { m with frames := caller' :: rest } := by
  refine ⟨by simp, ?_, ?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hcaller
    · exact h.frames f (hframes ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))
  · intro f hf
    simp only [List.tail_cons] at hf
    exact h.callers f (by rw [hframes]; exact List.mem_cons_of_mem _ hf)

end

end Fe.Sem

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-! ## Steps that keep the shape -/

section
variable {prog : Program} {host : Host ρ σ} {m : Machine} {fr₀ fr : Frame} {rest : List Frame}
  {st : InterpState} {r : ρ} {s : σ} {m' : Machine} {st' : InterpState} {s' : σ}

/-- The flag updates in range for a frame (`checkDrops` with `FrameWf.flagsSize`). -/
abbrev FlagsFit (fr : Frame) : Prop :=
  ∀ drops, fr.body.drops = some drops → ∀ u ∈ drops.updates.toList, u.flag < fr.flags.size

theorem execTerminator_goto_shaped (h : m.Shaped prog) (hframes : m.frames = fr₀ :: rest)
    (hfr : FrameShaped prog fr) (target : Successor) (htarget : target.block < fr.body.blocks.size)
    (hflags : FlagsFit fr)
    (hret : Returns (execTerminator prog host m fr rest (.goto target)) st r s (.inl m') st' s') :
    m'.Shaped prog := by
  simp only [execTerminator] at hret
  obtain ⟨fr', _, _, hj, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hp
  cases heq
  exact h.replace hframes fr' (hfr.jump htarget hflags hj)

theorem execTerminator_branch_shaped (h : m.Shaped prog) (hframes : m.frames = fr₀ :: rest)
    (hfr : FrameShaped prog fr) (cond : Operand) (t e : Successor)
    (ht : t.block < fr.body.blocks.size) (he : e.block < fr.body.blocks.size) (hflags : FlagsFit fr)
    (hret : Returns (execTerminator prog host m fr rest (.branch cond t e)) st r s (.inl m') st' s') :
    m'.Shaped prog := by
  simp only [execTerminator] at hret
  obtain ⟨v, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  split at hret
  · obtain ⟨fr', _, _, hj, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hp
    cases heq
    exact h.replace hframes fr' (hfr.jump (by split <;> assumption) hflags hj)
  · rw [runI_malformed] at hret; cases hret

theorem execTerminator_matchEnum_shaped (h : m.Shaped prog) (hframes : m.frames = fr₀ :: rest)
    (hfr : FrameShaped prog fr) (value : Operand) (enumTy : TypeId) (cases : Array MatchCase)
    (default : Option Successor)
    (htargets : ∀ t, ((∃ c ∈ cases.toList, c.target = t) ∨ default = some t) → t.block < fr.body.blocks.size)
    (hflags : FlagsFit fr)
    (hret : Returns (execTerminator prog host m fr rest (.matchEnum value enumTy cases default)) st r s
      (.inl m') st' s') :
    m'.Shaped prog := by
  simp only [execTerminator] at hret
  obtain ⟨tag, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  obtain ⟨target, _, _, ht, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  obtain ⟨fr', _, _, hj, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hp
  cases heq
  have hmem : (∃ c ∈ cases.toList, c.target = target) ∨ default = some target := by
    unfold expectSome at ht
    split at ht
    · rename_i t' hsome
      obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ ht
      subst heq
      cases hf : cases.find? (·.variant == tag) with
      | some c =>
        rw [hf] at hsome
        exact .inl ⟨c, Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hf),
          Option.some.inj (hsome : some c.target = some target)⟩
      | none =>
        rw [hf] at hsome
        exact .inr hsome
    · rw [runI_malformed] at ht; cases ht
  exact h.replace hframes fr' (hfr.jump (htargets target hmem) hflags hj)

/-- A `define` of an expression `evalExpr` evaluates keeps the shape (it defines one value, then
    `next`). -/
theorem statementWork_define_shaped (h : m.Shaped prog) (hframes : m.frames = fr :: rest)
    (statement : Statement) (result : ValueId) (expr : Expr)
    (hkind : statement.kind = .define result expr)
    (hexpr : (∀ a b c d, expr ≠ .call a b c d) ∧ (∀ p md, expr ≠ .load p md) ∧
      (∀ p k pr, expr ≠ .borrow p k pr) ∧ (∀ p a, expr ≠ .makeView p a))
    (hflags : FlagsFit fr)
    (hret : Returns (statementWork prog host m fr rest statement) st r s m' st' s') :
    m'.Shaped prog := by
  have hfr := h.frames fr (by rw [hframes]; exact List.mem_cons_self ..)
  obtain ⟨hcall, hload, hborrow, hview⟩ := hexpr
  have key : ∀ (x : InterpM ρ σ Machine), x = (do
      let (v, fr) ← evalExpr prog host fr expr
      pure (α := Machine) { m with frames := (← (← fr.define result v).next) :: rest }) →
      Returns x st r s m' st' s' → m'.Shaped prog := by
    intro x hx hrun
    subst hx
    obtain ⟨⟨v, fr₁⟩, _, _, he, h₁⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
    have := evalExpr_frame prog host fr expr _ _ _ v fr₁ _ _ he
    simp only at h₁
    rw [this] at h₁
    obtain ⟨fr₂, _, _, hd, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h₁
    obtain ⟨fr₃, _, _, hn, hp⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
    obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hp
    subst heq
    have hs₂ := hfr.define hd
    have hf₂ : fr₂.flags = fr.flags ∧ fr₂.body = fr.body := by
      unfold Frame.define at hd
      split at hd
      · obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hd; subst heq; exact ⟨rfl, rfl⟩
      · rw [runI_malformed] at hd; cases hd
    exact h.replace hframes fr₃ (hs₂.next (fun drops hd u hu => by
      rw [hf₂.1]; exact hflags drops (hf₂.2 ▸ hd) u hu) hn)
  unfold statementWork at hret
  rw [hkind] at hret
  cases expr <;> first
    | exact absurd rfl (hcall _ _ _ _)
    | exact absurd rfl (hload _ _)
    | exact absurd rfl (hborrow _ _ _)
    | exact absurd rfl (hview _ _)
    | exact key _ rfl hret

end

end Fe.Sem

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

section
variable {prog : Program} {host : Host ρ σ} {m : Machine} {fr : Frame} {rest : List Frame}
  {st : InterpState} {r : ρ} {s : σ} {m' : Machine} {st' : InterpState} {s' : σ}

/-- `End` keeps the shape: of a session, the suspended frame (shaped as a frame of the caller's
    sessions) runs on top of the caller, which waits for its slide; of a lane borrow, the
    store-back is queued; otherwise the statement finishes. -/
theorem statementWork_end_shaped (h : m.Shaped prog) (hframes : m.frames = fr :: rest)
    (statement : Statement) (access : ValueId) (hkind : statement.kind = .end access)
    (hflags : FlagsFit fr)
    (hret : Returns (statementWork prog host m fr rest statement) st r s m' st' s') :
    m'.Shaped prog := by
  have hfr := h.frames fr (by rw [hframes]; simp)
  unfold statementWork at hret
  rw [hkind] at hret
  simp only at hret
  split at hret
  · obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
    subst heq
    have hsus := hfr.sessions _ (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some ‹_›))
    exact h.push hframes _ _ hsus ((hfr.filter_sessions _).with_pending _) rfl
  · obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
    subst heq
    exact h.replace hframes _ (hfr.with_borrows _ |>.with_work _)
  · obtain ⟨fr', _, _, hn, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hp
    subst heq
    exact h.replace hframes fr' (hfr.next hflags hn)

theorem stepWork_finish_shaped (h : m.Shaped prog) (hframes : m.frames = fr :: rest)
    (items : List Item) (hflags : FlagsFit fr)
    (hret : Returns (stepWork prog host m fr rest .finish items) st r s m' st' s') : m'.Shaped prog := by
  have hfr := h.frames fr (by rw [hframes]; simp)
  simp only [stepWork] at hret
  obtain ⟨fr', _, _, hn, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hp
  subst heq
  exact h.replace hframes fr' (hfr.next hflags hn)

theorem stepWork_define_shaped (h : m.Shaped prog) (hframes : m.frames = fr :: rest)
    (items : List Item) (result : ValueId) (v : Value) (hflags : FlagsFit fr)
    (hret : Returns (stepWork prog host m fr rest (.define result v) items) st r s m' st' s') :
    m'.Shaped prog := by
  have hfr := h.frames fr (by rw [hframes]; simp)
  simp only [stepWork] at hret
  obtain ⟨fr₁, _, _, hd, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  obtain ⟨fr₂, _, _, hn, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hp
  subst heq
  have hf₁ : fr₁.flags = fr.flags ∧ fr₁.body = fr.body := by
    unfold Frame.define at hd
    split at hd
    · obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hd; subst heq; exact ⟨rfl, rfl⟩
    · rw [runI_malformed] at hd; cases hd
  exact h.replace hframes fr₂ ((hfr.define hd).next (fun drops hd' u hu => by
    rw [hf₁.1]; exact hflags drops (hf₁.2 ▸ hd') u hu) hn)

/-- The work items that only drop themselves from the work keep the shape. -/
theorem stepWork_pop_shaped (h : m.Shaped prog) (hframes : m.frames = fr :: rest)
    (item : Item) (items : List Item)
    (hitem : item = .storeBacks [] ∨ (∃ c, item = .release c) ∨ (∃ src ty fw, item = .dropParts src ty [] fw))
    (hret : Returns (stepWork prog host m fr rest item items) st r s m' st' s') : m'.Shaped prog := by
  have hfr := h.frames fr (by rw [hframes]; simp)
  rcases hitem with rfl | ⟨c, rfl⟩ | ⟨src, ty, fw, rfl⟩ <;>
  · simp only [stepWork] at hret
    obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
    subst heq
    exact h.replace hframes _ (hfr.with_work _)

end

end Fe.Sem

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- `Return` to a caller that waits on a statement's call or a slide keeps the shape (the
    caller's pending call is cleared and its work set). -/
theorem execTerminator_return_shaped {prog : Program} {host : Host ρ σ} {m : Machine} {fr : Frame}
    {st : InterpState} {r : ρ} {s : σ} {m' : Machine} {st' : InterpState} {s' : σ}
    (h : m.Shaped prog) (caller : Frame) (rest' : List Frame)
    (hframes : m.frames = fr :: caller :: rest') (value : Option Operand) (p : Pending)
    (hp : caller.pending = some p) (hkind : p.kind ≠ .item)
    (hret : Returns (execTerminator prog host m fr (caller :: rest') (.return value)) st r s
      (.inl m') st' s') :
    m'.Shaped prog := by
  have hc := h.frames caller (by rw [hframes]; simp)
  have hpop : ∀ (w : List Item), Sum.inl (β := Value) m' =
      Sum.inl { m with frames := { caller with pending := none, work := w } :: rest' } → m'.Shaped prog :=
    fun w heq => (Sum.inl.inj heq) ▸ h.pop hframes _ ((hc.with_pending none).with_work w)
  unfold execTerminator at hret
  simp only [hp] at hret
  split at hret
  · obtain ⟨_, _, _, hm, -⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    rw [runI_malformed] at hm; cases hm
  cases value with
  | none =>
    cases hk : p.kind with
    | define result =>
      simp only [hk] at hret
      obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
      exact hpop _ heq
    | slide =>
      simp only [hk] at hret
      obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
      exact hpop _ heq
    | item => exact absurd hk hkind
  | some o =>
    obtain ⟨v, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    cases hk : p.kind with
    | define result =>
      simp only [hk] at hret
      obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
      exact hpop _ heq
    | slide =>
      simp only [hk] at hret
      obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
      exact hpop _ heq
    | item => exact absurd hk hkind

end Fe.Sem

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

section
variable {prog : Program} {host : Host ρ σ} {m : Machine} {fr : Frame} {rest : List Frame}
  {st : InterpState} {r : ρ} {s : σ} {m' : Machine} {st' : InterpState} {s' : σ}

/-- `placeBase` returns a shaped frame: the frame itself, or the frame with a root set. -/
theorem FrameShaped.placeBase (h : FrameShaped prog fr) (place : Place) {ref : Ref} {ty : TypeId}
    {steps : List Step} {fr' : Frame}
    (hret : Returns (Fe.Sem.placeBase prog fr place : InterpM ρ σ _) st r s (ref, ty, steps, fr') st' s') :
    FrameShaped prog fr' := by
  unfold Fe.Sem.placeBase at hret
  split at hret
  · obtain ⟨info, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    split at hret
    · obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
      cases heq; exact h
    · split at hret <;>
      first
        | (obtain ⟨_, _, _, hm, -⟩ := runI_bind _ _ _ _ _ _ _ _ hret
           rw [runI_malformed] at hm; cases hm)
        | (obtain ⟨_, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
           obtain ⟨_, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
           obtain ⟨_, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
           obtain ⟨fr₁, _, _, hset, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hret
           obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hp
           cases heq; exact h.setRoot hset)
    · rw [runI_malformed] at hret; cases hret
  · obtain ⟨_, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    obtain ⟨_, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    obtain ⟨_, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    obtain ⟨_, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    split at hret
    · split at hret
      · obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
        cases heq; exact h
      · rw [runI_malformed] at hret; cases hret
    · rw [runI_malformed] at hret; cases hret
  · obtain ⟨_, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    split at hret
    · obtain ⟨_, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
      obtain ⟨_, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
      split at hret
      · obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
        cases heq; exact h
      · rw [runI_malformed] at hret; cases hret
    · rw [runI_malformed] at hret; cases hret

/-- The statements that resolve a place base and leave a walk keep the shape. -/
theorem statementWork_place_shaped (h : m.Shaped prog) (hframes : m.frames = fr :: rest)
    (statement : Statement)
    (hkind : (∃ result place mode, statement.kind = .define result (.load place mode)) ∨
      (∃ result place kind pr, statement.kind = .define result (.borrow place kind pr)) ∨
      (∃ result place a, statement.kind = .define result (.makeView place a)) ∨
      (∃ d v, statement.kind = .store d v))
    (hret : Returns (statementWork prog host m fr rest statement) st r s m' st' s') :
    m'.Shaped prog := by
  have hfr := h.frames fr (by rw [hframes]; simp)
  unfold statementWork at hret
  have tail : ∀ (place : Place) (g : Ref × TypeId × List Step × Frame → Machine),
      (∀ x, ∃ w, g x = { m with frames := { x.2.2.2 with work := w } :: rest }) → ∀ st₁ s₁,
      runI (Fe.Sem.placeBase prog fr place >>= fun x => pure (g x)) st₁ r s₁ =
        some (.ok (.ok (m', st'), s')) → m'.Shaped prog := by
    intro place g hg st₁ s₁ hrun
    obtain ⟨x, _, _, hb, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
    obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hp
    subst heq
    obtain ⟨w, hw⟩ := hg x
    rw [hw]
    obtain ⟨rr, ty, steps, fr₁⟩ := x
    exact h.replace hframes _ ((hfr.placeBase place hb).with_work _)
  rcases hkind with ⟨result, place, mode, hk⟩ | ⟨result, place, kind, pr, hk⟩ |
    ⟨result, place, a, hk⟩ | ⟨d, v, hk⟩
  · rw [hk] at hret; simp only at hret; exact tail place _ (fun _ => ⟨_, rfl⟩) _ _ hret
  · rw [hk] at hret; simp only at hret; exact tail place _ (fun _ => ⟨_, rfl⟩) _ _ hret
  · rw [hk] at hret; simp only at hret; exact tail place _ (fun _ => ⟨_, rfl⟩) _ _ hret
  · rw [hk] at hret
    simp only at hret
    obtain ⟨x, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    exact tail d _ (fun _ => ⟨_, rfl⟩) _ _ hret

end

end Fe.Sem

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- `Yield` keeps the shape: the projection's frame, jumped to its resume block, is suspended in
    its caller's sessions, and the caller defines the call's value and goes on. -/
theorem execTerminator_yield_shaped {prog : Program} {host : Host ρ σ} {m : Machine} {fr₀ fr : Frame}
    {st : InterpState} {r : ρ} {s : σ} {m' : Machine} {st' : InterpState} {s' : σ}
    (h : m.Shaped prog) (caller : Frame) (rest' : List Frame)
    (hframes : m.frames = fr₀ :: caller :: rest') (hfr : FrameShaped prog fr)
    (value : Operand) (resume : Successor) (hresume : resume.block < fr.body.blocks.size)
    (hflags : FlagsFit fr) (hcflags : FlagsFit caller)
    (hret : Returns (execTerminator prog host m fr (caller :: rest') (.yield value resume)) st r s
      (.inl m') st' s') :
    m'.Shaped prog := by
  have hc := h.frames caller (by rw [hframes]; simp)
  simp only [execTerminator] at hret
  obtain ⟨v, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  split at hret
  · rename_i result copies hp
    split at hret
    · obtain ⟨_, _, _, hm, -⟩ := runI_bind _ _ _ _ _ _ _ _ hret
      rw [runI_malformed] at hm; cases hm
    · obtain ⟨suspended, _, _, hj, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
      obtain ⟨fr₁, _, _, hd, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
      obtain ⟨fr₂, _, _, hn, hp'⟩ := runI_bind _ _ _ _ _ _ _ _ hret
      obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hp'
      cases heq
      have hsus := hfr.jump hresume hflags hj
      have hc' := (hc.with_pending none).push_session (result, suspended, copies) hsus
      have hf₁ : fr₁.flags = caller.flags ∧ fr₁.body = caller.body := by
        unfold Frame.define at hd
        split at hd
        · obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hd; subst heq; exact ⟨rfl, rfl⟩
        · rw [runI_malformed] at hd; cases hd
      exact h.pop hframes fr₂ ((hc'.define hd).next (fun drops hd' u hu => by
        rw [hf₁.1]; exact hcflags drops (hf₁.2 ▸ hd') u hu) hn)
  · rw [runI_malformed] at hret; cases hret

end Fe.Sem

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

section
variable {prog : Program} {host : Host ρ σ} {m : Machine} {fr : Frame} {rest : List Frame}
  {st : InterpState} {r : ρ} {s : σ} {m' : Machine} {st' : InterpState} {s' : σ}

/-- `readForDrop` returns a shaped frame: the frame itself, or `placeBase`'s. -/
theorem FrameShaped.readForDrop (h : FrameShaped prog fr) (src : DropSrc) (path : List Step)
    (ty : TypeId) (read : DropRead) {work : List Item} {fr' : Frame}
    (hret : Returns (Fe.Sem.readForDrop prog fr src path ty read : InterpM ρ σ _) st r s (work, fr') st' s') :
    FrameShaped prog fr' := by
  unfold Fe.Sem.readForDrop at hret
  cases src with
  | value v =>
    obtain ⟨_, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    obtain ⟨_, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
    cases heq; exact h
  | place place =>
    obtain ⟨⟨rr, rty, steps, fr₁⟩, _, _, hb, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
    cases heq; exact h.placeBase place hb

theorem stepWork_storeBacks_cons_shaped (h : m.Shaped prog) (hframes : m.frames = fr :: rest)
    (copy : LaneCopy) (copies : List LaneCopy) (items : List Item)
    (hret : Returns (stepWork prog host m fr rest (.storeBacks (copy :: copies)) items) st r s m' st' s') :
    m'.Shaped prog := by
  have hfr := h.frames fr (by rw [hframes]; simp)
  simp only [stepWork] at hret
  obtain ⟨_, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
  subst heq
  exact h.replace hframes _ (hfr.with_work _)

theorem stepWork_dropParts_cons_shaped (h : m.Shaped prog) (hframes : m.frames = fr :: rest)
    (src : DropSrc) (ty : TypeId) (part : DropPart) (parts : List DropPart) (fw : Bool)
    (items : List Item)
    (hret : Returns (stepWork prog host m fr rest (.dropParts src ty (part :: parts) fw) items) st r s
      m' st' s') :
    m'.Shaped prog := by
  have hfr := h.frames fr (by rw [hframes]; simp)
  simp only [stepWork] at hret
  obtain ⟨_, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  obtain ⟨_, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  obtain ⟨_, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
  subst heq
  exact h.replace hframes _ (hfr.with_work _)

theorem stepWork_dropPart_shaped (h : m.Shaped prog) (hframes : m.frames = fr :: rest)
    (part : DropPartWork) (items : List Item)
    (hret : Returns (stepWork prog host m fr rest (.dropPart part) items) st r s m' st' s') :
    m'.Shaped prog := by
  have hfr := h.frames fr (by rw [hframes]; simp)
  simp only [stepWork] at hret
  split at hret
  · obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
    subst heq
    exact h.replace hframes _ (hfr.with_work _)
  · obtain ⟨⟨work, fr₁⟩, _, _, hrd, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    obtain ⟨heq, -, -⟩ := runI_pure _ _ _ _ _ _ _ hret
    subst heq
    exact h.replace hframes _ ((hfr.readForDrop _ _ _ _ hrd).with_work _)

end

end Fe.Sem
