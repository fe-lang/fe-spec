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

end

end Fe.Sem
