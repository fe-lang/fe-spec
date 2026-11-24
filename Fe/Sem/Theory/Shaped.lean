import Fe.Sem.Theory.Progress.Shape
import Fe.Sem.Theory.FramePreservation.Cells
import Fe.Sem.Theory.ExprPreservation

/-!
# The invariant gives the progress proofs' shape

`Machine.violation` checks each frame's shape (`frameShapeViolation`, also for every frame
suspended in a session) since `5f80407`, and `Machine.Invariant` that every frame runs a body of
the program, so the progress branch's structural hypothesis `Machine.Shaped` follows from the
invariant (`shaped_of_invariant`).
-/

namespace Fe.Sem

open Fe.IR

/-- A frame of its shape that runs a body of the program is well formed. -/
theorem frameWf_of_shape {prog : Program} {b : Bool} {fr : Frame}
    (h : frameShapeViolation b fr = none)
    (hbody : ∃ f owner projection dropImpl result, prog.funcs[fr.func]? = some f ∧
      f.kind = .body owner projection dropImpl result fr.body) : FrameWf prog fr := by
  unfold frameShapeViolation at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  split at h; · cases h
  rename_i h3
  split at h; · cases h
  rename_i h4
  split at h; · cases h
  rename_i h5
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h1 h2 h3
  simp only [Bool.not_eq_true', Bool.not_eq_false] at h5
  have h4 : fr.block < fr.body.blocks.size := Nat.not_le.mp h4
  refine ⟨hbody, h4, h1, h2, fun drops hd => by simpa [hd] using h3, ?_⟩
  intro i info hi hr
  have := Fe.Sem.zip_all_get h5 hr hi
  simp only [Option.isSome_none, Bool.false_or] at this
  revert this
  rcases info.kind <;> simp

/-- A frame of its shape, without a violation, running a body of the program, is shaped, and so
    is every frame suspended in its sessions. -/
theorem frameShaped_of {prog : Program} {st : InterpState} {b : Bool} (fr : Frame)
    (hs : frameShapeViolation b fr = none) (hv : frameViolation prog st fr = none)
    (hp : Frame.ofProgram prog fr) : FrameShaped prog fr := by
  have hok := (Frames.frameViolation_none_iff prog st fr).mp hv
  have hp' := (Frames.ofProgram_iff prog fr).mp hp
  refine .mk fr (frameWf_of_shape hs hp'.1) fun e he => ?_
  have he' : e ∈ fr.sessions := Array.mem_def.mpr he
  exact frameShaped_of e.2.1 (hok.sessions e he').1 (hok.sessions e he').2 (hp'.2 e he')
termination_by sizeOf fr
decreasing_by
  obtain ⟨func, body, block, stmt, env, roots, borrows, pending, ⟨sessions⟩, work, flags⟩ := fr
  obtain ⟨id, sub, cs⟩ := e
  have : sizeOf (id, sub, cs) < sizeOf sessions := List.sizeOf_lt_of_mem he
  simp_wf
  simp only [Prod.mk.sizeOf_spec] at this
  omega

/-- The invariant gives the shape the no-`malformed` lemmas assume. -/
theorem shaped_of_invariant (prog : Program) (st : InterpState) (m : Machine)
    (h : Machine.Invariant prog st m) : m.Shaped prog := by
  obtain ⟨hv, hp⟩ := h
  unfold Machine.violation at hv
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff,
    List.findSome?_eq_none_iff] at hv
  obtain ⟨hne, -, hcallers, -, hshape, hframes⟩ := hv
  refine ⟨fun he => by simp [he] at hne, fun fr hfr => ?_, fun fr hfr => ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hfr
    exact frameShaped_of fr (hshape (fr, i) (List.mem_zipIdx_iff_getElem?.mpr hi)) (hframes fr hfr)
      (hp fr hfr)
  · have := hcallers fr (by cases hm : m.frames <;> simp_all)
    revert this
    cases fr.pending <;> simp

end Fe.Sem
