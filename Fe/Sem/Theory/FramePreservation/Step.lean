import Fe.Sem.Theory.FramePreservation.Enter
import Fe.Sem.Theory.FramePreservation.Check

/-!
# `step` at a terminator

`step` at a frame with no work left and no statement left applies the flag updates before the
terminator and runs `execTerminator` on the frame it gets (`step_at_terminator`); the flags are
no part of the invariant (`frameViolation_withFlags`, `violation_withFlags`), so the theorems of
`Terminators`, `Return` and `Sessions` apply to that frame.
-/

set_option linter.unusedSimpArgs false

namespace Fe.Sem.Frames

open Fe.IR Fe.Host

variable {ρ σ : Type}

theorem frameViolation_withFlags (prog : Program) (cells : Array (Option Value)) (n : Nat)
    (fr : Frame) (flags : Array Bool) (h : frameViolation prog cells n fr = none) :
    frameViolation prog cells n { fr with flags } = none := by
  cases n with
  | zero => exact absurd h (frameViolation_zero _ _ _)
  | succ n =>
    rw [frameViolation_succ_none_iff] at h ⊢
    exact h.withFlags flags

theorem violation_withFlags (prog : Program) (cells : Array (Option Value)) (fr : Frame)
    (rest : List Frame) (flags : Array Bool)
    (h : Machine.violation prog cells { frames := fr :: rest } = none) :
    Machine.violation prog cells { frames := { fr with flags } :: rest } = none := by
  obtain ⟨h₁, h₂⟩ := (violation_cons _ _ _ _).mp h
  exact (violation_cons _ _ _ _).mpr ⟨frameViolation_withFlags _ _ _ _ _ h₁, h₂⟩

/-- `step` at a terminator. -/
theorem step_at_terminator (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (block : Block) (hm : m.frames = fr :: rest)
    (hb : fr.body.blocks[fr.block]? = some block) (hw : fr.work = [])
    (hs : block.statements[fr.stmt]? = none) (st : InterpState) (r : ρ) (s : σ)
    (x : Machine ⊕ Value) (st' : InterpState) (s' : σ)
    (h : runI (step prog host m) st r s = some (.ok (.ok (x, st'), s'))) :
    ∃ flags, runI (execTerminator prog host m { fr with flags } rest block.terminator) st r s =
      some (.ok (.ok (x, st'), s')) := by
  unfold step at h
  simp only [hm] at h
  obtain ⟨b, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨hb', rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₁
  rw [hb] at hb'
  cases hb'
  simp only [hw, hs] at h₂
  obtain ⟨fr₁, st₂, s₂, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨flags, rfl, rfl, rfl⟩ := applyFlags_run _ _ _ _ _ _ _ _ h₃
  exact ⟨flags, h₄⟩

end Fe.Sem.Frames
