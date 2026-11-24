import Fe.Sem.Theory.Progress.Enum
import Fe.Sem.Theory.Progress.Project

/-!
# No `malformed`: `step`, by its dispatch

`step` on a machine with a frame (`MachineWf.nonempty`) at a block of its body (`FrameWf.block`)
does the frame's next work item, its statement, or (after the flag updates before it) its
terminator; it does not fail `malformed` if the piece it does does not.  The pieces are the
lemmas of `Progress/Expr.lean`, `Terminator.lean`, `Enum.lean` and `Project.lean` (and, open,
the work items and the place-walking statements).
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

theorem step_noMal (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame) (rest : List Frame)
    (hframes : m.frames = fr :: rest) (block : Block) (hblock : fr.body.blocks[fr.block]? = some block)
    (st : InterpState) (r : ρ) (s : σ)
    (hwork : ∀ item items, fr.work = item :: items →
      NoMal (stepWork prog host m fr rest item items) st r s)
    (hstmt : ∀ statement, fr.work = [] → block.statements[fr.stmt]? = some statement →
      NoMal (execStatement prog host m fr rest statement) st r s)
    (hflags : ∀ drops, fr.body.drops = some drops → ∀ u ∈ drops.updates.toList, u.flag < fr.flags.size)
    (hterm : fr.work = [] → block.statements[fr.stmt]? = none →
      ∀ fr', fr'.env = fr.env → fr'.body = fr.body → fr'.block = fr.block →
        fr'.flags.size = fr.flags.size → Returns (fr.applyFlags (.beforeTerminator fr.block) : InterpM ρ σ Frame) st r s fr' st s →
        NoMal (execTerminator prog host m fr' rest block.terminator) st r s) :
    NoMal (step prog host m) st r s := by
  unfold step
  rw [hframes]
  simp only
  rw [hblock]
  refine NoMal.bind_returns (Returns.expectSome _ _ st r s) ?_
  cases hw : fr.work with
  | cons item items => exact NoMal.map (hwork item items hw)
  | nil =>
    cases hs : block.statements[fr.stmt]? with
    | some statement => exact NoMal.map (hstmt statement hw hs)
    | none =>
      obtain ⟨fr', h', henv, hbody, hbl, hfl⟩ := fr.applyFlags_returns (.beforeTerminator fr.block) hflags st r s
      exact NoMal.bind_returns h' (hterm hw hs fr' henv hbody hbl hfl h')

/-- The empty machine is the one machine `step` always fails `malformed` on (given a block): a
    machine with a frame steps without `malformed` exactly when its piece does. -/
theorem step_malformed_of_empty (prog : Program) (host : Host ρ σ) (st : InterpState) (r : ρ) (s : σ) :
    ¬ NoMal (step prog host ⟨[]⟩ : InterpM ρ σ (Machine ⊕ Value)) st r s :=
  not_noMal_malformed _ st r s

end Fe.Sem
