import Fe.Sem.Theory.FramePreservation.Step

/-!
# Composed: `step` at a jumping terminator keeps the typing half

The per-case lemmas of `FramePreservation/` composed into one statement about `step`, for the
subset of machines whose next action is a jumping terminator (`Goto`, `Branch`, `MatchEnum`):
from `Program.check` and `Machine.Invariant` alone, the machine `step` yields has the typing half
of the invariant (`Frames.Typing`: the store's check and every frame without a violation). The
shape half and the other terminators (`Return`, `Yield`, which still take hypotheses) are not
covered.
-/

namespace Fe.Sem.Frames

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- The next action of `m` is a jumping terminator: the innermost frame has no work and no
    statement left, and its block ends in `Goto`, `Branch` or `MatchEnum`. -/
def AtJump (m : Machine) : Prop :=
  ∃ fr rest block, m.frames = fr :: rest ∧ fr.body.blocks[fr.block]? = some block ∧
    fr.work = [] ∧ block.statements[fr.stmt]? = none ∧
    match block.terminator with
    | .goto _ | .branch .. | .matchEnum .. => True
    | _ => False

/-- `step` at a jumping terminator of a checked program keeps the typing half of the invariant. -/
theorem step_atJump_typing (prog : Program) (hcheck : prog.check = .ok ()) (host : Host ρ σ)
    (m : Machine) (st : InterpState) (hinv : Machine.Invariant prog st m) (hat : AtJump m)
    (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (h : runI (step prog host m) st r s = some (.ok (.ok (.inl m', st'), s'))) :
    Typing prog st' m' := by
  obtain ⟨fr, rest, block, hm, hb, hw, hs, hk⟩ := hat
  have hv : Typing prog st { frames := fr :: rest } := by
    obtain ⟨frames⟩ := m
    simp only at hm
    subst hm
    exact typing_of_violation prog st _ hinv.1
  obtain ⟨⟨f, owner, projection, dropImpl, result, hf, hfk⟩, -⟩ :=
    (ofProgram_iff prog fr).mp (hinv.2 fr (by rw [hm]; exact List.mem_cons_self ..))
  have hterm := check_terminator prog hcheck fr.func f hf owner projection dropImpl result fr.body
    hfk fr.block block hb
  obtain ⟨flags, h'⟩ := step_at_terminator prog host m fr rest block hm hb hw hs st r s _ st' s' h
  have hv' := typing_withFlags prog st fr rest flags hv
  revert hk hterm h'
  cases block.terminator with
  | goto t =>
    intro _ hterm h'
    exact execTerminator_goto prog host m _ rest t st r s m' st' s' hv'
      (terminator_goto_typed _ t hterm) h'
  | branch cond t e =>
    intro _ hterm h'
    obtain ⟨ht, he⟩ := terminator_branch_typed _ cond t e hterm
    exact execTerminator_branch prog host m _ rest cond t e st r s m' st' s' hv' ht he h'
  | matchEnum v enumTy cases dflt =>
    intro _ hterm h'
    obtain ⟨hc, hd⟩ := terminator_matchEnum_typed _ v enumTy cases dflt hterm
    exact execTerminator_matchEnum prog host m _ rest v enumTy cases dflt st r s m' st' s' hv'
      hc hd h'
  | _ => intro hk; exact hk.elim

end Fe.Sem.Frames
