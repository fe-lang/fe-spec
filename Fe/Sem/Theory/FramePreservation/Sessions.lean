import Fe.Sem.Theory.FramePreservation.Return

/-!
# Preservation for sessions: `Yield` and the `End` of a session

* `Yield` suspends the projection's frame, jumped to its resume block, as a session of its
  caller, which defines the call's value as the yielded value and goes past the call
  (`execTerminator_yield`).  The suspended frame sits one level deeper in the caller's sessions
  than it was on the stack, so it must be typed at one fuel less: the hypothesis
  `frameViolation prog st.cells 1023 fr = none` (the yielding frame's sessions nest at most 1022
  deep).  `Machine.violation`'s fixed fuel of 1024 makes the invariant fail for a machine whose
  sessions nest 1024 deep, which a chain of projections can reach (see the report).  As for
  `Return`, the yielded value must be of the type of the value the caller defines
  (`hty`), which the stack does not record.
* The `End` of a session puts the suspended frame back on top of its caller, which waits for the
  slide with the session's lane copies (`statementWork_end_session`).
-/

set_option linter.unusedSimpArgs false

namespace Fe.Sem.Frames

open Fe.IR Fe.Host

variable {ρ σ : Type}

theorem next_run (fr : Frame) (st : InterpState) (r : ρ) (s : σ) (fr' : Frame)
    (st' : InterpState) (s' : σ) (h : runI (fr.next) st r s = some (.ok (.ok (fr', st'), s'))) :
    ∃ flags, fr' = { fr with flags, stmt := fr.stmt + 1, work := [] } ∧ st' = st ∧ s' = s := by
  unfold Frame.next at h
  obtain ⟨stmt, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨-, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₁
  obtain ⟨fr₁, st₂, s₂, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨flags, rfl, rfl, rfl⟩ := applyFlags_run _ _ _ _ _ _ _ _ h₃
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₄
  exact ⟨flags, rfl, rfl, rfl⟩

/-- A frame without its work, at another statement, with other flags. -/
theorem FrameOk.clearWork {prog : Program} {cells : Array (Option Value)} {fuel : Nat}
    {fr : Frame} (h : FrameOk prog cells fuel fr) (flags : Array Bool) (stmt : Nat) :
    FrameOk prog cells fuel { fr with flags, stmt, work := [] } := by
  refine h.of_le rfl h.env (fun _ _ h => h) ?_ (by simp) (fun _ h => h)
  intro c hc
  simp only [checkedCopies, workCopies, List.foldl_nil, Array.append_empty] at hc
  exact Array.mem_append_left _ hc

theorem next_frameOk {prog : Program} {cells : Array (Option Value)} {fuel : Nat} {fr : Frame}
    (h : FrameOk prog cells fuel fr) (st : InterpState) (r : ρ) (s : σ) (fr' : Frame)
    (st' : InterpState) (s' : σ) (hr : runI (fr.next) st r s = some (.ok (.ok (fr', st'), s'))) :
    FrameOk prog cells fuel fr' ∧ st' = st ∧ s' = s := by
  obtain ⟨flags, rfl, rfl, rfl⟩ := next_run fr st r s fr' st' s' hr
  exact ⟨h.clearWork flags _, rfl, rfl⟩

/-- The caller after a yield: its pending call becomes a session holding the suspended frame and
    the call's copies. -/
theorem FrameOk.yielded {prog : Program} {cells : Array (Option Value)} {fuel : Nat}
    {caller : Frame} {pending : Pending} (h : FrameOk prog cells fuel caller)
    (hp : caller.pending = some pending) (result : ValueId) (suspended : Frame)
    (hs : frameViolation prog cells fuel suspended = none) :
    FrameOk prog cells fuel
      { caller with pending := none, sessions := caller.sessions.push (result, suspended, pending.copies) } where
  env := h.env
  roots := h.roots
  copies := by
    intro c hc
    apply h.copies
    rw [mem_checkedCopies] at hc ⊢
    simp only [Option.map_none, Option.getD_none, Array.flatMap_push, Array.mem_append] at hc
    rw [hp]
    simp only [Option.map_some, Option.getD_some]
    rcases hc with hc | hc | (hc | hc) | hc
    · exact Or.inl hc
    · simp at hc
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inr hc))
  work := h.work
  sessions := by
    intro e he
    rcases Array.mem_push.mp he with he | rfl
    · exact h.sessions e he
    · exact hs

/-- `Yield` keeps the machine typed. -/
theorem execTerminator_yield (prog : Program) (host : Host ρ σ) (m : Machine)
    (fr caller : Frame) (rest : List Frame) (value : Operand) (resume : Successor)
    (result : ValueId) (copies : Array LaneCopy) (st : InterpState) (r : ρ) (s : σ)
    (m' : Machine) (st' : InterpState) (s' : σ)
    (hv : Machine.violation prog st.cells { frames := fr :: caller :: rest } = none)
    (hdeep : frameViolation prog st.cells 1023 fr = none)
    (hpending : caller.pending = some ⟨.define result, copies⟩)
    (hsucc : SuccessorTyped fr.body resume)
    (hty : ∀ info, caller.body.values[result]? = some info →
      ∃ oinfo, fr.body.values[value.value]? = some oinfo ∧ oinfo.ty = info.ty)
    (h : runI (execTerminator prog host m fr (caller :: rest) (.yield value resume)) st r s =
      some (.ok (.ok (.inl m', st'), s'))) :
    Machine.violation prog st'.cells m' = none := by
  obtain ⟨hfr, hv'⟩ := (violation_cons _ _ _ _).mp hv
  obtain ⟨hcaller, hrest⟩ := (violation_cons _ _ _ _).mp hv'
  rw [show (1024 : Nat) = 1023 + 1 from rfl, frameViolation_succ_none_iff] at hfr hcaller
  rw [show (1023 : Nat) = 1022 + 1 from rfl, frameViolation_succ_none_iff] at hdeep
  simp only [execTerminator] at h
  obtain ⟨v, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨hvenv, rfl, rfl⟩ := value_run _ _ _ _ _ _ _ _ h₁
  simp only [hpending] at h₂
  split at h₂
  · exact absurd h₂ (runI_throw_bind_ne' _ _ _ _ _ _ _ _)
  obtain ⟨suspended, st₂, s₂, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨hsus, -, -, -, -, -, rfl, rfl⟩ :=
    jump_frameOk prog 1022 fr resume _ r _ suspended _ _ hdeep hsucc h₃
  obtain ⟨fr₁, st₃, s₃, h₅, h₆⟩ := runI_bind _ _ _ _ _ _ _ _ h₄
  obtain ⟨hdef, rfl, rfl, rfl⟩ := define_run _ _ _ _ _ _ _ _ _ h₅
  obtain ⟨fr₂, st₄, s₄, h₇, h₈⟩ := runI_bind _ _ _ _ _ _ _ _ h₆
  obtain ⟨he, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₈
  cases he
  have hy := hcaller.yielded hpending result suspended
    ((frameViolation_succ_none_iff _ _ _ _).mpr hsus)
  have hd := hy.defined result v hdef (fun info hinfo => by
    obtain ⟨oinfo, ho, heq⟩ := hty info hinfo
    rw [← heq]
    exact hfr.env _ _ _ hvenv ho)
  obtain ⟨hn, rfl, rfl⟩ := next_frameOk hd _ _ _ _ _ _ h₇
  exact violation_of_frameOk hn hrest

/-- The `End` of a session: the suspended frame resumes its slide above the caller, which waits
    for it with the session's lane copies. -/
theorem statementWork_end_session (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (statement : Statement) (access : ValueId) (e : ValueId × Frame × Array LaneCopy)
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (hv : Machine.violation prog st.cells { frames := fr :: rest } = none)
    (hkind : statement.kind = .end access)
    (hfind : fr.sessions.find? (·.1 == access) = some e)
    (h : runI (statementWork prog host m fr rest statement) st r s =
      some (.ok (.ok (m', st'), s'))) :
    Machine.violation prog st'.cells m' = none := by
  obtain ⟨id, suspended, copies⟩ := e
  simp only [statementWork, hkind, hfind] at h
  obtain ⟨he, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
  cases he
  obtain ⟨hfr, hrest⟩ := (violation_cons _ _ _ _).mp hv
  rw [show (1024 : Nat) = 1023 + 1 from rfl, frameViolation_succ_none_iff] at hfr
  have hmem := Array.mem_of_find?_eq_some hfind
  have hsus := frameViolation_fuel_succ _ _ _ _ (hfr.sessions _ hmem)
  refine (violation_cons _ _ _ _).mpr ⟨hsus, violation_of_frameOk ?_ hrest⟩
  refine hfr.of_le rfl hfr.env (fun _ _ h => h) ?_ (fun _ h => h) ?_
  · intro c hc
    rw [mem_checkedCopies] at hc ⊢
    simp only [Option.map_some, Option.getD_some] at hc
    rcases hc with hc | hc | hc | hc
    · exact Or.inl hc
    · refine Or.inr (Or.inr (Or.inl ?_))
      exact Array.mem_flatMap.mpr ⟨_, hmem, hc⟩
    · refine Or.inr (Or.inr (Or.inl ?_))
      obtain ⟨x, hx, hcx⟩ := Array.mem_flatMap.mp hc
      exact Array.mem_flatMap.mpr ⟨x, (Array.mem_filter.mp hx).1, hcx⟩
    · exact Or.inr (Or.inr (Or.inr hc))
  · intro x hx
    exact (Array.mem_filter.mp hx).1

end Fe.Sem.Frames
