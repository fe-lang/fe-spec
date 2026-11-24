import Fe.Sem.Theory.FramePreservation.Step
import Fe.Sem.Theory.YieldShape

/-!
# Composed: `step` at some terminators keeps the typing half

The per-case lemmas of `FramePreservation/` composed into statements about `step`, for the
machines whose next action is a jumping terminator (`Goto`, `Branch`, `MatchEnum`:
`step_atJump_typing`) or a `Return` of an operand into a caller's definition
(`step_atReturnDefine_typing`), from `Program.check` and `Machine.Invariant` alone, or a `Yield`
into a caller's definition (`step_atYieldDefine_typing`): the
machine `step` yields has the typing half of the invariant (`Frames.Typing`: the store's check and
every frame without a violation); so does a `Return` ending a slide (`step_atReturnSlide_typing`),
and `step_atCoveredTerminator_typing` is their union. The shape half, and `Return` without an
operand into a definition or to a work item, are not covered.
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
  obtain ⟨flags, -, h'⟩ := step_at_terminator prog host m fr rest block hm hb hw hs st r s _ st' s' h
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

/-- No value is of type `never`. -/
theorem hasType_never {prog : Program} {tys : Array TypeId} {fuel : Nat} {ty : TypeId} {v : Value}
    (hk : kind? prog ty = some .never) : hasType prog tys fuel ty v = false := by
  unfold kind? at hk
  cases ht : prog.types[ty]? with
  | none => simp [ht] at hk
  | some info =>
    obtain ⟨name, kind, a, b, c, d, e, f, g⟩ := info
    simp only [ht, Option.map_some, Option.some.injEq] at hk
    subst hk
    cases fuel with
    | zero => simp [hasType]
    | succ n => cases v <;> simp [hasType, ht]

/-- The next action of `m` is `Return` of an operand to a caller that waits to define a value. -/
def AtReturnDefine (m : Machine) : Prop :=
  ∃ fr caller rest block op result copies, m.frames = fr :: caller :: rest ∧
    fr.body.blocks[fr.block]? = some block ∧ fr.work = [] ∧ block.statements[fr.stmt]? = none ∧
    block.terminator = .return (some op) ∧ caller.pending = some ⟨.define result, copies⟩

/-- **Composed:** `step` at a `Return` of an operand into a caller's definition keeps the typing
    half of the invariant, from `Program.check` and `Machine.Invariant` alone: the invariant links
    the caller's value type to the callee's `funcResult` (or `never`, which no value has), and the
    checker's `Return` rule links the operand's type to it. -/
theorem step_atReturnDefine_typing (prog : Program) (hcheck : prog.check = .ok ())
    (host : Host ρ σ) (m : Machine) (st : InterpState) (hinv : Machine.Invariant prog st m)
    (hat : AtReturnDefine m) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (h : runI (step prog host m) st r s = some (.ok (.ok (.inl m', st'), s'))) :
    Typing prog st' m' := by
  obtain ⟨fr, caller, rest, block, op, result, copies, hm, hb, hw, hs, hterm, hpending⟩ := hat
  have hv : Typing prog st { frames := fr :: caller :: rest } := by
    obtain ⟨frames⟩ := m
    simp only at hm
    subst hm
    exact typing_of_violation prog st _ hinv.1
  obtain ⟨⟨f, owner, projection, dropImpl, result', hf, hfk⟩, -⟩ :=
    (ofProgram_iff prog fr).mp (hinv.2 fr (by rw [hm]; exact List.mem_cons_self ..))
  have hcheckT := check_terminator prog hcheck fr.func f hf owner projection dropImpl result' fr.body
    hfk fr.block block hb
  rw [hterm] at hcheckT
  obtain ⟨oinfo, hoinfo, hoty⟩ := terminator_return_typed _ op hcheckT
  -- The invariant's clause for a caller waiting to define a value.
  have hpc : ∀ info, caller.body.values[result]? = some info →
      (info.ty == BodyCtx.funcResult f || kind? prog (BodyCtx.funcResult f) == some .never) = true := by
    intro info hinfo
    have h1 := hinv.1
    unfold Machine.violation at h1
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff,
      List.findSome?_eq_none_iff] at h1
    have := h1.2.2.2.1 (fr, caller) (by rw [hm]; simp)
    simp only [hpending, hinfo, hf] at this
    revert this
    split
    · rename_i hc
      intro
      exact hc
    · simp
  dsimp only at hoty
  obtain ⟨flags, -, h'⟩ := step_at_terminator prog host m fr (caller :: rest) block hm hb hw hs st r s _
    st' s' h
  rw [hterm] at h'
  have hv' := typing_withFlags prog st fr (caller :: rest) flags hv
  refine execTerminator_return_define prog host m { fr with flags } caller rest (some op) result
    copies st r s m' st' s' hv' hpending (fun info hinfo => ?_) h'
  have hc := hpc info hinfo
  simp only [Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with heq | hnever
  · exact ⟨oinfo, hoinfo, hoty.trans heq.symm⟩
  · exfalso
    obtain ⟨w, hwv, -⟩ := return_prefix prog host m { fr with flags } _ (some op) st r s _ st' s' h'
    have hok := (frameViolation_none_iff _ _ _).mp ((typing_cons _ _ _ _).mp hv').1
    have htyped := hok.env op.value w oinfo hwv hoinfo
    have h2 : hasType prog st.tys (typeFuel prog) oinfo.ty w = true := htyped
    rw [hoty, hasType_never hnever] at h2
    cases h2

/-- The flag updates of every body of the program name flags of its elaboration (`checkDrops`'s
    `flag update.flag`; `check_dropFlags`). -/
def DropFlagsInRange (prog : Program) : Prop :=
  ∀ (func : FuncId) f owner projection dropImpl result body, prog.funcs[func]? = some f →
    f.kind = .body owner projection dropImpl result body →
    ∀ drops, body.drops = some drops → ∀ u ∈ drops.updates.toList, u.flag < drops.flags.size

theorem checkDrops_flags (c : BodyCtx) (h : c.checkDrops = .ok ()) :
    ∀ drops, c.body.drops = some drops → ∀ u ∈ drops.updates.toList, u.flag < drops.flags.size := by
  intro drops hd u hu
  unfold BodyCtx.checkDrops at h
  simp only [hd] at h
  obtain ⟨u0, h₁, -⟩ := except_bind_ok h
  rw [← Array.forIn_toList] at h₁
  obtain ⟨y, hy⟩ := forIn_except_ok _ (fun x y hxy => by
      obtain ⟨_, -, h1⟩ := except_bind_ok hxy
      obtain ⟨_, -, h2⟩ := except_bind_ok h1
      simp only [pure, Except.pure, Except.ok.injEq] at h2
      exact h2.symm) _ _ h₁ u hu
  obtain ⟨_, hf, -⟩ := except_bind_ok hy
  simpa using checkThat_ok hf

/-- A checked program's flag updates are in range. -/
theorem check_dropFlags (prog : Program) (h : prog.check = .ok ()) : DropFlagsInRange prog := by
  intro func f owner projection dropImpl result body hf hk
  have hw := (check_body prog h f (Array.mem_of_getElem? hf) owner projection dropImpl result body hk).2
  unfold BodyCtx.checkWellFormed at hw
  obtain ⟨_, hd, -⟩ := except_bind_ok hw
  exact checkDrops_flags _ hd

/-- The next action of `m` is `Yield` to a caller that waits to define a value. -/
def AtYieldDefine (m : Machine) : Prop :=
  ∃ fr caller rest block op resume result copies, m.frames = fr :: caller :: rest ∧
    fr.body.blocks[fr.block]? = some block ∧ fr.work = [] ∧ block.statements[fr.stmt]? = none ∧
    block.terminator = .yield op resume ∧ caller.pending = some ⟨.define result, copies⟩

/-- **Composed:** `step` at a `Yield` to a caller's definition keeps the typing half of the
    invariant, from `Program.check` and `Machine.Invariant` alone. -/
theorem step_atYieldDefine_typing (prog : Program) (hcheck : prog.check = .ok ())
    (host : Host ρ σ) (m : Machine) (st : InterpState)
    (hinv : Machine.Invariant prog st m) (hat : AtYieldDefine m) (r : ρ) (s : σ) (m' : Machine)
    (st' : InterpState) (s' : σ)
    (h : runI (step prog host m) st r s = some (.ok (.ok (.inl m', st'), s'))) :
    Typing prog st' m' := by
  obtain ⟨fr, caller, rest, block, op, resume, result, copies, hm, hb, hw, hs, hterm, hpending⟩ := hat
  have hdrops := check_dropFlags prog hcheck
  have hv : Typing prog st { frames := fr :: caller :: rest } := by
    obtain ⟨frames⟩ := m
    simp only at hm
    subst hm
    exact typing_of_violation prog st _ hinv.1
  have hmem : fr ∈ m.frames := by rw [hm]; exact List.mem_cons_self ..
  obtain ⟨⟨f, owner, projection, dropImpl, result', hf, hfk⟩, -⟩ :=
    (ofProgram_iff prog fr).mp (hinv.2 fr hmem)
  have hcheckT := check_terminator prog hcheck fr.func f hf owner projection dropImpl result' fr.body
    hfk fr.block block hb
  rw [hterm] at hcheckT
  obtain ⟨hsucc, oinfo, hoinfo, hoty⟩ := terminator_yield_typed _ op resume hcheckT
  dsimp only at hoty
  have h1 := hinv.1
  unfold Machine.violation at h1
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff,
    List.findSome?_eq_none_iff] at h1
  have hpc : ∀ info, caller.body.values[result]? = some info →
      (info.ty == BodyCtx.funcResult f || kind? prog (BodyCtx.funcResult f) == some .never) = true := by
    intro info hinfo
    have := h1.2.2.2.1 (fr, caller) (by rw [hm]; simp)
    simp only [hpending, hinfo, hf] at this
    revert this
    split
    · rename_i hc
      intro
      exact hc
    · simp
  have hsh : FrameShaped prog fr := (shaped_of_invariant prog st m hinv).frames fr hmem
  have hs0 : frameShapeViolation true fr = none :=
    h1.2.2.2.2.1 (fr, 0) (List.mem_zipIdx_iff_getElem?.mpr (by rw [hm]; rfl))
  have hflags : ∀ drops, fr.body.drops = some drops → ∀ u ∈ drops.updates.toList,
      u.flag < fr.flags.size := fun d hd u hu => by
    rw [hsh.wf.flagsSize d hd]
    exact hdrops fr.func f owner projection dropImpl result' fr.body hf hfk d hd u hu
  obtain ⟨flags, hap, h'⟩ := step_at_terminator prog host m fr (caller :: rest) block hm hb hw hs
    st r s _ st' s' h
  rw [hterm] at h'
  obtain ⟨fr'', h'', -, -, -, hsize⟩ := fr.applyFlags_returns (.beforeTerminator fr.block) hflags st r s
  have hfr'' := Returns.unique hap h''
  subst hfr''
  simp only at hsize
  have hsh₁ := hsh.applyFlags hflags hap
  have hs₁ : frameShapeViolation true { fr with flags } = none := by
    unfold frameShapeViolation at hs0 ⊢
    simp only [hsize]
    exact hs0
  have hflags₁ : ∀ drops, ({ fr with flags } : Frame).body.drops = some drops →
      ∀ u ∈ drops.updates.toList, u.flag < ({ fr with flags } : Frame).flags.size :=
    fun d hd u hu => by simp only at hd ⊢; rw [hsize]; exact hflags d hd u hu
  have hv' := typing_withFlags prog st fr (caller :: rest) flags hv
  refine execTerminator_yield_typed prog host m { fr with flags } caller rest op resume result copies
    st r s m' st' s' hv' hsh₁ hs₁ hflags₁ hpending hsucc (fun info hinfo => ?_) h'
  have hc := hpc info hinfo
  simp only [Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with heq | hnever
  · exact ⟨oinfo, hoinfo, hoty.trans heq.symm⟩
  · exfalso
    have h₀ := h'
    simp only [execTerminator] at h₀
    obtain ⟨w, st₁, s₁, h₁, -⟩ := runI_bind _ _ _ _ _ _ _ _ h₀
    obtain ⟨hwv, -, -⟩ := value_run _ _ _ _ _ _ _ _ h₁
    have hok := (frameViolation_none_iff _ _ _).mp ((typing_cons _ _ _ _).mp hv').1
    have htyped := hok.env op.value w oinfo hwv hoinfo
    have h2 : hasType prog st.tys (typeFuel prog) oinfo.ty w = true := htyped
    rw [hoty, hasType_never hnever] at h2
    cases h2

/-- The next action of `m` is `Return` to a caller whose session's slide it was. -/
def AtReturnSlide (m : Machine) : Prop :=
  ∃ fr caller rest block value copies, m.frames = fr :: caller :: rest ∧
    fr.body.blocks[fr.block]? = some block ∧ fr.work = [] ∧ block.statements[fr.stmt]? = none ∧
    block.terminator = .return value ∧ caller.pending = some ⟨.slide, copies⟩

/-- `step` at a `Return` that ends a slide keeps the typing half of the invariant. -/
theorem step_atReturnSlide_typing (prog : Program) (host : Host ρ σ) (m : Machine)
    (st : InterpState) (hinv : Machine.Invariant prog st m) (hat : AtReturnSlide m) (r : ρ) (s : σ)
    (m' : Machine) (st' : InterpState) (s' : σ)
    (h : runI (step prog host m) st r s = some (.ok (.ok (.inl m', st'), s'))) :
    Typing prog st' m' := by
  obtain ⟨fr, caller, rest, block, value, copies, hm, hb, hw, hs, hterm, hpending⟩ := hat
  have hv : Typing prog st { frames := fr :: caller :: rest } := by
    obtain ⟨frames⟩ := m
    simp only at hm
    subst hm
    exact typing_of_violation prog st _ hinv.1
  obtain ⟨flags, -, h'⟩ := step_at_terminator prog host m fr (caller :: rest) block hm hb hw hs
    st r s _ st' s' h
  rw [hterm] at h'
  exact execTerminator_return_slide prog host m _ caller rest value copies st r s m' st' s'
    (typing_withFlags prog st fr (caller :: rest) flags hv) hpending h'

/-- The terminator steps the composed theorems cover. -/
def AtCoveredTerminator (m : Machine) : Prop :=
  AtJump m ∨ AtReturnDefine m ∨ AtReturnSlide m ∨ AtYieldDefine m

/-- **Composed:** for a checked program and a machine with the invariant whose next action is a
    covered terminator (`Goto`, `Branch`, `MatchEnum`; `Return (some _)` into a definition;
    `Return` ending a slide; `Yield` into a definition), the machine `step` yields has the typing
    half of the invariant. -/
theorem step_atCoveredTerminator_typing (prog : Program) (hcheck : prog.check = .ok ())
    (host : Host ρ σ) (m : Machine) (st : InterpState) (hinv : Machine.Invariant prog st m)
    (hat : AtCoveredTerminator m) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (h : runI (step prog host m) st r s = some (.ok (.ok (.inl m', st'), s'))) :
    Typing prog st' m' := by
  rcases hat with hat | hat | hat | hat
  · exact step_atJump_typing prog hcheck host m st hinv hat r s m' st' s' h
  · exact step_atReturnDefine_typing prog hcheck host m st hinv hat r s m' st' s' h
  · exact step_atReturnSlide_typing prog host m st hinv hat r s m' st' s' h
  · exact step_atYieldDefine_typing prog hcheck host m st hinv hat r s m' st' s' h

end Fe.Sem.Frames
