import Fe.Sem.Theory.FramePreservation.Jump

/-!
# Preservation for the control-flow terminators

`Goto`, `Branch` and `MatchEnum` jump within the frame: the machine after them has no violation
if the one before had none and the successors' arguments are of their parameters' types
(`execTerminator_goto`, `execTerminator_branch`, `execTerminator_matchEnum`).  The tag a
`MatchEnum` reads, of a value or through a reference, leaves the cells as they were
(`enumTag_keepsCells`).  `Fail` and `Unreachable` yield no machine
(`execTerminator_fail`, `execTerminator_unreachable`).

`KeepsCells x`: a successful run of `x` leaves the cells as they were (the host's state may
change).
-/

set_option linter.unusedSimpArgs false

namespace Fe.Sem.Frames

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- A successful run of `x` leaves the interpreter's state as it was. -/
def KeepsCells {α : Type} (x : InterpM ρ σ α) : Prop :=
  ∀ (st : InterpState) (r : ρ) (s : σ) (a : α) (st' : InterpState) (s' : σ),
    runI x st r s = some (.ok (.ok (a, st'), s')) → st' = st

namespace KeepsCells

theorem of_stateFree {α : Type} {x : InterpM ρ σ α} (h : StateFree x) : KeepsCells x :=
  fun st r s a st' s' hr => (h st r s a st' s' hr).1

theorem bind' {α β : Type} {x : InterpM ρ σ α} {f : α → InterpM ρ σ β} (hx : KeepsCells x)
    (hf : ∀ a, KeepsCells (f a)) : KeepsCells (x >>= f) := by
  intro st r s b st' s' h
  obtain ⟨a, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain rfl := hx _ _ _ _ _ _ h₁
  exact hf a _ _ _ _ _ _ h₂

theorem pure' {α : Type} (a : α) : KeepsCells (pure a : InterpM ρ σ α) :=
  of_stateFree (StateFree.pure' a)

theorem throw' {α : Type} (e : SpecError) : KeepsCells (throwThe SpecError e : InterpM ρ σ α) :=
  of_stateFree (StateFree.throw' e)

theorem liftHost' {α : Type} (m : Fe.M ρ σ α) : KeepsCells (liftHost m : InterpM ρ σ α) := by
  intro st r s a st' s' h
  simp [runI, liftHost, MonadHost.liftHost, StateT.run, ExceptT.run, ReaderT.run, ExceptT.mk] at h
  rw [map_eq_pure_bind] at h
  simp only [bind, ReaderT.bind, StateT.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure,
    ReaderT.pure, StateT.pure, ExceptT.pure, Option.bind] at h
  revert h
  cases hm : m r s with
  | none => simp [Bind.bind, Option.bind]
  | some res =>
    cases res with
    | error e => simp [Bind.bind, Option.bind, Pure.pure, ExceptT.bindCont]
    | ok p =>
      simp [Bind.bind, Option.bind, Pure.pure, ExceptT.bindCont]
      intro _ h1 _; exact h1.symm

theorem getThe' : KeepsCells (getThe InterpState : InterpM ρ σ InterpState) := by
  intro st r s a st' s' h
  simp [runI, getThe, MonadStateOf.get, StateT.get, StateT.run, ExceptT.run, ReaderT.run, pure,
    ExceptT.pure, ExceptT.mk, ReaderT.pure, StateT.pure] at h
  exact h.1.2.symm

theorem readCell' (id : Nat) (path : List CellStep) :
    KeepsCells (readCell id path : InterpM ρ σ Value) := by
  unfold readCell
  refine bind' getThe' fun st => ?_
  split
  · split
    · exact pure' _
    · split <;> exact throw' _
  · exact throw' _
  · exact throw' _

theorem tag' (v : Value) : KeepsCells (v.tag : InterpM ρ σ Nat) := by
  unfold Value.tag; split
  · exact pure' _
  · exact throw' _

theorem stateRead' (host : Host ρ σ) (space : AddressSpace) (slot : Nat) :
    KeepsCells (stateRead host space slot) := by
  unfold stateRead; split
  · exact liftHost' _
  · exact liftHost' _
  · exact throw' _

theorem bytesRead' (host : Host ρ σ) (space : AddressSpace) (addr len : Nat) :
    KeepsCells (bytesRead host space addr len) := by
  unfold bytesRead; split
  · exact liftHost' _
  · exact liftHost' _
  · exact liftHost' _
  · exact throw' _

end KeepsCells

/-- Close a goal `KeepsCells x` through the binds and matches of `x`. -/
macro "keeps_cells" : tactic => `(tactic| repeat' (first
  | exact KeepsCells.pure' _ | exact KeepsCells.throw' _ | exact KeepsCells.liftHost' _
  | exact KeepsCells.of_stateFree (StateFree.expectSome' _ _)
  | exact KeepsCells.of_stateFree (StateFree.value' _ _)
  | exact KeepsCells.readCell' _ _ | exact KeepsCells.tag' _
  | exact KeepsCells.stateRead' _ _ _ | exact KeepsCells.bytesRead' _ _ _ _
  | refine KeepsCells.bind' ?_ fun _ => ?_
  | (simp only []; split)
  | split))

theorem loadEnumTag_keepsCells (prog : Program) (host : Host ρ σ) (r : Ref) (ty : TypeId) :
    KeepsCells (loadEnumTag prog host r ty) := by
  unfold loadEnumTag typeInfo memLayout
  keeps_cells

theorem enumTag_keepsCells (prog : Program) (host : Host ρ σ) (fr : Frame) (o : Operand) :
    KeepsCells (enumTag prog host fr o) := by
  unfold enumTag
  refine KeepsCells.bind' (.of_stateFree (StateFree.value' _ _)) fun v => ?_
  refine KeepsCells.bind' (.of_stateFree ?_) fun ty => ?_
  · unfold Frame.valueTy
    exact StateFree.map' _ (StateFree.expectSome' _ _)
  refine KeepsCells.bind' (.of_stateFree (StateFree.expectSome' _ _)) fun info => ?_
  split
  · exact loadEnumTag_keepsCells _ _ _ _
  · exact KeepsCells.tag' _

/-- An exit of the host is no success. -/
theorem runI_liftHost_fail_ne {α : Type} (f : Exit σ) (st st' : InterpState) (r : ρ) (s s' : σ)
    (a : α) : runI (liftHost (Fe.M.fail f) : InterpM ρ σ α) st r s ≠ some (.ok (.ok (a, st'), s')) := by
  simp [runI, liftHost, MonadHost.liftHost, StateT.run, ExceptT.run, ReaderT.run, ExceptT.mk,
    Fe.M.fail, throw, throwThe, MonadExceptOf.throw, map_eq_pure_bind, bind, ReaderT.bind,
    StateT.bind, ExceptT.bind, ExceptT.bindCont, pure, ReaderT.pure, StateT.pure, ExceptT.pure,
    Option.bind, StateT.lift, ExceptT.lift, liftM, monadLift, MonadLift.monadLift,
    MonadExcept.throw]

theorem runI_throw_ne'_ {α : Type} (e : SpecError) (st st' : InterpState) (r : ρ) (s s' : σ)
    (a : α) : runI (throwThe SpecError e : InterpM ρ σ α) st r s ≠ some (.ok (.ok (a, st'), s')) :=
  fun h => by
    obtain ⟨-, -⟩ := StateFree.throw' (ρ := ρ) (σ := σ) (α := α) e _ _ _ _ _ _ h
    simp [runI, throwThe, MonadExceptOf.throw, StateT.run, ExceptT.run, ReaderT.run, StateT.lift,
      ExceptT.mk, pure, ReaderT.pure, StateT.pure, ExceptT.pure, bind, StateT.bind, ExceptT.bind,
      ExceptT.bindCont, ReaderT.bind, Option.bind, throw, liftM, monadLift, MonadLift.monadLift] at h

theorem runI_malformed_ne {α : Type} (w : String) (st st' : InterpState) (r : ρ) (s s' : σ)
    (a : α) : runI (malformed w : InterpM ρ σ α) st r s ≠ some (.ok (.ok (a, st'), s')) := by
  intro h
  simp [runI, malformed, throwThe, MonadExceptOf.throw, StateT.run, ExceptT.run, ReaderT.run,
    StateT.lift, ExceptT.mk, pure, ReaderT.pure, StateT.pure, ExceptT.pure, bind, StateT.bind,
    ExceptT.bind, ExceptT.bindCont, ReaderT.bind, Option.bind, throw, liftM, monadLift,
    MonadLift.monadLift] at h

theorem runI_expectSome {α : Type} (w : String) (o : Option α) (st st' : InterpState) (r : ρ)
    (s s' : σ) (a : α) (h : runI (expectSome w o : InterpM ρ σ α) st r s = some (.ok (.ok (a, st'), s'))) :
    o = some a ∧ st' = st ∧ s' = s := by
  cases o with
  | none => exact absurd h (runI_malformed_ne _ _ _ _ _ _ _)
  | some b =>
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨rfl, rfl, rfl⟩

/-- A frame without a violation on a stack without one. -/
theorem violation_of_frameOk {prog : Program} {cells : InterpState} {fr : Frame}
    {rest : List Frame} (hfr : FrameOk prog cells 1023 fr)
    (hrest : Typing prog cells { frames := rest }) :
    Typing prog cells { frames := fr :: rest } :=
  (typing_cons _ _ _ _).mpr ⟨(frameViolation_succ_none_iff _ _ _ _).mpr hfr, hrest⟩

/-- The machine after a jump of the innermost frame. -/
theorem jump_violation (prog : Program) (fr : Frame) (rest : List Frame) (target : Successor)
    (st : InterpState) (r : ρ) (s : σ) (fr' : Frame) (st' : InterpState) (s' : σ)
    (hv : Typing prog st { frames := fr :: rest })
    (hsucc : SuccessorTyped fr.body target)
    (h : runI (jump fr target) st r s = some (.ok (.ok (fr', st'), s'))) :
    Typing prog st' { frames := fr' :: rest } := by
  obtain ⟨hfr, hrest⟩ := (typing_cons _ _ _ _).mp hv
  rw [show (1024 : Nat) = 1023 + 1 from rfl, frameViolation_succ_none_iff] at hfr
  obtain ⟨hok, -, -, -, -, -, -, rfl, -⟩ := jump_frameOk prog _ fr target st r s fr' st' s' st hfr hsucc h
  exact violation_of_frameOk hok hrest

theorem execTerminator_goto (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (target : Successor) (st : InterpState) (r : ρ) (s : σ) (m' : Machine)
    (st' : InterpState) (s' : σ)
    (hv : Typing prog st { frames := fr :: rest })
    (hsucc : SuccessorTyped fr.body target)
    (h : runI (execTerminator prog host m fr rest (.goto target)) st r s =
      some (.ok (.ok (.inl m', st'), s'))) :
    Typing prog st' m' := by
  simp only [execTerminator] at h
  obtain ⟨fr', st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨he, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
  cases he
  exact jump_violation prog fr rest target _ r _ fr' _ _ hv hsucc h₁

theorem execTerminator_branch (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (cond : Operand) (t e : Successor) (st : InterpState) (r : ρ) (s : σ)
    (m' : Machine) (st' : InterpState) (s' : σ)
    (hv : Typing prog st { frames := fr :: rest })
    (ht : SuccessorTyped fr.body t) (he : SuccessorTyped fr.body e)
    (h : runI (execTerminator prog host m fr rest (.branch cond t e)) st r s =
      some (.ok (.ok (.inl m', st'), s'))) :
    Typing prog st' m' := by
  simp only [execTerminator] at h
  obtain ⟨c, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨-, rfl, rfl⟩ := value_run _ _ _ _ _ _ _ _ h₁
  split at h₂
  · obtain ⟨fr', st₂, s₂, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
    obtain ⟨heq, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₄
    cases heq
    rename_i b
    exact jump_violation prog fr rest _ _ r _ fr' _ _ hv (by cases b <;> assumption) h₃
  · exact absurd h₂ (runI_malformed_ne _ _ _ _ _ _ _)

theorem execTerminator_matchEnum (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (value : Operand) (enumTy : TypeId) (cases : Array MatchCase)
    (dflt : Option Successor) (st : InterpState) (r : ρ) (s : σ) (m' : Machine)
    (st' : InterpState) (s' : σ)
    (hv : Typing prog st { frames := fr :: rest })
    (hcases : ∀ c ∈ cases, SuccessorTyped fr.body c.target)
    (hdefault : ∀ d, dflt = some d → SuccessorTyped fr.body d)
    (h : runI (execTerminator prog host m fr rest (.matchEnum value enumTy cases dflt)) st r s =
      some (.ok (.ok (.inl m', st'), s'))) :
    Typing prog st' m' := by
  simp only [execTerminator] at h
  obtain ⟨tag, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain rfl := enumTag_keepsCells prog host fr value _ _ _ _ _ _ h₁
  split at h₂
  rotate_left
  · exact absurd h₂ (runI_throw_ne'_ _ _ _ _ _ _ _)
  rename_i target ht
  obtain ⟨fr', st₃, s₃, h₅, h₆⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨heq, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₆
  cases heq
  refine jump_violation prog fr rest target _ r _ fr' _ _ hv ?_ h₅
  cases hf : cases.find? (·.variant == tag) with
  | some c =>
    rw [hf] at ht
    simp only [Option.map_some, Option.orElse_eq_orElse, Option.orElse_some, Option.some.injEq] at ht
    subst ht
    exact hcases c (Array.mem_of_find?_eq_some hf)
  | none =>
    rw [hf] at ht
    simp only [Option.map_none, Option.orElse_eq_orElse, Option.orElse_none] at ht
    exact hdefault _ ht

/-- `Fail` ends the run with a revert or a panic: it yields no machine. -/
theorem execTerminator_fail (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (reason : FailReason) (st : InterpState) (r : ρ) (s : σ)
    (x : Machine ⊕ Value) (st' : InterpState) (s' : σ) :
    runI (execTerminator prog host m fr rest (.fail reason)) st r s ≠
      some (.ok (.ok (x, st'), s')) := by
  obtain ⟨msg⟩ := reason
  cases msg <;> simp only [execTerminator] <;> exact runI_liftHost_fail_ne _ _ _ _ _ _ _

/-- `Unreachable` is the specification giving up: it yields no machine. -/
theorem execTerminator_unreachable (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (st : InterpState) (r : ρ) (s : σ) (x : Machine ⊕ Value)
    (st' : InterpState) (s' : σ) :
    runI (execTerminator prog host m fr rest .unreachable) st r s ≠
      some (.ok (.ok (x, st'), s')) := by
  simp only [execTerminator]
  exact runI_throw_ne'_ _ _ _ _ _ _ _

end Fe.Sem.Frames
