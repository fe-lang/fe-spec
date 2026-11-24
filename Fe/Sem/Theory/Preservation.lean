import Fe.Sem.Typing
import Fe.IR.Verify

/-!
# Preservation for expressions

`evalExpr` on an expression the typing rules accept, in a frame whose values are of their types,
gives a value of the result's type, or fails with an exit.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- `x` run from interpreter state `st`, host environment `r` and host state `s`. -/
def runI {α : Type} (x : InterpM ρ σ α) (st : InterpState) (r : ρ) (s : σ) :=
  (((x.run st).run.run r).run s).run

/-- Every value the frame defines is of its type. -/
def EnvTyped (prog : Program) (cells : Array (Option Value)) (fr : Frame) : Prop :=
  ∀ (i : Nat) x (info : ValueInfo), fr.env[i]? = some (some x) → fr.body.values[i]? = some info →
    hasType prog cells (typeFuel prog cells) info.ty x = true

theorem value_run (fr : Frame) (i : ValueId) (st : InterpState) (r : ρ) (s : σ) (x : Value)
    (st' : InterpState) (s' : σ)
    (h : runI (fr.value i) st r s = some (.ok (.ok (x, st'), s'))) :
    fr.env[i]? = some (some x) ∧ st' = st ∧ s' = s := by
  unfold runI Frame.value at h
  split at h <;> simp_all [pure, StateT.pure, ExceptT.pure, ExceptT.mk, StateT.run, ExceptT.run,
    ReaderT.run, malformed, throwThe, MonadExceptOf.throw, StateT.lift, ReaderT.pure, ReaderT.bind,
    StateT.bind, ExceptT.bind, ExceptT.bindCont, bind, Option.bind]

/-- A run of `x >>= f` that succeeds is a run of `x` that succeeds, then one of `f`. -/
theorem runI_bind {α β : Type} (x : InterpM ρ σ α) (f : α → InterpM ρ σ β) (st : InterpState) (r : ρ)
    (s : σ) (b : β) (st' : InterpState) (s' : σ)
    (h : runI (x >>= f) st r s = some (.ok (.ok (b, st'), s'))) :
    ∃ a st₁ s₁, runI x st r s = some (.ok (.ok (a, st₁), s₁)) ∧
      runI (f a) st₁ r s₁ = some (.ok (.ok (b, st'), s')) := by
  unfold runI at h ⊢
  simp only [StateT.run, ExceptT.run, ReaderT.run, bind, StateT.bind, ExceptT.bind, ExceptT.mk,
    ExceptT.bindCont, ReaderT.bind, Option.bind] at h ⊢
  cases hx : x st r s with
  | none => simp [hx] at h
  | some res =>
    cases res with
    | error e => simp [hx, ExceptT.bindCont, pure] at h
    | ok p =>
      obtain ⟨e?, s₁⟩ := p
      cases e? with
      | error e => simp [hx, ExceptT.bindCont, pure, ReaderT.pure, StateT.pure, ExceptT.pure, ExceptT.mk] at h
      | ok q =>
        obtain ⟨a, st₁⟩ := q
        exact ⟨a, st₁, s₁, rfl, by simpa [hx, ExceptT.bindCont] using h⟩

/-- A run of `pure a` gives `a` and changes nothing. -/
theorem runI_pure {α : Type} (a b : α) (st st' : InterpState) (r : ρ) (s s' : σ)
    (h : runI (pure a : InterpM ρ σ α) st r s = some (.ok (.ok (b, st'), s'))) :
    b = a ∧ st' = st ∧ s' = s := by
  simp [runI, pure, StateT.pure, ExceptT.pure, ExceptT.mk, StateT.run, ExceptT.run, ReaderT.run,
    ReaderT.pure] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

theorem evalExpr_forward (prog : Program) (host : Host ρ σ) (fr : Frame) (src : Operand)
    (name : String) (func : Func) (result : ValueId) (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.forward src) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (henv : EnvTyped prog st.cells fr)
    (hrun : runI (evalExpr prog host fr (.forward src)) st r s = some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.cells (typeFuel prog st'.cells) info.ty v = true := by
  simp only [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, bind, Except.bind, pure,
    Except.pure] at hty
  -- The source is of the result's type.
  obtain ⟨srcInfo, hsrc, hsame⟩ : ∃ srcInfo, fr.body.values[src.value]? = some srcInfo ∧
      srcInfo.ty = info.ty := by
    cases hsrc : fr.body.values[src.value]? with
    | none => simp [hsrc, throw, throwThe, MonadExceptOf.throw] at hty
    | some srcInfo =>
      refine ⟨srcInfo, rfl, ?_⟩
      simp only [hsrc, checkThat, beq_iff_eq] at hty
      by_cases hne : srcInfo.ty = info.ty
      · exact hne
      · simp [hne, throw, throwThe, MonadExceptOf.throw] at hty
  simp only [evalExpr] at hrun
  obtain ⟨x, st₁, s₁, hx, hpure⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨henvx, rfl, rfl⟩ := value_run _ _ _ _ _ _ _ _ hx
  obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hpure
  cases hv
  rw [← hsame]
  exact henv _ _ _ henvx hsrc

end Fe.Sem
