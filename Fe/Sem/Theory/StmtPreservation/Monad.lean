import Fe.Sem.Theory.Preservation

/-!
# Runs of interpreter computations that succeed

Lemmas about `runI` that take a successful run of a composite computation apart, and the
computations that leave the interpreter's state (the cells) and the host's state as they are.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- A run of `x` that succeeds. -/
abbrev RunsTo {α : Type} (x : InterpM ρ σ α) (st : InterpState) (r : ρ) (s : σ) (a : α)
    (st' : InterpState) (s' : σ) : Prop :=
  runI x st r s = some (.ok (.ok (a, st'), s'))

/-- `x` changes neither the cells nor the host's state where it succeeds. -/
def Keeps {α : Type} (x : InterpM ρ σ α) : Prop :=
  ∀ st r s a st' s', RunsTo x st r s a st' s' → st' = st ∧ s' = s

theorem runI_throw {α : Type} (e : SpecError) (st : InterpState) (r : ρ) (s : σ) (a : α)
    (st' : InterpState) (s' : σ) :
    ¬ RunsTo (throwThe SpecError e : InterpM ρ σ α) st r s a st' s' := by
  simp [RunsTo, runI, throwThe, MonadExceptOf.throw, StateT.run, ExceptT.run, ReaderT.run,
    StateT.lift, ExceptT.mk, bind, StateT.bind, ExceptT.bind, ExceptT.bindCont, pure,
    ReaderT.pure, ReaderT.bind, Option.bind, ExceptT.pure, StateT.pure]

theorem runsTo_malformed {α : Type} (w : String) (st : InterpState) (r : ρ) (s : σ) (a : α)
    (st' : InterpState) (s' : σ) : ¬ RunsTo (malformed w : InterpM ρ σ α) st r s a st' s' :=
  runI_throw _ _ _ _ _ _ _

theorem runsTo_obligation {α : Type} (o : Obligation) (w : String) (st : InterpState) (r : ρ)
    (s : σ) (a : α) (st' : InterpState) (s' : σ) :
    ¬ RunsTo (obligation o w : InterpM ρ σ α) st r s a st' s' :=
  runI_throw _ _ _ _ _ _ _

theorem runsTo_unsupported {α : Type} (w : String) (st : InterpState) (r : ρ) (s : σ) (a : α)
    (st' : InterpState) (s' : σ) : ¬ RunsTo (unsupported w : InterpM ρ σ α) st r s a st' s' :=
  runI_throw _ _ _ _ _ _ _

theorem runI_expectSome {α : Type} (w : String) (o : Option α) (st : InterpState) (r : ρ) (s : σ)
    (a : α) (st' : InterpState) (s' : σ)
    (h : RunsTo (expectSome w o : InterpM ρ σ α) st r s a st' s') :
    o = some a ∧ st' = st ∧ s' = s := by
  cases o with
  | none => exact absurd h (runsTo_malformed _ _ _ _ _ _ _)
  | some b =>
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨rfl, rfl, rfl⟩

theorem runI_expect_ok {α : Type} (e : Except String α) (st : InterpState) (r : ρ) (s : σ)
    (a : α) (st' : InterpState) (s' : σ)
    (h : RunsTo (expect e : InterpM ρ σ α) st r s a st' s') :
    e = .ok a ∧ st' = st ∧ s' = s := by
  cases e with
  | error w => exact absurd h (runsTo_malformed _ _ _ _ _ _ _)
  | ok b =>
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨rfl, rfl, rfl⟩

theorem keeps_pure {α : Type} (a : α) : Keeps (pure a : InterpM ρ σ α) := by
  intro st r s b st' s' h
  obtain ⟨_, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
  exact ⟨rfl, rfl⟩

theorem keeps_bind {α β : Type} (x : InterpM ρ σ α) (f : α → InterpM ρ σ β) (hx : Keeps x)
    (hf : ∀ a, Keeps (f a)) : Keeps (x >>= f) := by
  intro st r s b st' s' h
  obtain ⟨a, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨rfl, rfl⟩ := hx _ _ _ _ _ _ h₁
  exact hf a _ _ _ _ _ _ h₂

theorem keeps_throw {α : Type} (e : SpecError) : Keeps (throwThe SpecError e : InterpM ρ σ α) :=
  fun _ _ _ _ _ _ h => absurd h (runI_throw _ _ _ _ _ _ _)

theorem keeps_malformed {α : Type} (w : String) : Keeps (malformed w : InterpM ρ σ α) :=
  keeps_throw _

theorem keeps_expectSome {α : Type} (w : String) (o : Option α) :
    Keeps (expectSome w o : InterpM ρ σ α) :=
  fun _ _ _ _ _ _ h => (runI_expectSome _ _ _ _ _ _ _ _ h).2

theorem keeps_list_foldlM {α β : Type} (f : β → α → InterpM ρ σ β) (hf : ∀ b a, Keeps (f b a)) :
    ∀ (l : List α) (init : β), Keeps (l.foldlM f init)
  | [], init => keeps_pure init
  | a :: l, init => by
    simp only [List.foldlM]
    exact keeps_bind _ _ (hf init a) fun b => keeps_list_foldlM f hf l b

theorem keeps_array_foldlM {α β : Type} (f : β → α → InterpM ρ σ β) (hf : ∀ b a, Keeps (f b a))
    (l : Array α) (init : β) : Keeps (l.foldlM f init) := by
  rw [← Array.foldlM_toList]
  exact keeps_list_foldlM f hf _ _

end Fe.Sem
