import Fe.Sem.Theory.StmtPreservation.CellStore

/-!
# Walks from a cell

A place walk (`walkPlain`) from a reference into a cell stays in the cell, and the type it ends
at is the one the cell's type has at the path it ends at (`cellPathTy`): a reference into a cell
of the type the walk starts from (`refHasType`) gives one of the type it ends at.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- The cell step a place step becomes in a cell. -/
def StepCell : Step → CellStep → Prop
  | .field i, cs => cs = .field i
  | .variantField v i, cs => cs = .variant v i
  | .index _, cs => ∃ n, cs = .index n
  | .entry _, _ => False

/-- The type one cell step reaches from `ty`. -/
def cellStepTy (prog : Program) (ty : TypeId) (step : CellStep) : Option TypeId := do
  let info ← prog.types[ty]?
  match info.kind, step with
  | .tuple fields, .field i | .closure fields, .field i => fields[i]?
  | .struct fields, .field i => (·.ty) <$> fields[i]?
  | .array elem _, .index _ => some elem
  | .enum variants, .variant v i => variants[v]? >>= (·.fields[i]?)
  | _, _ => none

theorem cellPathTy_cons (prog : Program) (ty : TypeId) (step : CellStep) (rest : List CellStep) :
    cellPathTy prog ty (step :: rest) =
      (cellStepTy prog ty step).bind fun t => cellPathTy prog t rest := by
  simp only [cellPathTy, cellStepTy, bind, Option.bind]
  cases prog.types[ty]? with
  | none => rfl
  | some info =>
    simp only
    split <;> rename_i heq <;> simp only [heq] <;> rfl

theorem cellPathTy_append (prog : Program) (p q : List CellStep) :
    ∀ ty : TypeId,
      cellPathTy prog ty (p ++ q) = (cellPathTy prog ty p).bind fun t => cellPathTy prog t q := by
  induction p with
  | nil => intro ty; simp [cellPathTy]
  | cons step p ih =>
    intro ty
    rw [List.cons_append, cellPathTy_cons, cellPathTy_cons, Option.bind_assoc]
    simp only [ih]

/-- The type `stepTy` gives is the one a cell's type has one step on. -/
theorem stepTy_cell (prog : Program) (ty : TypeId) (step : Step) (st : InterpState) (r : ρ)
    (s : σ) (part : TypeId) (st' : InterpState) (s' : σ)
    (h : RunsTo (stepTy prog ty step : InterpM ρ σ TypeId) st r s part st' s') :
    st' = st ∧ s' = s ∧ ∀ cs, StepCell step cs → cellStepTy prog ty cs = some part := by
  unfold stepTy at h
  obtain ⟨info, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨hty, rfl, rfl⟩ := typeInfo_run h₁
  obtain ⟨iname, kind, _⟩ := info
  cases step with
  | entry key =>
    cases kind <;> exact absurd h₂ (runI_unsupported _ _ _ _ _ _ _)
  | field i =>
    cases kind
    case tuple fs | closure fs =>
      obtain ⟨hx, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₂
      exact ⟨rfl, rfl, fun cs hcs => by subst hcs; simp [cellStepTy, hty, hx]⟩
    case struct fs =>
      dsimp only at h₂
      rw [map_eq_pure_bind] at h₂
      obtain ⟨fi, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
      obtain ⟨hx, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₂
      obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₃
      exact ⟨rfl, rfl, fun cs hcs => by subst hcs; simp [cellStepTy, hty, hx]⟩
    all_goals exact absurd h₂ (runI_malformed _ _ _ _ _ _ _)
  | variantField v i =>
    cases kind
    case enum vs =>
      obtain ⟨variant, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
      obtain ⟨hv, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₂
      obtain ⟨hx, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₃
      exact ⟨rfl, rfl, fun cs hcs => by subst hcs; simp [cellStepTy, hty, hv, hx]⟩
    all_goals exact absurd h₂ (runI_malformed _ _ _ _ _ _ _)
  | index ix =>
    cases kind
    case array elem len =>
      obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
      exact ⟨rfl, rfl, fun cs ⟨n, hcs⟩ => by subst hcs; simp [cellStepTy, hty]⟩
    all_goals exact absurd h₂ (runI_malformed _ _ _ _ _ _ _)

/-- The cell steps place steps become, step by step. -/
def StepsCell : List Step → List CellStep → Prop
  | [], [] => True
  | step :: steps, cs :: css => StepCell step cs ∧ StepsCell steps css
  | _, _ => False

/-- A step of a place from a cell reference stays in the cell, one cell step on. -/
theorem spec_refStep_cell (prog : Program) (fr : Frame) (id : Nat) (path : List CellStep)
    (ty : TypeId) (step : Step) :
    Spec (refStep prog fr (.cell id path) ty step : InterpM ρ σ (Ref × TypeId)) fun p =>
      ∃ cs, StepCell step cs ∧ p.1 = .cell id (path ++ [cs]) ∧ cellStepTy prog ty cs = some p.2 := by
  intro st r s p st' s' h
  unfold refStep at h
  obtain ⟨part, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨rfl, rfl, hpart⟩ := stepTy_cell _ _ _ _ _ _ _ _ _ h₁
  obtain ⟨info, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨-, rfl, rfl⟩ := typeInfo_run h₂
  dsimp only at h₃
  cases step with
  | field i =>
    simp only [pure_bind] at h₃
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₃
    exact ⟨rfl, rfl, _, rfl, rfl, hpart _ rfl⟩
  | variantField v i =>
    simp only [pure_bind] at h₃
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₃
    exact ⟨rfl, rfl, _, rfl, rfl, hpart _ rfl⟩
  | index ix =>
    simp only [map_eq_pure_bind, bind_assoc, pure_bind] at h₃
    obtain ⟨n, st₅, s₅, h₅, h₆⟩ := runI_bind _ _ _ _ _ _ _ _ h₃
    obtain ⟨rfl, rfl, -⟩ := spec_indexNat _ _ _ _ _ _ _ _ h₅
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₆
    exact ⟨rfl, rfl, _, ⟨n, rfl⟩, rfl, hpart _ ⟨n, rfl⟩⟩
  | entry key =>
    obtain ⟨cs, st₄, s₄, h₃, -⟩ := runI_bind _ _ _ _ _ _ _ _ h₃
    exact absurd h₃ (runI_unsupported _ _ _ _ _ _ _)

/-- A walk from a cell reference with no `Entry` stays in the cell, along cell steps that the
    walk's steps become, at the type the cell's type has there. -/
theorem spec_walkPlain_cell (prog : Program) (fr : Frame) (id : Nat) :
    ∀ (steps : List Step) (path : List CellStep) (ty : TypeId), NoEntry steps →
      Spec (walkPlain prog fr (.cell id path) ty steps : InterpM ρ σ (Ref × TypeId × List Step))
        fun p => p.2.2 = [] ∧ ∃ css, StepsCell steps css ∧
          p.1 = .cell id (path ++ css) ∧ cellPathTy prog ty css = some p.2.1
  | [], path, ty, _ => by
    unfold walkPlain
    exact spec_pure _ ⟨rfl, [], trivial, by simp, rfl⟩
  | step :: more, path, ty, hno => by
    cases step with
    | entry key => exact absurd (List.mem_cons_self) (hno key)
    | field i | variantField v i | index index =>
      unfold walkPlain
      refine spec_bind (spec_refStep_cell _ _ _ _ _ _) fun p hp => ?_
      obtain ⟨cs, hcs, hp1, hty⟩ := hp
      obtain ⟨r₁, ty₁⟩ := p
      simp only at hp1 hty
      subst hp1
      intro st r s q st' s' h
      obtain ⟨rfl, rfl, hq, css, hcss, hr, hpath⟩ := spec_walkPlain_cell prog fr id more
        (path ++ [cs]) ty₁ (fun key hk => hno key (List.mem_cons_of_mem _ hk)) _ _ _ _ _ _ h
      refine ⟨rfl, rfl, hq, cs :: css, ⟨hcs, hcss⟩, by simp [hr], ?_⟩
      rw [cellPathTy_cons, hty]
      exact hpath

end Fe.Sem
