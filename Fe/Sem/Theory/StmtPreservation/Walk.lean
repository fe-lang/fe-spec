import Fe.Sem.Theory.StmtPreservation.Cells

/-!
# The place walk over a host location

`walkPlain` from a host reference along steps with no `Entry` changes no state and lands on a host
reference, with no steps left.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- `x` changes no state where it succeeds, and its result satisfies `P`. -/
def Spec {α : Type} (x : InterpM ρ σ α) (P : α → Prop) : Prop :=
  ∀ st r s a st' s', RunsTo x st r s a st' s' → st' = st ∧ s' = s ∧ P a

theorem spec_pure {α : Type} {P : α → Prop} (a : α) (h : P a) : Spec (pure a : InterpM ρ σ α) P := by
  intro st r s b st' s' hr
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hr
  exact ⟨rfl, rfl, h⟩

theorem spec_bind {α β : Type} {x : InterpM ρ σ α} {f : α → InterpM ρ σ β} {Q : α → Prop}
    {P : β → Prop} (hx : Spec x Q) (hf : ∀ a, Q a → Spec (f a) P) : Spec (x >>= f) P := by
  intro st r s b st' s' h
  obtain ⟨a, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨rfl, rfl, ha⟩ := hx _ _ _ _ _ _ h₁
  exact hf a ha _ _ _ _ _ _ h₂

theorem spec_of_keeps {α : Type} {x : InterpM ρ σ α} (h : Keeps x) : Spec x fun _ => True :=
  fun _ _ _ _ _ _ hr => ⟨(h _ _ _ _ _ _ hr).1, (h _ _ _ _ _ _ hr).2, trivial⟩

theorem spec_throw {α : Type} {P : α → Prop} (e : SpecError) :
    Spec (throwThe SpecError e : InterpM ρ σ α) P :=
  fun _ _ _ _ _ _ h => absurd h (runI_throw _ _ _ _ _ _ _)

theorem spec_malformed {α : Type} {P : α → Prop} (w : String) : Spec (malformed w : InterpM ρ σ α) P :=
  spec_throw _

theorem spec_obligation {α : Type} {P : α → Prop} (o : Obligation) (w : String) :
    Spec (obligation o w : InterpM ρ σ α) P := spec_throw _

theorem spec_unsupported {α : Type} {P : α → Prop} (w : String) :
    Spec (unsupported w : InterpM ρ σ α) P := spec_throw _

theorem spec_expectSome {α : Type} (w : String) (o : Option α) :
    Spec (expectSome w o : InterpM ρ σ α) fun _ => True :=
  spec_of_keeps (keeps_expectSome w o)

theorem spec_map {α β : Type} {x : InterpM ρ σ α} {g : α → β} {P : β → Prop}
    (hx : Spec x fun a => P (g a)) : Spec (g <$> x) P := by
  rw [map_eq_pure_bind]
  exact spec_bind hx fun a ha => spec_pure _ ha

theorem spec_array_foldlM {α β : Type} (f : β → α → InterpM ρ σ β)
    (hf : ∀ b a, Spec (f b a) fun _ => True) (l : Array α) (init : β) :
    Spec (l.foldlM f init) fun _ => True :=
  spec_of_keeps (keeps_array_foldlM f (fun b a _ _ _ _ _ _ h => ⟨(hf b a _ _ _ _ _ _ h).1,
    (hf b a _ _ _ _ _ _ h).2.1⟩) l init)

/-- The steps of a proof of `Spec x P`, at reducible transparency. -/
syntax "spec_step" : tactic
macro_rules
  | `(tactic| spec_step) => `(tactic| first
    | with_reducible exact spec_malformed _
    | with_reducible exact spec_unsupported _
    | with_reducible exact spec_obligation _ _
    | with_reducible exact spec_throw _
    | with_reducible exact spec_expectSome _ _
    | with_reducible exact spec_bind (Q := fun _ => False) (spec_malformed _) fun _ h => h.elim
    | with_reducible exact spec_bind (Q := fun _ => False) (spec_unsupported _) fun _ h => h.elim
    | with_reducible exact spec_bind (Q := fun _ => False) (spec_obligation _ _) fun _ h => h.elim
    | (with_reducible apply spec_pure)
    | (with_reducible apply spec_map)
    | (with_reducible refine spec_bind (Q := fun _ => True) ?_ fun _ _ => ?_)
    | split)

theorem spec_typeInfo (prog : Program) (ty : TypeId) :
    Spec (typeInfo prog ty : InterpM ρ σ TypeInfo) fun _ => True := spec_expectSome _ _

theorem spec_memLayout (info : TypeInfo) : Spec (memLayout info : InterpM ρ σ MemLayout) fun _ => True :=
  spec_expectSome _ _

theorem spec_value (fr : Frame) (v : ValueId) : Spec (fr.value v : InterpM ρ σ Value) fun _ => True := by
  intro st r s a st' s' h
  obtain ⟨_, rfl, rfl⟩ := value_run _ _ _ _ _ _ _ _ h
  exact ⟨rfl, rfl, trivial⟩

theorem spec_indexNat (fr : Frame) (index : Index) :
    Spec (indexNat fr index : InterpM ρ σ Nat) fun _ => True := by
  unfold indexNat
  repeat' (first | with_reducible exact spec_value _ _ | spec_step | trivial)

theorem spec_stepTy (prog : Program) (ty : TypeId) (step : Step) :
    Spec (stepTy prog ty step : InterpM ρ σ TypeId) fun _ => True := by
  unfold stepTy
  repeat' (first | with_reducible exact spec_typeInfo _ _ | spec_step | trivial)

/-- A host reference is one. -/
def Ref.isHost : Ref → Prop
  | .host .. => True
  | _ => False

theorem pinRef_isHost (prog : Program) (ty : TypeId) {r : Ref} (h : r.isHost) :
    (pinRef prog ty r).isHost := by
  cases r <;> simp_all [pinRef, Ref.isHost]

theorem spec_refStep_host (prog : Program) (fr : Frame) (space : AddressSpace) (addr : Nat)
    (lane : Option Lane) (ty : TypeId) (step : Step) :
    Spec (refStep prog fr (.host space addr lane) ty step : InterpM ρ σ (Ref × TypeId))
      fun p => p.1.isHost := by
  unfold refStep
  refine spec_bind (spec_stepTy _ _ _) fun part _ => ?_
  refine spec_bind (spec_typeInfo _ _) fun info _ => ?_
  simp only [pure_bind]
  repeat' (first
    | with_reducible exact spec_typeInfo _ _
    | with_reducible exact spec_memLayout _
    | with_reducible exact spec_indexNat _ _
    | with_reducible exact spec_array_foldlM _ (fun _ _ => by
        repeat' (first | with_reducible exact spec_typeInfo _ _ | spec_step | trivial)) _ _
    | spec_step
    | (simp only [pinRef, Ref.isHost]; done)
    | trivial)

/-- No step of `steps` is an `Entry`. -/
def NoEntry (steps : List Step) : Prop := ∀ key, Step.entry key ∉ steps

theorem spec_walkPlain_host (prog : Program) (fr : Frame) :
    ∀ (steps : List Step) (r : Ref) (ty : TypeId), NoEntry steps → r.isHost →
      Spec (walkPlain prog fr r ty steps : InterpM ρ σ (Ref × TypeId × List Step))
        fun p => p.1.isHost ∧ p.2.2 = []
  | [], r, ty, _, hr => by
    unfold walkPlain
    exact spec_pure _ ⟨hr, rfl⟩
  | step :: more, r, ty, hno, hr => by
    cases step with
    | entry key => exact absurd (List.mem_cons_self) (hno key)
    | field i | variantField v i | index index =>
      unfold walkPlain
      cases r with
      | host space addr lane =>
        refine spec_bind (spec_refStep_host _ _ _ _ _ _ _) fun p hp => ?_
        exact spec_walkPlain_host prog fr more p.1 p.2
          (fun key hk => hno key (List.mem_cons_of_mem _ hk)) hp
      | _ => exact absurd hr id

end Fe.Sem
