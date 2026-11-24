import Fe.Sem.Theory.FramePreservation.Sessions

/-!
# Preservation for `enter`

`enter` builds the frame of a call: fresh cells for the local slots and owned parameters, the
caller's places for the providers (or a fresh root object), and the inputs bound from the
arguments and effects, a value for an access materialized in a fresh cell, a snapshot view a
projection copies for its session in a fresh cell.

* The cells `enter` leaves extend the caller's (`enter_extend`): it makes cells and writes only
  into the fresh cells of input roots, which are local slots or owned parameters
  (`InputRootsFresh`, `checkWellFormed`'s rule on inputs).  So the frames below stay typed.
* The frame it returns has no violation (`enter_frameOk`), given that the arguments are of the
  parameters' types (`ArgsTyped`, what `argTypes` checks of a call item, by input), the effect
  places are references of the types the callee reads them at (`EffectsTyped`), and loads of a
  typed reference give typed values (`LoadTyped`, the codecs' law).
-/

set_option linter.unusedSimpArgs false

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- The location `enter` gives a root. -/
def enterRoot (prog : Program) (name : String) (effects : Array (Nat × Ref)) (root : RootInfo) :
    InterpM ρ σ (Option Ref) := do
  let effect := fun (provider : Nat) =>
    (expectSome s!"{name}: no effect argument for provider {provider}"
      ((effects.find? (·.1 == provider)).map (·.2)) : InterpM ρ σ Ref)
  match root.kind with
  | .localSlot _ | .paramPlace _ => some <$> (Ref.cell · []) <$> newCell none
  | .provider binding =>
    match binding.source with
    | .usesParam _ | .contractField _ => some <$> effect binding.provider
    | .rootProvider =>
      match effects.find? (·.1 == binding.provider) with
      | some (_, r) => pure (some r)
      | none => some <$> (Ref.cell · []) <$>
          newCell (some (← emptyValue prog (prog.types.size + 1) root.ty))
  | .temporary _ | .capabilityRepresentation _ => pure none

/-- `enter`'s binding of one input. -/
def enterInput (prog : Program) (host : Host ρ σ) (name : String) (args : Array Value)
    (effects : Array (Nat × Ref)) (body : Body) (fr : Frame) (input : Input) :
    InterpM ρ σ Frame := do
  let effect := fun (provider : Nat) =>
    (expectSome s!"{name}: no effect argument for provider {provider}"
      ((effects.find? (·.1 == provider)).map (·.2)) : InterpM ρ σ Ref)
  let ty ← match input.target with
    | .value v => fr.valueTy v
    | .root r => (·.ty) <$> expectSome "root" body.roots[r]?
  let v ← match input.input with
    | .param index _ sessionCopy => do
      let arg ← expectSome s!"{name}: no argument {index}" args[index]?
      match arg, sessionCopy with
      | .ref (.host .code ..), _ | .ref (.host .calldata ..), _ => pure arg
      | .ref r, true => do
        let .capability _ target := (← typeInfo prog ty).kind
          | malformed "session copy of no view"
        pure (.ref (.cell (← newCell (some (← loadRef prog host r target))) []))
      | arg, _ => pure arg
    | .effect provider => loadRef prog host (← effect provider) ty
  match input.target with
  | .value value => fr.define value (← materialize prog ty v)
  | .root root => do
    let some (some (Ref.cell cell [])) := fr.roots[root]? | malformed "input root with no cell"
    writeCell cell [] (← materialize prog ty v)
    pure fr

/-- The frame `enter` starts from, before its inputs. -/
def enterFrame (func : FuncId) (body : Body) (roots : Array (Option Ref)) : Frame :=
  { func, body, block := body.entry, stmt := 0,
    env := Array.replicate body.values.size none, roots, borrows := #[], pending := none,
    sessions := #[], flags := (body.drops.map (·.flags)).getD #[] }

theorem enter_eq (prog : Program) (host : Host ρ σ) (func : FuncId) (args : Array Value)
    (effects : Array (Nat × Ref)) :
    enter prog host func args effects = (do
      let f ← expectSome s!"no function f{func}" prog.funcs[func]?
      let .body _ _ _ _ body := f.kind | malformed s!"{f.name} has no body"
      if body.paramCount != args.size then
        malformed s!"{f.name} takes {body.paramCount} arguments, given {args.size}"
      let roots ← body.roots.mapM (enterRoot prog f.name effects)
      let fr ← (enterFrame func body roots).applyFlags (.blockStart body.entry)
      body.inputs.foldlM (enterInput prog host f.name args effects body) fr) := by
  rfl

theorem runI_throw_ne'' {α : Type} (e : SpecError) (st st' : InterpState) (r : ρ) (s s' : σ)
    (a : α) : runI (throwThe SpecError e : InterpM ρ σ α) st r s ≠ some (.ok (.ok (a, st'), s')) := by
  simp [runI, throwThe, MonadExceptOf.throw, StateT.run, ExceptT.run, ReaderT.run, StateT.lift,
    ExceptT.mk, pure, ReaderT.pure, StateT.pure, ExceptT.pure, bind, StateT.bind, ExceptT.bind,
    ExceptT.bindCont, ReaderT.bind, Option.bind, throw, liftM, monadLift, MonadLift.monadLift]

/-! ## `mapM` of a state-free step -/

theorem mapM_run_forall {α β : Type} (f : α → InterpM ρ σ β) (P : α → β → Prop)
    (hf : ∀ a st r s x st' s', runI (f a) st r s = some (.ok (.ok (x, st'), s')) →
      st' = st ∧ s' = s ∧ P a x) :
    ∀ (l : List α) (st : InterpState) (r : ρ) (s : σ) (xs : List β) (st' : InterpState) (s' : σ),
      runI (l.mapM f) st r s = some (.ok (.ok (xs, st'), s')) →
      st' = st ∧ s' = s ∧ xs.length = l.length ∧
        ∀ (i : Nat) a x, l[i]? = some a → xs[i]? = some x → P a x
  | [], st, r, s, xs, st', s', h => by
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨rfl, rfl, rfl, fun i a x ha _ => by simp at ha⟩
  | a :: l, st, r, s, xs, st', s', h => by
    rw [List.mapM_cons] at h
    obtain ⟨x, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨rfl, rfl, hx⟩ := hf _ _ _ _ _ _ _ h₁
    obtain ⟨xs', st₂, s₂, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₄
    obtain ⟨rfl, rfl, hlen, hall⟩ := mapM_run_forall f P hf l _ _ _ _ _ _ h₃
    refine ⟨rfl, rfl, by simp [hlen], ?_⟩
    rintro (_ | i) a' x' ha hx'
    · simp at ha hx'; subst ha; subst hx'; exact hx
    · simp at ha hx'; exact hall i a' x' ha hx'

/-! ## The root object -/

theorem typeInfo_run' (prog : Program) (ty : TypeId) (st : InterpState) (r : ρ) (s : σ)
    (info : TypeInfo) (st' : InterpState) (s' : σ)
    (h : runI (typeInfo prog ty) st r s = some (.ok (.ok (info, st'), s'))) :
    prog.types[ty]? = some info ∧ st' = st ∧ s' = s :=
  runI_expectSome _ _ _ _ _ _ _ _ h

/-- A value of a type that holds no data is of its type, in any store. -/
theorem emptyValue_typed (prog : Program) : ∀ (n : Nat) (ty : TypeId) (st : InterpState) (r : ρ)
    (s : σ) (v : Value) (st' : InterpState) (s' : σ),
    runI (emptyValue prog n ty) st r s = some (.ok (.ok (v, st'), s')) →
    st' = st ∧ s' = s ∧ ∀ cells, hasType prog cells (n + 1) ty v = true := by
  intro n
  induction n with
  | zero =>
    intro ty st r s v st' s' h
    unfold emptyValue at h
    obtain ⟨info, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨hty, rfl, rfl⟩ := typeInfo_run' _ _ _ _ _ _ _ _ h₁
    split at h₂
    · obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
      refine ⟨rfl, rfl, fun cells => ?_⟩
      obtain ⟨_, kind, _⟩ := info
      simp_all [hasType]
    all_goals first
      | exact absurd h₂ (runI_malformed_ne _ _ _ _ _ _ _)
      | exact absurd h₂ (runI_throw_ne'' _ _ _ _ _ _ _)
  | succ n ih =>
    intro ty st r s v st' s' h
    unfold emptyValue at h
    obtain ⟨info, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨hty, rfl, rfl⟩ := typeInfo_run' _ _ _ _ _ _ _ _ h₁
    split at h₂
    · obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
      refine ⟨rfl, rfl, fun cells => ?_⟩
      obtain ⟨_, kind, _⟩ := info
      simp_all [hasType]
    · rename_i fields hk
      simp only at h₂
      rw [map_eq_pure_bind] at h₂
      obtain ⟨xs, st₂, s₂, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
      obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₄
      rw [Array.mapM_eq_mapM_toList, map_eq_pure_bind] at h₃
      obtain ⟨xl, st₃, s₃, h₅, h₆⟩ := runI_bind _ _ _ _ _ _ _ _ h₃
      obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₆
      obtain ⟨rfl, rfl, hlen, hall⟩ := mapM_run_forall _
        (fun t x => ∀ cells, hasType prog cells (n + 1) t x = true)
        (fun a st r s x st' s' h => ih a st r s x st' s' h) _ _ _ _ _ _ _ h₅
      refine ⟨rfl, rfl, fun cells => ?_⟩
      obtain ⟨_, kind, _⟩ := info
      simp only at hk; subst hk
      simp only [hasType, hty, Bool.and_eq_true, beq_iff_eq, List.size_toArray]
      refine ⟨by simp [hlen], ?_⟩
      rw [Array.all_eq_true]
      intro i hi
      simp only [Array.size_zip, List.size_toArray] at hi
      simp only [Array.getElem_zip, List.getElem_toArray]
      exact hall i _ _ (by simp) (by simp) cells
    · rename_i fields hk
      simp only at h₂
      rw [map_eq_pure_bind] at h₂
      obtain ⟨xs, st₂, s₂, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
      obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₄
      rw [Array.mapM_eq_mapM_toList, map_eq_pure_bind] at h₃
      obtain ⟨xl, st₃, s₃, h₅, h₆⟩ := runI_bind _ _ _ _ _ _ _ _ h₃
      obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₆
      obtain ⟨rfl, rfl, hlen, hall⟩ := mapM_run_forall _
        (fun t x => ∀ cells, hasType prog cells (n + 1) t x = true)
        (fun a st r s x st' s' h => ih a st r s x st' s' h) _ _ _ _ _ _ _ h₅
      refine ⟨rfl, rfl, fun cells => ?_⟩
      obtain ⟨_, kind, _⟩ := info
      simp only at hk; subst hk
      simp only [hasType, hty, Bool.and_eq_true, beq_iff_eq, List.size_toArray]
      refine ⟨by simp [hlen], ?_⟩
      rw [Array.all_eq_true]
      intro i hi
      simp only [Array.size_zip, List.size_toArray] at hi
      simp only [Array.getElem_zip, List.getElem_toArray]
      exact hall i _ _ (by simp) (by simp) cells
    · rename_i fields hk
      simp only at h₂
      rw [map_eq_pure_bind] at h₂
      obtain ⟨xs, st₂, s₂, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
      obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₄
      rw [Array.mapM_eq_mapM_toList, map_eq_pure_bind] at h₃
      obtain ⟨xl, st₃, s₃, h₅, h₆⟩ := runI_bind _ _ _ _ _ _ _ _ h₃
      obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₆
      obtain ⟨rfl, rfl, hlen, hall⟩ := mapM_run_forall _
        (fun (t : FieldInfo) x => ∀ cells, hasType prog cells (n + 1) t.ty x = true)
        (fun a st r s x st' s' h => ih a.ty st r s x st' s' h) _ _ _ _ _ _ _ h₅
      refine ⟨rfl, rfl, fun cells => ?_⟩
      obtain ⟨_, kind, _⟩ := info
      simp only at hk; subst hk
      simp only [hasType, hty, Bool.and_eq_true, beq_iff_eq, List.size_toArray]
      refine ⟨by simp [hlen], ?_⟩
      rw [Array.all_eq_true]
      intro i hi
      simp only [Array.size_zip, List.size_toArray] at hi
      simp only [Array.getElem_zip, List.getElem_toArray]
      exact hall i _ _ (by simp) (by simp) cells
    · exact absurd h₂ (runI_throw_ne'' _ _ _ _ _ _ _)

end Fe.Sem
