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

/-! ## The roots -/

/-- The location `enter` gave `root`: a fresh cell between `lo` and `hi` holding nothing (a
    local slot, an owned parameter), the caller's effect argument for its provider, a fresh cell
    holding the root object, or none (a temporary, a capability representation). -/
def RootRel (prog : Program) (effects : Array (Nat × Ref)) (lo : Nat) (cells : Array (Option Value))
    (root : RootInfo) (res : Option Ref) : Prop :=
  match root.kind with
  | .localSlot _ | .paramPlace _ =>
    ∃ c, res = some (.cell c []) ∧ lo ≤ c ∧ cells[c]? = some none
  | .provider b =>
    (∃ p, effects.find? (·.1 == b.provider) = some p ∧ res = some p.2) ∨
    (∃ c v, res = some (.cell c []) ∧ lo ≤ c ∧ cells[c]? = some (some v) ∧
      ∀ cs, hasType prog cs (prog.types.size + 2) root.ty v = true)
  | .temporary _ | .capabilityRepresentation _ => res = none

theorem RootRel.mono {prog : Program} {effects : Array (Nat × Ref)} {lo lo' : Nat}
    {cells cells' : Array (Option Value)} {root : RootInfo} {res : Option Ref}
    (h : RootRel prog effects lo cells root res) (hlo : lo' ≤ lo) (hc : CellsExtend cells cells') :
    RootRel prog effects lo' cells' root res := by
  rcases hk : root.kind with _ | _ | b | _ | _ <;> simp only [RootRel, hk] at h ⊢
  · obtain ⟨c, h1, h2, h3⟩ := h
    exact ⟨c, h1, by omega, hc _ _ h3⟩
  · obtain ⟨c, h1, h2, h3⟩ := h
    exact ⟨c, h1, by omega, hc _ _ h3⟩
  · rcases h with h | ⟨c, v, h1, h2, h3, h4⟩
    · exact Or.inl h
    · exact Or.inr ⟨c, v, h1, by omega, hc _ _ h3, h4⟩
  · exact h
  · exact h

/-- The effect arguments name cells below `lo`. -/
def EffectsBelow (effects : Array (Nat × Ref)) (lo : Nat) : Prop :=
  ∀ p ∈ effects, ∀ c path, p.2 = .cell c path → c < lo

/-- A cell `RootRel` gives at or above `lo`, the effect arguments naming cells below it, is a
    fresh one. -/
theorem rootRel_cell_ge {prog : Program} {effects : Array (Nat × Ref)} {lo : Nat}
    {cells : Array (Option Value)} {root : RootInfo} {res : Option Ref} {c : Nat}
    (h : RootRel prog effects lo cells root res) (heff : EffectsBelow effects lo)
    (hres : res = some (.cell c [])) (hc : lo ≤ c) :
    (∃ o, cells[c]? = some o) ∧ ∀ p, effects.find? (·.1 == p) = some (p, .cell c []) → False := by
  have hnot : ∀ p, effects.find? (·.1 == p) = some (p, .cell c []) → False := fun p hp => by
    have := heff _ (Array.mem_of_find?_eq_some hp) c [] rfl
    omega
  refine ⟨?_, hnot⟩
  rcases hk : root.kind with _ | _ | b | _ | _ <;> simp only [RootRel, hk] at h
  · obtain ⟨c', h1, -, h3⟩ := h
    rw [hres] at h1; cases h1; exact ⟨_, h3⟩
  · obtain ⟨c', h1, -, h3⟩ := h
    rw [hres] at h1; cases h1; exact ⟨_, h3⟩
  · rcases h with ⟨p, hp, h1⟩ | ⟨c', v, h1, -, h3, -⟩
    · rw [hres] at h1
      have := heff p (Array.mem_of_find?_eq_some hp) c [] (Option.some.inj h1).symm
      omega
    · rw [hres] at h1; cases h1; exact ⟨_, h3⟩
  · rw [hres] at h; cases h
  · rw [hres] at h; cases h

theorem runI_map {α β : Type} (f : α → β) (x : InterpM ρ σ α) (st : InterpState) (r : ρ) (s : σ)
    (b : β) (st' : InterpState) (s' : σ)
    (h : runI (f <$> x) st r s = some (.ok (.ok (b, st'), s'))) :
    ∃ a, runI x st r s = some (.ok (.ok (a, st'), s')) ∧ b = f a := by
  rw [map_eq_pure_bind] at h
  obtain ⟨a, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
  exact ⟨a, h₁, rfl⟩

/-- A fresh cell holding `x`. -/
theorem newCell_cell_run (x : Option Value) (st : InterpState) (r : ρ) (s : σ) (res : Option Ref)
    (st' : InterpState) (s' : σ)
    (h : runI (some <$> (Ref.cell · []) <$> newCell x) st r s = some (.ok (.ok (res, st'), s'))) :
    res = some (.cell st.cells.size []) ∧ st'.cells = st.cells.push x ∧ s' = s := by
  obtain ⟨ref, h₁, rfl⟩ := runI_map _ _ _ _ _ _ _ _ h
  obtain ⟨c, h₂, rfl⟩ := runI_map _ _ _ _ _ _ _ _ h₁
  obtain ⟨rfl, h₃, rfl⟩ := newCell_run _ _ _ _ _ _ _ h₂
  exact ⟨rfl, h₃, rfl⟩

theorem push_getElem?_size (cells : Array (Option Value)) (x : Option Value) :
    (cells.push x)[cells.size]? = some x := by simp

/-- One root. -/
theorem enterRoot_run (prog : Program) (name : String) (effects : Array (Nat × Ref))
    (root : RootInfo) (st : InterpState) (r : ρ) (s : σ) (res : Option Ref) (st' : InterpState)
    (s' : σ) (h : runI (enterRoot prog name effects root) st r s = some (.ok (.ok (res, st'), s'))) :
    RootRel prog effects st.cells.size st'.cells root res ∧
      (st'.cells = st.cells ∨ (∃ x, st'.cells = st.cells.push x ∧ res = some (.cell st.cells.size []))) ∧
      s' = s := by
  unfold enterRoot at h
  simp only at h
  rcases hk : root.kind with name' | param | b | v | v <;> simp only [hk] at h
  · obtain ⟨rfl, h₁, rfl⟩ := newCell_cell_run _ _ _ _ _ _ _ h
    refine ⟨?_, Or.inr ⟨_, h₁, rfl⟩, rfl⟩
    simp only [RootRel, hk]
    exact ⟨_, rfl, Nat.le_refl _, by rw [h₁]; simp⟩
  · obtain ⟨rfl, h₁, rfl⟩ := newCell_cell_run _ _ _ _ _ _ _ h
    refine ⟨?_, Or.inr ⟨_, h₁, rfl⟩, rfl⟩
    simp only [RootRel, hk]
    exact ⟨_, rfl, Nat.le_refl _, by rw [h₁]; simp⟩
  · simp only [RootRel, hk]
    split at h
    ·
      obtain ⟨ref, h₁, rfl⟩ := runI_map _ _ _ _ _ _ _ _ h
      obtain ⟨hf, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₁
      refine ⟨Or.inl ?_, Or.inl rfl, rfl⟩
      cases hp : effects.find? (·.1 == b.provider) with
      | none => simp [hp] at hf
      | some p => simp [hp] at hf; exact ⟨p, rfl, by rw [hf]⟩
    ·
      obtain ⟨ref, h₁, rfl⟩ := runI_map _ _ _ _ _ _ _ _ h
      obtain ⟨hf, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₁
      refine ⟨Or.inl ?_, Or.inl rfl, rfl⟩
      cases hp : effects.find? (·.1 == b.provider) with
      | none => simp [hp] at hf
      | some p => simp [hp] at hf; exact ⟨p, rfl, by rw [hf]⟩
    · split at h
      · obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
        rename_i fst r' hp
        exact ⟨Or.inl ⟨(fst, r'), hp, rfl⟩, Or.inl rfl, rfl⟩
      · obtain ⟨v, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
        obtain ⟨rfl, rfl, hv⟩ := emptyValue_typed prog _ _ _ _ _ _ _ _ h₁
        obtain ⟨rfl, h₃, rfl⟩ := newCell_cell_run _ _ _ _ _ _ _ h₂
        exact ⟨Or.inr ⟨_, v, rfl, Nat.le_refl _, by rw [h₃]; simp, hv⟩, Or.inr ⟨_, h₃, rfl⟩, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    simp only [RootRel, hk]
    exact ⟨trivial, Or.inl trivial, trivial⟩
  · obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    simp only [RootRel, hk]
    exact ⟨trivial, Or.inl trivial, trivial⟩

theorem rootRel_cell_lt {prog : Program} {effects : Array (Nat × Ref)} {lo lo' : Nat}
    {cells : Array (Option Value)} {root : RootInfo} {res : Option Ref} {c : Nat}
    (h : RootRel prog effects lo' cells root res) (heff : EffectsBelow effects lo)
    (hres : res = some (.cell c [])) (hc : c < lo') : c < lo := by
  rcases hk : root.kind with _ | _ | b | _ | _ <;> simp only [RootRel, hk] at h
  · obtain ⟨c', h1, h2, -⟩ := h
    rw [hres] at h1; cases h1; omega
  · obtain ⟨c', h1, h2, -⟩ := h
    rw [hres] at h1; cases h1; omega
  · rcases h with ⟨p, hp, h1⟩ | ⟨c', v, h1, h2, -⟩
    · rw [hres] at h1
      exact heff p (Array.mem_of_find?_eq_some hp) c [] (Option.some.inj h1).symm
    · rw [hres] at h1; cases h1; omega
  · rw [hres] at h; cases h
  · rw [hres] at h; cases h

/-- The roots `enter` gives. -/
theorem enterRoots_run (prog : Program) (name : String) (effects : Array (Nat × Ref)) (lo : Nat)
    (heff : EffectsBelow effects lo) :
    ∀ (l : List RootInfo) (st : InterpState) (r : ρ) (s : σ) (rs : List (Option Ref))
      (st' : InterpState) (s' : σ), lo ≤ st.cells.size →
      runI (l.mapM (enterRoot prog name effects)) st r s = some (.ok (.ok (rs, st'), s')) →
      s' = s ∧ rs.length = l.length ∧ CellsExtend st.cells st'.cells ∧
      (∀ (i : Nat) root res, l[i]? = some root → rs[i]? = some res →
        RootRel prog effects st.cells.size st'.cells root res) ∧
      (∀ (i j c : Nat), rs[i]? = some (some (.cell c [])) → rs[j]? = some (some (.cell c [])) →
        st.cells.size ≤ c → i = j)
  | [], st, r, s, rs, st', s', _, h => by
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨rfl, rfl, CellsExtend.refl _, fun i _ _ h => by simp at h, fun i _ _ h => by simp at h⟩
  | root :: l, st, r, s, rs, st', s', hlo, h => by
    rw [List.mapM_cons] at h
    obtain ⟨res, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨rs', st₂, s₂, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₄
    obtain ⟨hrel, hcells, rfl⟩ := enterRoot_run prog name effects root st r s res st₁ s₁ h₁
    have hext₁ : CellsExtend st.cells st₁.cells := by
      rcases hcells with h | ⟨x, h, -⟩ <;> rw [h]
      · exact CellsExtend.refl _
      · exact CellsExtend.push _ _
    have hsize₁ : st.cells.size ≤ st₁.cells.size := hext₁.size_le
    obtain ⟨hs, hlen, hext₂, hrels, hinj⟩ :=
      enterRoots_run prog name effects lo heff l st₁ r s₁ rs' st' s' (by omega) h₃
    refine ⟨hs, by simp [hlen], hext₁.trans hext₂, ?_, ?_⟩
    · rintro (_ | i) root' res' hr hres
      · simp at hr hres; subst hr; subst hres
        exact hrel.mono (Nat.le_refl _) hext₂
      · simp at hr hres
        exact (hrels i root' res' hr hres).mono hsize₁ (CellsExtend.refl _)
    · -- The head's fresh cell is `st.cells.size`; the tail's cells at or above it are above it.
      have htail : ∀ (j c : Nat), rs'[j]? = some (some (.cell c [])) → st.cells.size ≤ c →
          st₁.cells.size ≤ c := by
        intro j c hj hc
        obtain ⟨root', hr'⟩ : ∃ root', l[j]? = some root' := by
          have : j < rs'.length := (List.getElem?_eq_some_iff.mp hj).1
          exact ⟨l[j]'(by omega), List.getElem?_eq_getElem _⟩
        rcases Nat.lt_or_ge c st₁.cells.size with hlt | hge
        · have := rootRel_cell_lt (hrels j root' _ hr' hj) heff rfl hlt
          omega
        · exact hge
      have hhead : ∀ c, res = some (.cell c []) → st.cells.size ≤ c → c < st₁.cells.size := by
        intro c hc hge
        obtain ⟨⟨o, ho⟩, -⟩ := rootRel_cell_ge hrel
          (fun p hp c' path hc' => Nat.lt_of_lt_of_le (heff p hp c' path hc') hlo) hc hge
        exact (Array.getElem?_eq_some_iff.mp ho).1
      rintro (_ | i) (_ | j) c hi hj hc
      · rfl
      · simp at hi hj
        have := hhead c hi hc
        have := htail j c hj hc
        omega
      · simp at hi hj
        have := hhead c hj hc
        have := htail i c hi hc
        omega
      · simp at hi hj
        exact congrArg (· + 1) (hinj i j c hi hj (htail i c hi hc))

end Fe.Sem
