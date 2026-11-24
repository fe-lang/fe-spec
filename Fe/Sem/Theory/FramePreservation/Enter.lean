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

namespace Fe.Sem.Frames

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

/-! ## The inputs -/

/-- `materialize` keeps a reference, or a value for a non-access, and puts a value for an
    access in a fresh cell. -/
theorem materialize_run (prog : Program) (ty : TypeId) (v : Value) (st : InterpState) (r : ρ)
    (s : σ) (v' : Value) (st' : InterpState) (s' : σ)
    (h : runI (materialize prog ty v) st r s = some (.ok (.ok (v', st'), s'))) :
    s' = s ∧ ∃ info, prog.types[ty]? = some info ∧
      ((v' = v ∧ st' = st ∧ ((∃ rf, v = .ref rf) ∨ ∀ k target, info.kind ≠ .capability k target)) ∨
       (∃ k target, info.kind = .capability k target ∧ (∀ rf, v ≠ .ref rf) ∧
          v' = .ref (.cell st.cells.size []) ∧ st'.cells = st.cells.push (some v))) := by
  unfold materialize at h
  obtain ⟨info, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨hty, rfl, rfl⟩ := typeInfo_run' _ _ _ _ _ _ _ _ h₁
  split at h₂
  · obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
    exact ⟨rfl, info, hty, Or.inl ⟨rfl, rfl, Or.inl ⟨_, rfl⟩⟩⟩
  · rename_i hk hnot
    obtain ⟨c, st₂, s₂, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
    obtain ⟨rfl, hc, rfl⟩ := newCell_run _ _ _ _ _ _ _ h₃
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₄
    exact ⟨rfl, info, hty, Or.inr ⟨_, _, hk, fun rf h => hnot rf h, rfl, hc⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
    refine ⟨rfl, info, hty, Or.inl ⟨rfl, rfl, Or.inr fun k t hk => ?_⟩⟩
    rename_i h1 h2
    exact h1 k t hk

theorem typeFuel_succ' (prog : Program) (cells : Array (Option Value)) :
    ∃ k, typeFuel prog cells = k + 1 :=
  ⟨typeFuel prog cells - 1, by
    have : 0 < typeFuel prog cells := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega⟩

/-- A local slot or an owned parameter: a root inputs may be written into. -/
def IsSlot (info : RootInfo) : Prop :=
  (∃ n, info.kind = .localSlot n) ∨ (∃ p, info.kind = .paramPlace p)

/-- The cells inputs may write: those of the local slots and owned parameters. -/
def Written (body : Body) (rs : Array (Option Ref)) (c : Nat) : Prop :=
  ∃ (i : Nat) (info : RootInfo), rs[i]? = some (some (Ref.cell c [])) ∧ body.roots[i]? = some info ∧
    IsSlot info

/-- `b` grows `a`, changing only cells inputs may write. -/
def Grow (body : Body) (rs : Array (Option Ref)) (a b : Array (Option Value)) : Prop :=
  a.size ≤ b.size ∧ ∀ i, i < a.size → ¬ Written body rs i → b[i]? = a[i]?

theorem Grow.refl (body : Body) (rs : Array (Option Ref)) (a : Array (Option Value)) :
    Grow body rs a a := ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

theorem Grow.trans {body : Body} {rs : Array (Option Ref)} {a b c : Array (Option Value)}
    (h₁ : Grow body rs a b) (h₂ : Grow body rs b c) : Grow body rs a c :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun i hi hw => by
    rw [h₂.2 i (Nat.lt_of_lt_of_le hi h₁.1) hw, h₁.2 i hi hw]⟩

theorem Grow.push {body : Body} {rs : Array (Option Ref)} (a : Array (Option Value))
    (x : Option Value) : Grow body rs a (a.push x) :=
  ⟨by simp, fun i hi _ => by rw [Array.getElem?_push_lt hi]; exact (Array.getElem?_eq_getElem hi).symm⟩

theorem Grow.set {body : Body} {rs : Array (Option Ref)} (a : Array (Option Value)) (c : Nat)
    (hc : Written body rs c) (x : Option Value) (h : c < a.size) : Grow body rs a (a.set c x h) :=
  ⟨by simp, fun i hi hw => by
    rw [Array.getElem?_set_ne h (fun hci => hw (by subst hci; exact hc))]⟩

/-- A value fit to be `ty` once the frame is built: of its type in the caller's cells `c0`, or a
    reference to a cell made since the roots (at or above `hi`) holding a value of the access's
    target. -/
def Good (prog : Program) (c0 : Array (Option Value)) (hi : Nat) (cells : Array (Option Value))
    (ty : TypeId) (x : Value) : Prop :=
  Typed prog c0 ty x ∨ ∃ c k target y info, x = .ref (.cell c []) ∧ hi ≤ c ∧
    cells[c]? = some (some y) ∧ prog.types[ty]? = some info ∧
    info.kind = .capability k target ∧ Typed prog c0 target y

theorem Good.grow {prog : Program} {c0 : Array (Option Value)} {hi : Nat} {body : Body}
    {rs : Array (Option Ref)} {a b : Array (Option Value)} {ty : TypeId} {x : Value}
    (h : Good prog c0 hi a ty x) (hg : Grow body rs a b) (hW : ∀ c, Written body rs c → c < hi) :
    Good prog c0 hi b ty x := by
  rcases h with h | ⟨c, k, target, y, info, h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl h
  · refine Or.inr ⟨c, k, target, y, info, h1, h2, ?_, h4, h5, h6⟩
    rw [hg.2 c (Array.getElem?_eq_some_iff.mp h3).1 (fun hw => by have := hW c hw; omega)]
    exact h3

/-- Whether an argument is of a parameter's type: `argTypes`' check, by input. -/
def ArgOk (prog : Program) (cells : Array (Option Value)) (ty : TypeId) (x : Value) : Prop :=
  match x with
  | .ref _ => Typed prog cells ty x
  | _ => match prog.types[ty]?.map (·.kind) with
    | some (TyKind.capability _ target) => Typed prog cells target x
    | _ => Typed prog cells ty x

/-- The type of the place an input binds. -/
def inputTy (body : Body) (input : Input) : Option TypeId :=
  match input.target with
  | .value v => body.values[v]?.map (·.ty)
  | .root r => body.roots[r]?.map (·.ty)

/-- The arguments are of the types of the parameters the inputs bind. -/
def ArgsTyped (prog : Program) (cells : Array (Option Value)) (body : Body) (args : Array Value) :
    Prop :=
  ∀ input ∈ body.inputs, ∀ index space sc, input.input = .param index space sc →
    ∀ ty, inputTy body input = some ty → ∀ x, args[index]? = some x → ArgOk prog cells ty x

/-- The effect places are references of the types the callee binds or roots them at. -/
def EffectsTyped (prog : Program) (cells : Array (Option Value)) (body : Body)
    (effects : Array (Nat × Ref)) : Prop :=
  (∀ input ∈ body.inputs, ∀ provider, input.input = .effect provider → ∀ ty,
    inputTy body input = some ty → ∀ p, effects.find? (·.1 == provider) = some p →
      RefTyped prog cells ty p.2) ∧
  (∀ root ∈ body.roots, ∀ b, root.kind = .provider b → ∀ p,
    effects.find? (·.1 == b.provider) = some p → RefTyped prog cells root.ty p.2)

/-- A load through a reference of a type gives a value of it, reading the cells as `c0` has
    them (the codecs' law; for a cell, what the reference reaches). -/
def LoadTyped (prog : Program) (host : Host ρ σ) (c0 : Array (Option Value)) : Prop :=
  ∀ (rf : Ref) (ty : TypeId) (F : Nat) (st : InterpState) (r : ρ) (s : σ) (x : Value)
    (st' : InterpState) (s' : σ), CellsExtend c0 st.cells → F ≤ typeFuel prog c0 →
    refHasType prog c0 F ty rf = true →
    runI (loadRef prog host rf ty) st r s = some (.ok (.ok (x, st'), s')) →
    st' = st ∧ Typed prog c0 ty x

/-- Inputs bound in roots are bound in local slots or owned parameters (`checkWellFormed`). -/
def InputRootsFresh (body : Body) : Prop :=
  ∀ input ∈ body.inputs, ∀ r, input.target = .root r → ∃ info, body.roots[r]? = some info ∧ IsSlot info

theorem argOk_of_typed {prog : Program} {cells : Array (Option Value)} {ty : TypeId} {x : Value}
    (h : Typed prog cells ty x) : ArgOk prog cells ty x := by
  unfold ArgOk
  split
  · exact h
  · split
    · rename_i hk
      exfalso
      obtain ⟨k, hk'⟩ := typeFuel_succ' prog cells
      unfold Typed at h
      rw [hk'] at h
      cases hT : prog.types[ty]? with
      | none => simp [hT] at hk
      | some info =>
        simp [hT] at hk
        obtain ⟨_, kind, _⟩ := info
        simp only at hk; subst hk
        cases x <;> simp_all [hasType]
    · exact h

/-- What `enter` keeps of the frame it builds while it binds the inputs. -/
structure InputInv (prog : Program) (c0 : Array (Option Value)) (hi : Nat) (body : Body)
    (rs : Array (Option Ref)) (cA : Array (Option Value)) (fr : Frame)
    (cells : Array (Option Value)) : Prop where
  hbody : fr.body = body
  roots : ∀ (i : Nat) (ref : Ref), fr.roots[i]? = some (some ref) → rs[i]? = some (some ref)
  borrows : fr.borrows = #[]
  pending : fr.pending = none
  sessions : fr.sessions = #[]
  work : fr.work = []
  size : hi ≤ cells.size
  grow : Grow body rs cA cells
  env : ∀ (i : Nat) x (info : ValueInfo), fr.env[i]? = some (some x) → body.values[i]? = some info →
    Good prog c0 hi cells info.ty x
  slots : ∀ (i c : Nat) (info : RootInfo), rs[i]? = some (some (.cell c [])) →
    body.roots[i]? = some info → IsSlot info →
      ∃ o, cells[c]? = some o ∧ ∀ y, o = some y → Good prog c0 hi cells info.ty y

theorem Grow.of_extend {body : Body} {rs : Array (Option Ref)} {a b : Array (Option Value)}
    (h : CellsExtend a b) : Grow body rs a b :=
  ⟨h.size_le, fun i hi _ => by rw [h i _ (Array.getElem?_eq_getElem hi), Array.getElem?_eq_getElem hi]⟩

theorem InputInv.extend {prog : Program} {c0 : Array (Option Value)} {hi : Nat} {body : Body}
    {rs : Array (Option Ref)} {cA : Array (Option Value)} {fr : Frame} {a b : Array (Option Value)}
    (h : InputInv prog c0 hi body rs cA fr a) (hab : CellsExtend a b)
    (hW : ∀ c, Written body rs c → c < hi) : InputInv prog c0 hi body rs cA fr b :=
  { h with
    size := Nat.le_trans h.size hab.size_le
    grow := h.grow.trans (Grow.of_extend hab)
    env := fun i x info he hv => (h.env i x info he hv).grow (Grow.of_extend hab) hW
    slots := fun i c info hr hi' hs => by
      obtain ⟨o, ho, hy⟩ := h.slots i c info hr hi' hs
      exact ⟨o, hab _ _ ho, fun y hyo => (hy y hyo).grow (Grow.of_extend hab) hW⟩ }

/-- The value an input binds, before `materialize`: an argument, or a session's copy in a fresh
    cell, or an effect's load. -/
def RawOk (prog : Program) (c0 : Array (Option Value)) (a b : Array (Option Value)) (ty : TypeId)
    (v : Value) : Prop :=
  (b = a ∧ ArgOk prog c0 ty v) ∨
    (∃ y k target info, v = .ref (.cell a.size []) ∧ b = a.push (some y) ∧
      prog.types[ty]? = some info ∧ info.kind = .capability k target ∧ Typed prog c0 target y)

theorem rawOk_extend {prog : Program} {c0 a b : Array (Option Value)} {ty : TypeId} {v : Value}
    (h : RawOk prog c0 a b ty v) : CellsExtend a b := by
  rcases h with ⟨rfl, -⟩ | ⟨y, -, -, -, -, rfl, -⟩
  · exact CellsExtend.refl _
  · exact CellsExtend.push _ _

/-- `materialize` of a raw input gives a value fit to be its type. -/
theorem materialize_good (prog : Program) (c0 : Array (Option Value)) (hi : Nat)
    (a b : Array (Option Value)) (ty : TypeId) (v : Value) (hsize : hi ≤ a.size)
    (hraw : RawOk prog c0 a b ty v) (st : InterpState) (hst : st.cells = b) (r : ρ) (s : σ)
    (x : Value) (st' : InterpState) (s' : σ)
    (h : runI (materialize prog ty v) st r s = some (.ok (.ok (x, st'), s'))) :
    CellsExtend b st'.cells ∧ Good prog c0 hi st'.cells ty x := by
  obtain ⟨-, info, hinfo, hm⟩ := materialize_run prog ty v st r s x st' s' h
  rcases hm with ⟨rfl, rfl, hcase⟩ | ⟨k, target, hk, hnot, rfl, hcells⟩
  · rw [hst]
    refine ⟨CellsExtend.refl _, ?_⟩
    rcases hraw with ⟨rfl, hok⟩ | ⟨y, k, target, info', rfl, rfl, hi', hk, hy⟩
    · left
      rcases hcase with ⟨rf, rfl⟩ | hnc
      · exact hok
      · unfold ArgOk at hok
        split at hok
        · exact hok
        · rw [hinfo] at hok
          simp only [Option.map_some] at hok
          split at hok
          · rename_i hkk; simp only [Option.some.injEq] at hkk; exact absurd hkk (hnc _ _)
          · exact hok
    · right
      exact ⟨a.size, k, target, y, info', rfl, hsize, by simp, hi', hk, hy⟩
  · rw [hcells, hst]
    refine ⟨CellsExtend.push _ _, Or.inr ⟨b.size, k, target, v, info, rfl, ?_, by simp, hinfo, hk, ?_⟩⟩
    · rcases hraw with ⟨rfl, -⟩ | ⟨y, -, -, -, -, rfl, -⟩
      · exact hsize
      · simp; omega
    · rcases hraw with ⟨rfl, hok⟩ | ⟨y, k', target', info', rfl, rfl, -⟩
      · unfold ArgOk at hok
        split at hok
        · rename_i rf; exact absurd rfl (hnot rf)
        · rw [hinfo] at hok
          simp only [Option.map_some, hk] at hok
          exact hok
      · exact absurd rfl (hnot _)

/-- An input bound to a value. -/
theorem input_value_tail (prog : Program) (body : Body) (c0 cA : Array (Option Value))
    (rs : Array (Option Ref)) (hW : ∀ c, Written body rs c → c < cA.size) (fr : Frame)
    (a : Array (Option Value)) (hinv : InputInv prog c0 cA.size body rs cA fr a) (ty : TypeId)
    (v : Value) (value : ValueId) (hty : body.values[value]?.map (·.ty) = some ty)
    (st₂ : InterpState) (hraw : RawOk prog c0 a st₂.cells ty v) (r : ρ) (s : σ) (fr' : Frame)
    (st' : InterpState) (s' : σ)
    (h : runI (do let x ← materialize prog ty v; fr.define value x) st₂ r s =
      some (.ok (.ok (fr', st'), s'))) :
    InputInv prog c0 cA.size body rs cA fr' st'.cells := by
  obtain ⟨x, st₃, s₃, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨hext, hgood⟩ := materialize_good prog c0 cA.size a st₂.cells ty v hinv.size hraw st₂ rfl
    r s x st₃ s₃ h₁
  obtain ⟨hv, rfl, rfl, rfl⟩ := define_run _ _ _ _ _ _ _ _ _ h₂
  have hinv' := (hinv.extend (rawOk_extend hraw) hW).extend hext hW
  exact { hinv' with
    hbody := hinv'.hbody
    roots := fun i ref hr => hinv'.roots i ref (defined_roots fr value x hv i ref hr)
    borrows := hinv'.borrows
    pending := hinv'.pending
    sessions := hinv'.sessions
    work := hinv'.work
    env := fun i y info he hi => by
      simp only [Frame.defined, Array.getElem?_set] at he
      split at he
      · rename_i hiv
        subst hiv
        simp only [Option.some.injEq] at he
        subst he
        rw [hi] at hty
        simp only [Option.map_some, Option.some.injEq] at hty
        rw [hty]; exact hgood
      · exact hinv'.env i y info he hi }

/-- An input bound in a root's cell. -/
theorem input_root_tail (prog : Program) (body : Body) (c0 cA : Array (Option Value))
    (rs : Array (Option Ref)) (hW : ∀ c, Written body rs c → c0.size ≤ c ∧ c < cA.size)
    (hinj : ∀ (i j c : Nat), rs[i]? = some (some (.cell c [])) → rs[j]? = some (some (.cell c [])) →
      c0.size ≤ c → i = j)
    (fr : Frame) (a : Array (Option Value)) (hinv : InputInv prog c0 cA.size body rs cA fr a)
    (ty : TypeId) (v : Value) (root : RootId) (info : RootInfo)
    (hinfo : body.roots[root]? = some info) (hslot : IsSlot info) (hty : info.ty = ty)
    (st₂ : InterpState) (hraw : RawOk prog c0 a st₂.cells ty v) (r : ρ) (s : σ) (fr' : Frame)
    (st' : InterpState) (s' : σ)
    (h : runI (match fr.roots[root]? with
      | some (some (Ref.cell cell [])) => do
        let x ← materialize prog ty v
        writeCell cell [] x
        pure fr
      | _ => malformed "input root with no cell") st₂ r s = some (.ok (.ok (fr', st'), s'))) :
    InputInv prog c0 cA.size body rs cA fr' st'.cells := by
  have hW' : ∀ c, Written body rs c → c < cA.size := fun c hc => (hW c hc).2
  split at h
  · rename_i c hc
    obtain ⟨x, st₃, s₃, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨hext, hgood⟩ := materialize_good prog c0 cA.size a st₂.cells ty v hinv.size hraw st₂
      rfl r s x st₃ s₃ h₁
    obtain ⟨u, st₄, s₄, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
    obtain ⟨hlt, hset, rfl⟩ := writeCell_whole_run _ _ _ _ _ _ _ _ h₃
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₄
    have hinv' := (hinv.extend (rawOk_extend hraw) hW').extend hext hW'
    have hrs := hinv.roots root _ hc
    have hwc : Written body rs c := ⟨root, info, hrs, hinfo, hslot⟩
    have hg : Grow body rs st₃.cells st'.cells := by rw [hset]; exact Grow.set _ c hwc _ hlt
    exact { hinv' with
      size := by rw [hset, Array.size_set]; exact hinv'.size
      grow := hinv'.grow.trans hg
      env := fun i y info' he hi => (hinv'.env i y info' he hi).grow hg hW'
      slots := fun j cj infoj hj hij hsj => by
        by_cases hcj : cj = c
        · subst hcj
          have hjr := hinj j root cj hj hrs (hW cj hwc).1
          subst hjr
          rw [hinfo] at hij
          cases hij
          refine ⟨some x, by rw [hset]; simp, fun y hy => ?_⟩
          cases hy
          rw [hty]
          exact hgood.grow hg hW'
        · obtain ⟨o, ho, hy⟩ := hinv'.slots j cj infoj hj hij hsj
          refine ⟨o, by rw [hset, Array.getElem?_set_ne _ (Ne.symm hcj)]; exact ho,
            fun y hyo => (hy y hyo).grow hg hW'⟩ }
  · exact absurd h (runI_malformed_ne _ _ _ _ _ _ _)

theorem InputInv.c0_extend {prog : Program} {c0 : Array (Option Value)} {hi : Nat} {body : Body}
    {rs : Array (Option Ref)} {cA : Array (Option Value)} {fr : Frame} {cells : Array (Option Value)}
    (h : InputInv prog c0 hi body rs cA fr cells) (hc0 : CellsExtend c0 cA)
    (hW : ∀ c, Written body rs c → c0.size ≤ c) : CellsExtend c0 cells := by
  intro i o hi'
  have hlt : i < c0.size := (Array.getElem?_eq_some_iff.mp hi').1
  have hA := hc0 i o hi'
  rw [h.grow.2 i (Array.getElem?_eq_some_iff.mp hA).1 (fun hw => by have := hW i hw; omega)]
  exact hA

/-- The raw value of a parameter input. -/
theorem param_raw (prog : Program) (c0 : Array (Option Value)) (ty : TypeId) (arg : Value)
    (hok : ArgOk prog c0 ty arg) : RawOk prog c0 a a ty arg := Or.inl ⟨rfl, hok⟩

theorem enterInput_step (prog : Program) (host : Host ρ σ) (name : String) (args : Array Value)
    (effects : Array (Nat × Ref)) (body : Body) (c0 cA : Array (Option Value))
    (rs : Array (Option Ref)) (input : Input) (hin : input ∈ body.inputs)
    (hW : ∀ c, Written body rs c → c0.size ≤ c ∧ c < cA.size)
    (hinj : ∀ (i j c : Nat), rs[i]? = some (some (.cell c [])) → rs[j]? = some (some (.cell c [])) →
      c0.size ≤ c → i = j)
    (hc0 : CellsExtend c0 cA) (hargs : ArgsTyped prog c0 body args)
    (heffs : EffectsTyped prog c0 body effects) (hload : LoadTyped prog host c0)
    (hfresh : InputRootsFresh body)
    (fr : Frame) (st : InterpState) (r : ρ) (s : σ) (fr' : Frame) (st' : InterpState) (s' : σ)
    (hinv : InputInv prog c0 cA.size body rs cA fr st.cells)
    (h : runI (enterInput prog host name args effects body fr input) st r s =
      some (.ok (.ok (fr', st'), s'))) :
    InputInv prog c0 cA.size body rs cA fr' st'.cells := by
  have hW' : ∀ c, Written body rs c → c < cA.size := fun c hc => (hW c hc).2
  have hext0 := hinv.c0_extend hc0 (fun c hc => (hW c hc).1)
  unfold enterInput at h
  dsimp only at h
  obtain ⟨kind, target⟩ := input
  cases target with
  | value value =>
    cases kind with
    | param index space sc =>
      simp only at h
      obtain ⟨ty, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
      simp only [Frame.valueTy] at h₁
      obtain ⟨info, h₁', rfl⟩ := runI_map _ _ _ _ _ _ _ _ h₁
      obtain ⟨hi, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₁'
      rw [hinv.hbody] at hi
      have hty : inputTy body ⟨InputKind.param index space sc, .value value⟩ = some info.ty := by simp [inputTy, hi]
      have htail : body.values[value]?.map (·.ty) = some info.ty := by simp [hi]
      obtain ⟨arg, st₃, s₃, h₅, h₆⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
      obtain ⟨harg, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₅
      have hok := hargs _ hin index space sc rfl _ hty arg harg
      split at h₆
      · rw [pure_bind] at h₆
        exact input_value_tail prog body c0 cA rs hW' fr _ hinv _ _ value htail _ (Or.inl ⟨rfl, hok⟩) r _ fr' st' s' h₆
      · rw [pure_bind] at h₆
        exact input_value_tail prog body c0 cA rs hW' fr _ hinv _ _ value htail _ (Or.inl ⟨rfl, hok⟩) r _ fr' st' s' h₆
      · rename_i rf _ _
        obtain ⟨tinfo, st₄, s₄, h₇, h₈⟩ := runI_bind _ _ _ _ _ _ _ _ h₆
        obtain ⟨hinfo, rfl, rfl⟩ := typeInfo_run' _ _ _ _ _ _ _ _ h₇
        split at h₈
        · rename_i k target hk
          obtain ⟨y, st₅, s₅, h₉, h₁₀⟩ := runI_bind _ _ _ _ _ _ _ _ h₈
          obtain ⟨F, hF⟩ := typeFuel_succ' prog c0
          have href : refHasType prog c0 F target rf = true := by
            have : Typed prog c0 info.ty (.ref rf) := hok
            unfold Typed at this
            rw [hF] at this
            obtain ⟨_, kind, _⟩ := tinfo
            simp only at hk; subst hk
            simpa [hasType, hinfo] using this
          obtain ⟨rfl, hy⟩ := hload rf target F _ r _ y st₅ s₅ hext0 (by omega) href h₉
          obtain ⟨c, st₆, s₆, h₁₁, h₁₂⟩ := runI_bind _ _ _ _ _ _ _ _ h₁₀
          obtain ⟨rfl, hc, rfl⟩ := newCell_run _ _ _ _ _ _ _ h₁₁
          rw [pure_bind] at h₁₂
          exact input_value_tail prog body c0 cA rs hW' fr _ hinv _ _ value htail _ (Or.inr ⟨y, k, target, tinfo, rfl, hc, hinfo, hk, hy⟩) r _ fr' st' s' h₁₂
        · exact absurd h₈ (runI_throw_bind_ne' _ _ _ _ _ _ _ _)
      · rw [pure_bind] at h₆
        exact input_value_tail prog body c0 cA rs hW' fr _ hinv _ _ value htail _ (Or.inl ⟨rfl, hok⟩) r _ fr' st' s' h₆
    | effect provider =>
      simp only at h
      obtain ⟨ty, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
      simp only [Frame.valueTy] at h₁
      obtain ⟨info, h₁', rfl⟩ := runI_map _ _ _ _ _ _ _ _ h₁
      obtain ⟨hi, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₁'
      rw [hinv.hbody] at hi
      have hty : inputTy body ⟨InputKind.effect provider, .value value⟩ = some info.ty := by simp [inputTy, hi]
      have htail : body.values[value]?.map (·.ty) = some info.ty := by simp [hi]
      obtain ⟨ref, st₃, s₃, h₅, h₆⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
      obtain ⟨hf, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₅
      obtain ⟨p, hp, rfl⟩ : ∃ p, effects.find? (·.1 == provider) = some p ∧ p.2 = ref := by
        cases hp : effects.find? (·.1 == provider) with
        | none => simp [hp] at hf
        | some p => simp [hp] at hf; exact ⟨p, rfl, hf⟩
      have href := heffs.1 _ hin provider rfl _ hty p hp
      obtain ⟨v, st₄, s₄, h₇, h₈⟩ := runI_bind _ _ _ _ _ _ _ _ h₆
      obtain ⟨rfl, hy⟩ := hload p.2 _ _ _ r _ v st₄ s₄ hext0 (Nat.le_refl _) href h₇
      exact input_value_tail prog body c0 cA rs hW' fr _ hinv _ _ value htail _ (Or.inl ⟨rfl, argOk_of_typed hy⟩) r _ fr' st' s' h₈
  | root root =>
    cases kind with
    | param index space sc =>
      simp only at h
      obtain ⟨ty, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
      obtain ⟨info, h₁', rfl⟩ := runI_map _ _ _ _ _ _ _ _ h₁
      obtain ⟨hi, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₁'
      have hty : inputTy body ⟨InputKind.param index space sc, .root root⟩ = some info.ty := by simp [inputTy, hi]
      obtain ⟨info', hi', hslot⟩ := hfresh _ hin root rfl
      rw [hi] at hi'
      cases hi'
      obtain ⟨arg, st₃, s₃, h₅, h₆⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
      obtain ⟨harg, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₅
      have hok := hargs _ hin index space sc rfl _ hty arg harg
      split at h₆
      · rw [pure_bind] at h₆
        exact input_root_tail prog body c0 cA rs hW hinj fr _ hinv _ _ root info hi hslot rfl _ (Or.inl ⟨rfl, hok⟩) r _ fr' st' s' h₆
      · rw [pure_bind] at h₆
        exact input_root_tail prog body c0 cA rs hW hinj fr _ hinv _ _ root info hi hslot rfl _ (Or.inl ⟨rfl, hok⟩) r _ fr' st' s' h₆
      · rename_i rf _ _
        obtain ⟨tinfo, st₄, s₄, h₇, h₈⟩ := runI_bind _ _ _ _ _ _ _ _ h₆
        obtain ⟨hinfo, rfl, rfl⟩ := typeInfo_run' _ _ _ _ _ _ _ _ h₇
        split at h₈
        · rename_i k target hk
          obtain ⟨y, st₅, s₅, h₉, h₁₀⟩ := runI_bind _ _ _ _ _ _ _ _ h₈
          obtain ⟨F, hF⟩ := typeFuel_succ' prog c0
          have href : refHasType prog c0 F target rf = true := by
            have : Typed prog c0 info.ty (.ref rf) := hok
            unfold Typed at this
            rw [hF] at this
            obtain ⟨_, kind, _⟩ := tinfo
            simp only at hk; subst hk
            simpa [hasType, hinfo] using this
          obtain ⟨rfl, hy⟩ := hload rf target F _ r _ y st₅ s₅ hext0 (by omega) href h₉
          obtain ⟨c, st₆, s₆, h₁₁, h₁₂⟩ := runI_bind _ _ _ _ _ _ _ _ h₁₀
          obtain ⟨rfl, hc, rfl⟩ := newCell_run _ _ _ _ _ _ _ h₁₁
          rw [pure_bind] at h₁₂
          exact input_root_tail prog body c0 cA rs hW hinj fr _ hinv _ _ root info hi hslot rfl _ (Or.inr ⟨y, k, target, tinfo, rfl, hc, hinfo, hk, hy⟩) r _ fr' st' s' h₁₂
        · exact absurd h₈ (runI_throw_bind_ne' _ _ _ _ _ _ _ _)
      · rw [pure_bind] at h₆
        exact input_root_tail prog body c0 cA rs hW hinj fr _ hinv _ _ root info hi hslot rfl _ (Or.inl ⟨rfl, hok⟩) r _ fr' st' s' h₆
    | effect provider =>
      simp only at h
      obtain ⟨ty, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
      obtain ⟨info, h₁', rfl⟩ := runI_map _ _ _ _ _ _ _ _ h₁
      obtain ⟨hi, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₁'
      have hty : inputTy body ⟨InputKind.effect provider, .root root⟩ = some info.ty := by simp [inputTy, hi]
      obtain ⟨info', hi', hslot⟩ := hfresh _ hin root rfl
      rw [hi] at hi'
      cases hi'
      obtain ⟨ref, st₃, s₃, h₅, h₆⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
      obtain ⟨hf, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₅
      obtain ⟨p, hp, rfl⟩ : ∃ p, effects.find? (·.1 == provider) = some p ∧ p.2 = ref := by
        cases hp : effects.find? (·.1 == provider) with
        | none => simp [hp] at hf
        | some p => simp [hp] at hf; exact ⟨p, rfl, hf⟩
      have href := heffs.1 _ hin provider rfl _ hty p hp
      obtain ⟨v, st₄, s₄, h₇, h₈⟩ := runI_bind _ _ _ _ _ _ _ _ h₆
      obtain ⟨rfl, hy⟩ := hload p.2 _ _ _ r _ v st₄ s₄ hext0 (Nat.le_refl _) href h₇
      exact input_root_tail prog body c0 cA rs hW hinj fr _ hinv _ _ root info hi hslot rfl _ (Or.inl ⟨rfl, argOk_of_typed hy⟩) r _ fr' st' s' h₈

/-- A value fit to be its type is of it in the cells `enter` leaves. -/
theorem Good.typed {prog : Program} {c0 : Array (Option Value)} {hi : Nat}
    {cells : Array (Option Value)} {ty : TypeId} {x : Value} (h : Good prog c0 hi cells ty x)
    (hc : CellsExtend c0 cells) (hhi : c0.size ≤ hi) : Typed prog cells ty x := by
  rcases h with h | ⟨c, k, target, y, info, rfl, h2, h3, h4, h5, h6⟩
  · exact h.extend hc
  · have hcs : c < cells.size := (Array.getElem?_eq_some_iff.mp h3).1
    have hT : 1 ≤ prog.types.size := by
      have := (Array.getElem?_eq_some_iff.mp h4).1; omega
    have hfuel : typeFuel prog c0 + 2 ≤ typeFuel prog cells := by
      unfold typeFuel
      have : (prog.types.size + 1) * (c0.size + 1) + (prog.types.size + 1) ≤
          (prog.types.size + 1) * (cells.size + 1) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    obtain ⟨j, hj⟩ : ∃ j, typeFuel prog cells = j + 2 := ⟨typeFuel prog cells - 2, by omega⟩
    unfold Typed
    rw [hj]
    obtain ⟨_, kind, _⟩ := info
    simp only at h5; subst h5
    simp only [hasType, h4, refHasType, h3, Value.reach]
    exact hasType_extend prog hc _ _ _ _ (by omega) h6

theorem enterInputs_run (prog : Program) (host : Host ρ σ) (name : String) (args : Array Value)
    (effects : Array (Nat × Ref)) (body : Body) (c0 cA : Array (Option Value))
    (rs : Array (Option Ref))
    (hW : ∀ c, Written body rs c → c0.size ≤ c ∧ c < cA.size)
    (hinj : ∀ (i j c : Nat), rs[i]? = some (some (.cell c [])) → rs[j]? = some (some (.cell c [])) →
      c0.size ≤ c → i = j)
    (hc0 : CellsExtend c0 cA) (hargs : ArgsTyped prog c0 body args)
    (heffs : EffectsTyped prog c0 body effects) (hload : LoadTyped prog host c0)
    (hfresh : InputRootsFresh body) :
    ∀ (l : List Input), (∀ i ∈ l, i ∈ body.inputs) →
      ∀ (fr : Frame) (st : InterpState) (r : ρ) (s : σ) (fr' : Frame) (st' : InterpState) (s' : σ),
      InputInv prog c0 cA.size body rs cA fr st.cells →
      runI (l.foldlM (enterInput prog host name args effects body) fr) st r s =
        some (.ok (.ok (fr', st'), s')) →
      InputInv prog c0 cA.size body rs cA fr' st'.cells
  | [], _, fr, st, r, s, fr', st', s', hinv, h => by
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact hinv
  | input :: l, hl, fr, st, r, s, fr', st', s', hinv, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨fr₁, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
    have hinv₁ := enterInput_step prog host name args effects body c0 cA rs input
      (hl input (List.mem_cons_self ..)) hW hinj hc0 hargs heffs hload hfresh fr st r s fr₁ st₁ s₁
      hinv h₁
    exact enterInputs_run prog host name args effects body c0 cA rs hW hinj hc0 hargs heffs hload
      hfresh l (fun i hi => hl i (List.mem_cons_of_mem _ hi)) fr₁ st₁ r s₁ fr' st' s' hinv₁ h₂

/-- A cell reference of a type, as a root: the cell of the root's type. -/
theorem cellOk_of_refTyped {prog : Program} {cells : Array (Option Value)} {c : Nat} {ty : TypeId}
    (h : RefTyped prog cells ty (.cell c [])) : CellOk prog cells c ty := by
  obtain ⟨k, hk⟩ := typeFuel_succ' prog cells
  unfold RefTyped at h
  rw [hk] at h
  unfold refHasType at h
  cases hc : cells[c]? with
  | none => simp [hc] at h
  | some o =>
    refine ⟨o, hc, fun x hx => ?_⟩
    subst hx
    simp only [hc, Value.reach] at h
    exact hasType_extend prog (CellsExtend.refl _) _ _ _ _ (by omega) h

/-- `enter` builds a frame without a violation, and the cells it leaves extend the caller's, so
    the frames below stay typed (`violation_extend`). -/
theorem enter_frameOk (prog : Program) (host : Host ρ σ) (func : FuncId) (args : Array Value)
    (effects : Array (Nat × Ref)) (st : InterpState) (r : ρ) (s : σ) (fr' : Frame)
    (st' : InterpState) (s' : σ)
    (hbody : ∀ f owner projection dropImpl result body, prog.funcs[func]? = some f →
      f.kind = .body owner projection dropImpl result body →
      ArgsTyped prog st.cells body args ∧ EffectsTyped prog st.cells body effects ∧
        InputRootsFresh body)
    (hbelow : EffectsBelow effects st.cells.size) (hload : LoadTyped prog host st.cells)
    (h : runI (enter prog host func args effects) st r s = some (.ok (.ok (fr', st'), s'))) :
    CellsExtend st.cells st'.cells ∧ FrameOk prog st'.cells 1023 fr' := by
  rw [enter_eq] at h
  obtain ⟨f, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨hf, hst₁, hs₁⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₁
  rw [hst₁, hs₁] at h₂
  split at h₂
  · rename_i owner projection dropImpl result body hk
    obtain ⟨hargs, heffs, hfresh⟩ := hbody f owner projection dropImpl result body hf hk
    dsimp only at h₂
    split at h₂
    · exact absurd h₂ (runI_throw_bind_ne' _ _ _ _ _ _ _ _)
    obtain ⟨rsA, stA, sA, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
    rw [Array.mapM_eq_mapM_toList] at h₃
    obtain ⟨rl, h₃', rfl⟩ := runI_map _ _ _ _ _ _ _ _ h₃
    obtain ⟨rfl, hlen, hextA, hrels, hinj⟩ := enterRoots_run prog f.name effects st.cells.size
      hbelow body.roots.toList st r s rl stA sA (Nat.le_refl _) h₃'
    obtain ⟨fr₁, st₂, s₂, h₅, h₆⟩ := runI_bind _ _ _ _ _ _ _ _ h₄
    obtain ⟨flags, rfl, hst₂, hs₂⟩ := applyFlags_run _ _ _ _ _ _ _ _ h₅
    rw [hst₂, hs₂, ← Array.foldlM_toList] at h₆
    have hrel : ∀ (i : Nat) (info : RootInfo) (res : Option Ref), body.roots[i]? = some info →
        rl.toArray[i]? = some res → RootRel prog effects st.cells.size stA.cells info res :=
      fun i info res hi hres => hrels i info res (by simpa using hi) (by simpa using hres)
    have hinj' : ∀ (i j c : Nat), rl.toArray[i]? = some (some (.cell c [])) →
        rl.toArray[j]? = some (some (.cell c [])) → st.cells.size ≤ c → i = j :=
      fun i j c hi hj hc => hinj i j c (by simpa using hi) (by simpa using hj) hc
    have hroot : ∀ (i : Nat) (res : Option Ref), rl.toArray[i]? = some res →
        ∃ info, body.roots[i]? = some info := by
      intro i res hres
      have : i < rl.length := by simpa using (Array.getElem?_eq_some_iff.mp hres).1
      exact ⟨body.roots[i]'(by simp at hlen; omega), Array.getElem?_eq_getElem _⟩
    have hW : ∀ c, Written body rl.toArray c → st.cells.size ≤ c ∧ c < stA.cells.size := by
      rintro c ⟨i, info, hr, hi, hs⟩
      have := hrel i info _ hi hr
      rcases hs with ⟨n, hk'⟩ | ⟨n, hk'⟩ <;> simp only [RootRel, hk'] at this <;>
      · obtain ⟨c', h1, h2, h3⟩ := this
        cases h1
        exact ⟨h2, (Array.getElem?_eq_some_iff.mp h3).1⟩
    have hinit : InputInv prog st.cells stA.cells.size body rl.toArray stA.cells
        { enterFrame func body rl.toArray with flags } stA.cells :=
      { hbody := rfl
        roots := fun _ _ h => h
        borrows := rfl
        pending := rfl
        sessions := rfl
        work := rfl
        size := Nat.le_refl _
        grow := Grow.refl _ _ _
        env := fun i x info he _ => by simp [enterFrame, Array.getElem?_replicate] at he
        slots := fun i c info hr hi hs => by
          have := hrel i info _ hi hr
          rcases hs with ⟨n, hk'⟩ | ⟨n, hk'⟩ <;> simp only [RootRel, hk'] at this <;>
          · obtain ⟨c', h1, -, h3⟩ := this
            cases h1
            exact ⟨none, h3, fun y hy => by cases hy⟩ }
    have hfinal := enterInputs_run prog host f.name args effects body st.cells stA.cells rl.toArray
      hW hinj' hextA hargs heffs hload hfresh body.inputs.toList (fun i hi => by simpa using hi)
      _ stA r sA fr' st' s' hinit h₆
    have hext : CellsExtend st.cells st'.cells := hfinal.c0_extend hextA (fun c hc => (hW c hc).1)
    have hhi : st.cells.size ≤ stA.cells.size := hextA.size_le
    refine ⟨hext, ?_⟩
    have hb := hfinal.hbody
    refine { env := ?_, roots := ?_, copies := ?_, work := ?_, sessions := ?_ }
    · intro i x info he hi
      rw [hb] at hi
      exact (hfinal.env i x info he hi).typed hext hhi
    · intro i c info hr hi
      rw [hb] at hi
      have hrs := hfinal.roots i _ hr
      have hrr := hrel i info _ hi hrs
      rcases hk' : info.kind with n | n | b | v | v <;> simp only [RootRel, hk'] at hrr
      · obtain ⟨o, ho, hy⟩ := hfinal.slots i c info hrs hi (Or.inl ⟨n, hk'⟩)
        exact ⟨o, ho, fun y hyo => (hy y hyo).typed hext hhi⟩
      · obtain ⟨o, ho, hy⟩ := hfinal.slots i c info hrs hi (Or.inr ⟨n, hk'⟩)
        exact ⟨o, ho, fun y hyo => (hy y hyo).typed hext hhi⟩
      · rcases hrr with ⟨p, hp, hpr⟩ | ⟨c', v, hcr, hge, hcv, hv⟩
        · have hmem : info ∈ body.roots := Array.mem_of_getElem? hi
          have := heffs.2 info hmem b hk' p hp
          rw [← Option.some.inj hpr] at this
          exact (cellOk_of_refTyped this).extend hext
        · cases hcr
          have hnw : ¬ Written body rl.toArray c := by
            rintro ⟨j, info', hj, hij, hs⟩
            have := hinj' j i c hj hrs hge
            subst this
            rw [hi] at hij; cases hij
            rcases hs with ⟨n, hn⟩ | ⟨n, hn⟩ <;> rw [hk'] at hn <;> cases hn
          have hcA : c < stA.cells.size := (Array.getElem?_eq_some_iff.mp hcv).1
          have hcf := hfinal.grow.2 c hcA hnw
          rw [hcv] at hcf
          refine ⟨some v, hcf, fun y hy => ?_⟩
          cases hy
          have hsz : c < st'.cells.size := (Array.getElem?_eq_some_iff.mp hcf).1
          refine hasType_extend prog (CellsExtend.refl _) _ _ _ _ ?_ (hv st'.cells)
          unfold typeFuel
          have : 2 ≤ st'.cells.size + 1 := by omega
          have := Nat.mul_le_mul_left (prog.types.size + 1) this
          omega
      · cases hrr
      · cases hrr
    · intro c hc
      simp [checkedCopies, hfinal.borrows, hfinal.pending, hfinal.sessions, hfinal.work,
        workCopies] at hc
    · intro item hi
      rw [hfinal.work] at hi; cases hi
    · intro e he
      rw [hfinal.sessions] at he; simp at he
  · exact absurd h₂ (runI_malformed_ne _ _ _ _ _ _ _)

end Fe.Sem.Frames
