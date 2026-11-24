import Fe.Sem.Theory.FramePreservation.Sessions

/-!
# Preservation for `enter`

`enter` builds the frame of a call: fresh cells for the local slots and owned parameters, the
caller's places for the providers (or a fresh root object), and the inputs bound from the
arguments and effects, a value for an access materialized in a fresh cell, a snapshot view a
projection copies for its session in a fresh cell.

`enter_typed`: from a store without a violation (`CellsOk`), arguments of the parameters' types
(`ArgsTyped`, `argTypes`' check, by input), effect places of the types the callee reads or roots
them at (`EffectsTyped`), loads of typed references giving typed values (`LoadTyped`, the codecs'
law), the root object of its type (`EmptyValueTyped`), and inputs bound in roots only in local
slots and owned parameters (`InputRootsFresh`, which `check_inputRoots` gives), the frame
`enter` returns has no violation and runs its function's body (`Frame.ofProgram`), the store
after it extends the one before (`StoreExtend`, so the frames below stay typed) and has no
violation.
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
  | .localSlot _ | .paramPlace _ => some <$> (Ref.cell · []) <$> newCell root.ty none
  | .provider binding =>
    match binding.source with
    | .usesParam _ | .contractField _ => some <$> effect binding.provider
    | .rootProvider =>
      match effects.find? (·.1 == binding.provider) with
      | some (_, r) => pure (some r)
      | none => some <$> (Ref.cell · []) <$>
          newCell root.ty (some (← emptyValue prog (prog.types.size + 1) root.ty))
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
        pure (.ref (.cell (← newCell target (some (← loadRef prog host r target))) []))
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
    st' = st ∧ s' = s ∧ ∀ (tys : Array TypeId), hasType prog tys (n + 1) ty v = true := by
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

theorem runI_map {α β : Type} (f : α → β) (x : InterpM ρ σ α) (st : InterpState) (r : ρ) (s : σ)
    (b : β) (st' : InterpState) (s' : σ)
    (h : runI (f <$> x) st r s = some (.ok (.ok (b, st'), s'))) :
    ∃ a, runI x st r s = some (.ok (.ok (a, st'), s')) ∧ b = f a := by
  rw [map_eq_pure_bind] at h
  obtain ⟨a, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
  exact ⟨a, h₁, rfl⟩

/-- The root object of a type is of it. -/
def EmptyValueTyped (prog : Program) : Prop :=
  ∀ (ty : TypeId) (v : Value), (∃ (st : InterpState) (r : ρ) (s : σ) (st' : InterpState) (s' : σ),
    runI (emptyValue prog (prog.types.size + 1) ty) st r s = some (.ok (.ok (v, st'), s'))) →
    ∀ tys, Typed prog tys ty v

/-- A cell reference to a cell of the type. -/
theorem refTyped_cell {prog : Program} {tys : Array TypeId} {c : Nat} {ty : TypeId}
    (h : tys[c]? = some ty) : RefTyped prog tys ty (.cell c []) := by
  simp [RefTyped, refHasType, h, cellPathTy]

/-- A reference of an access's target is a value of the access. -/
theorem typed_ref {prog : Program} {tys : Array TypeId} {ty target : TypeId} {info : TypeInfo}
    {k : CapabilityKind} (hi : prog.types[ty]? = some info) (hk : info.kind = .capability k target)
    {r : Ref} (h : RefTyped prog tys target r) : Typed prog tys ty (.ref r) := by
  obtain ⟨_, kind, _⟩ := info
  simp only at hk; subst hk
  simp only [Typed, typeFuel, hasType, hi]
  exact h

/-- The location `enter` gave `root`: a cell of the root's type (a local slot, an owned
    parameter, a root object), the caller's effect argument for its provider, or none. -/
def RootRel (effects : Array (Nat × Ref)) (tys : Array TypeId) (root : RootInfo)
    (res : Option Ref) : Prop :=
  match root.kind with
  | .localSlot _ | .paramPlace _ => ∃ c, res = some (.cell c []) ∧ tys[c]? = some root.ty
  | .provider b =>
    (∃ p, effects.find? (·.1 == b.provider) = some p ∧ res = some p.2) ∨
    (∃ c, res = some (.cell c []) ∧ tys[c]? = some root.ty)
  | .temporary _ | .capabilityRepresentation _ => res = none

theorem RootRel.mono {effects : Array (Nat × Ref)} {tys tys' : Array TypeId} {root : RootInfo}
    {res : Option Ref} (h : RootRel effects tys root res) (hc : TysExtend tys tys') :
    RootRel effects tys' root res := by
  rcases hk : root.kind with _ | _ | b | _ | _ <;> simp only [RootRel, hk] at h ⊢
  · obtain ⟨c, h1, h2⟩ := h; exact ⟨c, h1, hc _ _ h2⟩
  · obtain ⟨c, h1, h2⟩ := h; exact ⟨c, h1, hc _ _ h2⟩
  · rcases h with h | ⟨c, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨c, h1, hc _ _ h2⟩
  · exact h
  · exact h

/-- A fresh cell of type `ty` holding `x`. -/
theorem newCell_cell_run (prog : Program) (ty : TypeId) (x : Option Value) (st : InterpState)
    (r : ρ) (s : σ) (res : Option Ref) (st' : InterpState) (s' : σ)
    (hx : ∀ v, x = some v → Typed prog st.tys ty v) (hok : CellsOk prog st)
    (h : runI (some <$> (Ref.cell · []) <$> newCell ty x) st r s = some (.ok (.ok (res, st'), s'))) :
    (∃ c, res = some (.cell c []) ∧ st'.tys[c]? = some ty) ∧ StoreExtend st st' ∧
      CellsOk prog st' ∧ s' = s := by
  obtain ⟨ref, h₁, rfl⟩ := runI_map _ _ _ _ _ _ _ _ h
  obtain ⟨c, h₂, rfl⟩ := runI_map _ _ _ _ _ _ _ _ h₁
  have hext := newCell_extend _ _ _ _ _ _ _ _ h₂
  have hok' := newCell_cellsOk prog _ _ _ _ _ _ _ _ hok hx h₂
  obtain ⟨rfl, -, htys, rfl⟩ := newCell_run _ _ _ _ _ _ _ _ h₂
  refine ⟨⟨_, rfl, ?_⟩, hext, hok', rfl⟩
  rw [htys, ← hok.1]; simp

/-- One root. -/
theorem enterRoot_run (prog : Program) (hempty : EmptyValueTyped (ρ := ρ) (σ := σ) prog)
    (name : String) (effects : Array (Nat × Ref))
    (root : RootInfo) (st : InterpState) (r : ρ) (s : σ) (res : Option Ref) (st' : InterpState)
    (s' : σ) (hok : CellsOk prog st)
    (h : runI (enterRoot prog name effects root) st r s = some (.ok (.ok (res, st'), s'))) :
    RootRel effects st'.tys root res ∧ StoreExtend st st' ∧ CellsOk prog st' ∧ s' = s := by
  unfold enterRoot at h
  simp only at h
  rcases hk : root.kind with name' | param | b | v | v <;> simp only [hk] at h
  · obtain ⟨hc, hext, hok', rfl⟩ := newCell_cell_run prog _ _ _ _ _ _ _ _ (fun _ h => by cases h)
      hok h
    simp only [RootRel, hk]
    exact ⟨hc, hext, hok', trivial⟩
  · obtain ⟨hc, hext, hok', rfl⟩ := newCell_cell_run prog _ _ _ _ _ _ _ _ (fun _ h => by cases h)
      hok h
    simp only [RootRel, hk]
    exact ⟨hc, hext, hok', trivial⟩
  · simp only [RootRel, hk]
    split at h
    · obtain ⟨ref, h₁, rfl⟩ := runI_map _ _ _ _ _ _ _ _ h
      obtain ⟨hf, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₁
      refine ⟨Or.inl ?_, StoreExtend.refl _, hok, rfl⟩
      cases hp : effects.find? (·.1 == b.provider) with
      | none => simp [hp] at hf
      | some p => simp [hp] at hf; exact ⟨p, rfl, by rw [hf]⟩
    · obtain ⟨ref, h₁, rfl⟩ := runI_map _ _ _ _ _ _ _ _ h
      obtain ⟨hf, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₁
      refine ⟨Or.inl ?_, StoreExtend.refl _, hok, rfl⟩
      cases hp : effects.find? (·.1 == b.provider) with
      | none => simp [hp] at hf
      | some p => simp [hp] at hf; exact ⟨p, rfl, by rw [hf]⟩
    · split at h
      · obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
        rename_i fst r' hp
        exact ⟨Or.inl ⟨(fst, r'), hp, rfl⟩, StoreExtend.refl _, hok, rfl⟩
      · obtain ⟨v, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
        have hv := hempty _ v ⟨_, _, _, _, _, h₁⟩
        obtain ⟨rfl, rfl, -⟩ := emptyValue_typed prog _ _ _ _ _ _ _ _ h₁
        obtain ⟨hc, hext, hok', rfl⟩ := newCell_cell_run prog _ _ _ _ _ _ _ _
          (fun w hw => by cases hw; exact hv _) hok h₂
        exact ⟨Or.inr hc, hext, hok', rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    simp only [RootRel, hk]
    exact ⟨trivial, StoreExtend.refl _, hok, trivial⟩
  · obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    simp only [RootRel, hk]
    exact ⟨trivial, StoreExtend.refl _, hok, trivial⟩

/-- The roots `enter` gives. -/
theorem enterRoots_run (prog : Program) (hempty : EmptyValueTyped (ρ := ρ) (σ := σ) prog)
    (name : String) (effects : Array (Nat × Ref)) :
    ∀ (l : List RootInfo) (st : InterpState) (r : ρ) (s : σ) (rs : List (Option Ref))
      (st' : InterpState) (s' : σ), CellsOk prog st →
      runI (l.mapM (enterRoot prog name effects)) st r s = some (.ok (.ok (rs, st'), s')) →
      s' = s ∧ rs.length = l.length ∧ StoreExtend st st' ∧ CellsOk prog st' ∧
      ∀ (i : Nat) root res, l[i]? = some root → rs[i]? = some res → RootRel effects st'.tys root res
  | [], st, r, s, rs, st', s', hok, h => by
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨rfl, rfl, StoreExtend.refl _, hok, fun i _ _ h => by simp at h⟩
  | root :: l, st, r, s, rs, st', s', hok, h => by
    rw [List.mapM_cons] at h
    obtain ⟨res, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨rs', st₂, s₂, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₄
    obtain ⟨hrel, hext₁, hok₁, rfl⟩ := enterRoot_run prog hempty name effects root st r s res st₁ s₁
      hok h₁
    obtain ⟨hs, hlen, hext₂, hok₂, hrels⟩ :=
      enterRoots_run prog hempty name effects l st₁ r _ rs' st' s' hok₁ h₃
    refine ⟨hs, by simp [hlen], hext₁.trans hext₂, hok₂, ?_⟩
    rintro (_ | i) root' res' hr hres
    · simp at hr hres; subst hr; subst hres
      exact hrel.mono hext₂.1
    · simp at hr hres
      exact hrels i root' res' hr hres

/-! ## The inputs -/

/-- `materialize` keeps a reference, or a value for a non-access, and puts a value for an
    access in a fresh cell of the access's target. -/
theorem materialize_run (prog : Program) (ty : TypeId) (v : Value) (st : InterpState) (r : ρ)
    (s : σ) (v' : Value) (st' : InterpState) (s' : σ)
    (h : runI (materialize prog ty v) st r s = some (.ok (.ok (v', st'), s'))) :
    s' = s ∧ ∃ info, prog.types[ty]? = some info ∧
      ((v' = v ∧ st' = st ∧ ((∃ rf, v = .ref rf) ∨ ∀ k target, info.kind ≠ .capability k target)) ∨
       (∃ k target, info.kind = .capability k target ∧ (∀ rf, v ≠ .ref rf) ∧
          ∃ c, v' = .ref (.cell c []) ∧ runI (newCell target (some v)) st r s =
            some (.ok (.ok (c, st'), s)))) := by
  unfold materialize at h
  obtain ⟨info, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨hty, rfl, rfl⟩ := typeInfo_run' _ _ _ _ _ _ _ _ h₁
  split at h₂
  · obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
    exact ⟨rfl, info, hty, Or.inl ⟨rfl, rfl, Or.inl ⟨_, rfl⟩⟩⟩
  · rename_i hk hnot
    obtain ⟨c, st₂, s₂, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₄
    have hs := (newCell_run _ _ _ _ _ _ _ _ h₃).2.2.2
    subst hs
    exact ⟨rfl, info, hty, Or.inr ⟨_, _, hk, fun rf h => hnot rf h, c, rfl, h₃⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
    refine ⟨rfl, info, hty, Or.inl ⟨rfl, rfl, Or.inr fun k t hk => ?_⟩⟩
    rename_i h1 h2
    exact h1 k t hk

theorem typeFuel_succ' (prog : Program) : ∃ k, typeFuel prog = k + 1 := ⟨prog.types.size, rfl⟩

/-- A local slot or an owned parameter: a root inputs may be written into. -/
def IsSlot (info : RootInfo) : Prop :=
  (∃ n, info.kind = .localSlot n) ∨ (∃ p, info.kind = .paramPlace p)

/-- Whether an argument is of a parameter's type: `argTypes`' check, by input. -/
def ArgOk (prog : Program) (tys : Array TypeId) (ty : TypeId) (x : Value) : Prop :=
  match x with
  | .ref _ => Typed prog tys ty x
  | _ => match prog.types[ty]?.map (·.kind) with
    | some (TyKind.capability _ target) => Typed prog tys target x
    | _ => Typed prog tys ty x

theorem ArgOk.extend {prog : Program} {tys tys' : Array TypeId} (h : TysExtend tys tys')
    {ty : TypeId} {x : Value} (hx : ArgOk prog tys ty x) : ArgOk prog tys' ty x := by
  cases x with
  | ref r => exact Typed.extend h hx
  | _ =>
    unfold ArgOk at hx ⊢
    generalize prog.types[ty]?.map (·.kind) = k at hx ⊢
    rcases k with _ | k
    · exact Typed.extend h hx
    · cases k <;> exact Typed.extend h hx

theorem refTyped_of_typed_ref {prog : Program} {tys : Array TypeId} {ty target : TypeId}
    {info : TypeInfo} {k : CapabilityKind} (hi : prog.types[ty]? = some info)
    (hk : info.kind = .capability k target) {r : Ref} (h : ArgOk prog tys ty (.ref r)) :
    RefTyped prog tys target r := by
  obtain ⟨_, kind, _⟩ := info
  simp only at hk; subst hk
  simpa [ArgOk, Typed, typeFuel, hasType, hi] using h

/-- The type of the place an input binds. -/
def inputTy (body : Body) (input : Input) : Option TypeId :=
  match input.target with
  | .value v => body.values[v]?.map (·.ty)
  | .root r => body.roots[r]?.map (·.ty)

/-- The arguments are of the types of the parameters the inputs bind. -/
def ArgsTyped (prog : Program) (tys : Array TypeId) (body : Body) (args : Array Value) : Prop :=
  ∀ input ∈ body.inputs, ∀ index space sc, input.input = .param index space sc →
    ∀ ty, inputTy body input = some ty → ∀ x, args[index]? = some x → ArgOk prog tys ty x

/-- The effect places are references of the types the callee binds or roots them at. -/
def EffectsTyped (prog : Program) (tys : Array TypeId) (body : Body)
    (effects : Array (Nat × Ref)) : Prop :=
  (∀ input ∈ body.inputs, ∀ provider, input.input = .effect provider → ∀ ty,
    inputTy body input = some ty → ∀ p, effects.find? (·.1 == provider) = some p →
      RefTyped prog tys ty p.2) ∧
  (∀ root ∈ body.roots, ∀ b, root.kind = .provider b → ∀ p,
    effects.find? (·.1 == b.provider) = some p → RefTyped prog tys root.ty p.2)

/-- A load through a reference of a type, from a store without a violation, gives a value of
    the type and changes no cell (the codecs' law; for a cell, `get_typed`). -/
def LoadTyped (prog : Program) (host : Host ρ σ) : Prop :=
  ∀ (rf : Ref) (ty : TypeId) (st : InterpState) (r : ρ) (s : σ) (x : Value)
    (st' : InterpState) (s' : σ), CellsOk prog st → RefTyped prog st.tys ty rf →
    runI (loadRef prog host rf ty) st r s = some (.ok (.ok (x, st'), s')) →
    st' = st ∧ Typed prog st.tys ty x

/-- Inputs bound in roots are bound in local slots or owned parameters (`checkWellFormed`). -/
def InputRootsFresh (body : Body) : Prop :=
  ∀ input ∈ body.inputs, ∀ r, input.target = .root r → ∃ info, body.roots[r]? = some info ∧ IsSlot info

theorem argOk_of_typed {prog : Program} {tys : Array TypeId} {ty : TypeId} {x : Value}
    (h : Typed prog tys ty x) : ArgOk prog tys ty x := by
  unfold ArgOk
  split
  · exact h
  · split
    · rename_i hk
      exfalso
      cases hT : prog.types[ty]? with
      | none => simp [hT] at hk
      | some info =>
        simp [hT] at hk
        obtain ⟨_, kind, _⟩ := info
        simp only at hk; subst hk
        simp only [Typed, typeFuel] at h
        cases x <;> simp_all [hasType]
    · exact h

/-- What `enter` keeps of the frame it builds while it binds the inputs. -/
structure InputInv (prog : Program) (fn : FuncId) (body : Body) (rs : Array (Option Ref)) (st0 : InterpState)
    (fr : Frame) (st : InterpState) : Prop where
  hbody : fr.body = body
  hfunc : fr.func = fn
  roots : ∀ (i : Nat) (ref : Ref), fr.roots[i]? = some (some ref) → rs[i]? = some (some ref)
  borrows : fr.borrows = #[]
  pending : fr.pending = none
  sessions : fr.sessions = #[]
  work : fr.work = []
  ext : StoreExtend st0 st
  cells : CellsOk prog st
  env : EnvOk prog st.tys fr

/-- The value an input binds, before `materialize`. -/
def RawOk (prog : Program) (a b : InterpState) (ty : TypeId) (v : Value) : Prop :=
  StoreExtend a b ∧ CellsOk prog b ∧ ArgOk prog b.tys ty v

/-- `materialize` of a raw input gives a value of its type. -/
theorem materialize_good (prog : Program) (ty : TypeId) (v : Value) (st : InterpState)
    (hok : CellsOk prog st) (harg : ArgOk prog st.tys ty v) (r : ρ) (s : σ)
    (x : Value) (st' : InterpState) (s' : σ)
    (h : runI (materialize prog ty v) st r s = some (.ok (.ok (x, st'), s'))) :
    StoreExtend st st' ∧ CellsOk prog st' ∧ Typed prog st'.tys ty x := by
  obtain ⟨-, info, hinfo, hm⟩ := materialize_run prog ty v st r s x st' s' h
  rcases hm with ⟨rfl, rfl, hcase⟩ | ⟨k, target, hk, hnot, c, rfl, hc⟩
  · refine ⟨StoreExtend.refl _, hok, ?_⟩
    rcases hcase with ⟨rf, rfl⟩ | hnc
    · exact harg
    · unfold ArgOk at harg
      split at harg
      · exact harg
      · rw [hinfo] at harg
        simp only [Option.map_some] at harg
        split at harg
        · rename_i hkk; simp only [Option.some.injEq] at hkk; exact absurd hkk (hnc _ _)
        · exact harg
  · have hv : Typed prog st.tys target v := by
      unfold ArgOk at harg
      split at harg
      · rename_i rf; exact absurd rfl (hnot rf)
      · rw [hinfo] at harg
        simp only [Option.map_some, hk] at harg
        exact harg
    have hext := newCell_extend _ _ _ _ _ _ _ _ hc
    have hok' := newCell_cellsOk prog _ _ _ _ _ _ _ _ hok (fun w hw => by cases hw; exact hv) hc
    obtain ⟨rfl, -, htys, -⟩ := newCell_run _ _ _ _ _ _ _ _ hc
    refine ⟨hext, hok', typed_ref hinfo hk (refTyped_cell ?_)⟩
    rw [htys, ← hok.1]; simp

/-- An input bound to a value. -/
theorem input_value_tail (prog : Program) (fn : FuncId) (body : Body) (rs : Array (Option Ref))
    (st0 : InterpState) (fr : Frame) (a : InterpState) (hinv : InputInv prog fn body rs st0 fr a)
    (ty : TypeId) (v : Value) (value : ValueId) (hty : body.values[value]?.map (·.ty) = some ty)
    (st₂ : InterpState) (hraw : RawOk prog a st₂ ty v) (r : ρ) (s : σ) (fr' : Frame)
    (st' : InterpState) (s' : σ)
    (h : runI (do let x ← materialize prog ty v; fr.define value x) st₂ r s =
      some (.ok (.ok (fr', st'), s'))) :
    InputInv prog fn body rs st0 fr' st' := by
  obtain ⟨hext₁, hok₂, harg⟩ := hraw
  obtain ⟨x, st₃, s₃, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨hext₂, hok₃, hx⟩ := materialize_good prog ty v st₂ hok₂ harg r s x st₃ s₃ h₁
  obtain ⟨hv, rfl, rfl, rfl⟩ := define_run _ _ _ _ _ _ _ _ _ h₂
  have hext := hext₁.trans hext₂
  exact {
    hbody := hinv.hbody
    hfunc := hinv.hfunc
    roots := fun i ref hr => hinv.roots i ref (defined_roots fr value x hv i ref hr)
    borrows := hinv.borrows
    pending := hinv.pending
    sessions := hinv.sessions
    work := hinv.work
    ext := hinv.ext.trans hext
    cells := hok₃
    env := fun i y info he hi => by
      simp only [Frame.defined, Array.getElem?_set] at he
      split at he
      · rename_i hiv
        subst hiv
        simp only [Option.some.injEq] at he
        subst he
        have hi' : body.values[value]? = some info := by rw [← hinv.hbody]; exact hi
        rw [hi'] at hty
        simp only [Option.map_some, Option.some.injEq] at hty
        rw [hty]; exact hx
      · exact (hinv.env i y info he hi).extend hext.1 }

/-- An input bound in a root's cell. -/
theorem input_root_tail (prog : Program) (fn : FuncId) (body : Body) (rs : Array (Option Ref))
    (st0 : InterpState)
    (hslots : ∀ (i c : Nat) (info : RootInfo), rs[i]? = some (some (.cell c [])) →
      body.roots[i]? = some info → IsSlot info → st0.tys[c]? = some info.ty)
    (fr : Frame) (a : InterpState) (hinv : InputInv prog fn body rs st0 fr a)
    (ty : TypeId) (v : Value) (root : RootId) (info : RootInfo)
    (hinfo : body.roots[root]? = some info) (hslot : IsSlot info) (hty : info.ty = ty)
    (st₂ : InterpState) (hraw : RawOk prog a st₂ ty v) (r : ρ) (s : σ) (fr' : Frame)
    (st' : InterpState) (s' : σ)
    (h : runI (match fr.roots[root]? with
      | some (some (Ref.cell cell [])) => do
        let x ← materialize prog ty v
        writeCell cell [] x
        pure fr
      | _ => malformed "input root with no cell") st₂ r s = some (.ok (.ok (fr', st'), s'))) :
    InputInv prog fn body rs st0 fr' st' := by
  obtain ⟨hext₁, hok₂, harg⟩ := hraw
  split at h
  · rename_i c hc
    obtain ⟨x, st₃, s₃, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨hext₂, hok₃, hx⟩ := materialize_good prog ty v st₂ hok₂ harg r s x st₃ s₃ h₁
    obtain ⟨u, st₄, s₄, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₄
    have hext := (hinv.ext.trans hext₁).trans hext₂
    have hct : st₃.tys[c]? = some ty := by
      rw [← hty]; exact hext.1 _ _ (hslots root c info (hinv.roots root _ hc) hinfo hslot)
    obtain ⟨hext₃, hok₄⟩ := writeCell_whole_ok prog c x st₃ r s₃ st' s' u hok₃
      (fun t ht => by rw [hct] at ht; cases ht; exact hx) h₃
    exact { hinv with
      ext := hext.trans hext₃
      cells := hok₄
      env := fun i y info' he hi =>
        (hinv.env i y info' he hi).extend ((hext₁.trans hext₂).trans hext₃).1 }
  · exact absurd h (runI_malformed_ne _ _ _ _ _ _ _)

theorem enterInput_step (prog : Program) (host : Host ρ σ) (name : String) (args : Array Value)
    (effects : Array (Nat × Ref)) (fn : FuncId) (body : Body) (rs : Array (Option Ref)) (st0 : InterpState)
    (input : Input) (hin : input ∈ body.inputs)
    (hslots : ∀ (i c : Nat) (info : RootInfo), rs[i]? = some (some (.cell c [])) →
      body.roots[i]? = some info → IsSlot info → st0.tys[c]? = some info.ty)
    (hargs : ArgsTyped prog st0.tys body args) (heffs : EffectsTyped prog st0.tys body effects)
    (hload : LoadTyped prog host) (hfresh : InputRootsFresh body)
    (fr : Frame) (st : InterpState) (r : ρ) (s : σ) (fr' : Frame) (st' : InterpState) (s' : σ)
    (hinv : InputInv prog fn body rs st0 fr st)
    (h : runI (enterInput prog host name args effects body fr input) st r s =
      some (.ok (.ok (fr', st'), s'))) :
    InputInv prog fn body rs st0 fr' st' := by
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
      have hok := (hargs _ hin index space sc rfl _ hty arg harg).extend hinv.ext.1
      split at h₆
      · rw [pure_bind] at h₆
        exact input_value_tail prog fn body rs st0 fr _ hinv _ _ value htail _ (⟨StoreExtend.refl _, hinv.cells, hok⟩) r _ fr' st' s' h₆
      · rw [pure_bind] at h₆
        exact input_value_tail prog fn body rs st0 fr _ hinv _ _ value htail _ (⟨StoreExtend.refl _, hinv.cells, hok⟩) r _ fr' st' s' h₆
      · rename_i rf _ _
        obtain ⟨tinfo, st₄, s₄, h₇, h₈⟩ := runI_bind _ _ _ _ _ _ _ _ h₆
        obtain ⟨hinfo, rfl, rfl⟩ := typeInfo_run' _ _ _ _ _ _ _ _ h₇
        split at h₈
        · rename_i k target hk
          obtain ⟨y, st₅, s₅, h₉, h₁₀⟩ := runI_bind _ _ _ _ _ _ _ _ h₈
          have href := refTyped_of_typed_ref hinfo hk hok
          obtain ⟨rfl, hy⟩ := hload rf target _ r _ y st₅ s₅ hinv.cells href h₉
          obtain ⟨c, st₆, s₆, h₁₁, h₁₂⟩ := runI_bind _ _ _ _ _ _ _ _ h₁₀
          have hext := newCell_extend _ _ _ _ _ _ _ _ h₁₁
          have hok' := newCell_cellsOk prog _ _ _ _ _ _ _ _ hinv.cells (fun w hw => by cases hw; exact hy) h₁₁
          have hcs := hinv.cells.1
          obtain ⟨rfl, -, htys, rfl⟩ := newCell_run _ _ _ _ _ _ _ _ h₁₁
          rw [pure_bind] at h₁₂
          exact input_value_tail prog fn body rs st0 fr _ hinv _ _ value htail _ (⟨hext, hok', argOk_of_typed (typed_ref hinfo hk (refTyped_cell (by rw [htys, ← hcs]; simp)))⟩) r _ fr' st' s' h₁₂
        · exact absurd h₈ (runI_throw_bind_ne' _ _ _ _ _ _ _ _)
      · rw [pure_bind] at h₆
        exact input_value_tail prog fn body rs st0 fr _ hinv _ _ value htail _ (⟨StoreExtend.refl _, hinv.cells, hok⟩) r _ fr' st' s' h₆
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
      have href := (heffs.1 _ hin provider rfl _ hty p hp).extend hinv.ext.1
      obtain ⟨v, st₄, s₄, h₇, h₈⟩ := runI_bind _ _ _ _ _ _ _ _ h₆
      obtain ⟨rfl, hy⟩ := hload p.2 _ _ r _ v st₄ s₄ hinv.cells href h₇
      exact input_value_tail prog fn body rs st0 fr _ hinv _ _ value htail _ (⟨StoreExtend.refl _, hinv.cells, argOk_of_typed hy⟩) r _ fr' st' s' h₈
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
      have hok := (hargs _ hin index space sc rfl _ hty arg harg).extend hinv.ext.1
      split at h₆
      · rw [pure_bind] at h₆
        exact input_root_tail prog fn body rs st0 hslots fr _ hinv _ _ root info hi hslot rfl _ (⟨StoreExtend.refl _, hinv.cells, hok⟩) r _ fr' st' s' h₆
      · rw [pure_bind] at h₆
        exact input_root_tail prog fn body rs st0 hslots fr _ hinv _ _ root info hi hslot rfl _ (⟨StoreExtend.refl _, hinv.cells, hok⟩) r _ fr' st' s' h₆
      · rename_i rf _ _
        obtain ⟨tinfo, st₄, s₄, h₇, h₈⟩ := runI_bind _ _ _ _ _ _ _ _ h₆
        obtain ⟨hinfo, rfl, rfl⟩ := typeInfo_run' _ _ _ _ _ _ _ _ h₇
        split at h₈
        · rename_i k target hk
          obtain ⟨y, st₅, s₅, h₉, h₁₀⟩ := runI_bind _ _ _ _ _ _ _ _ h₈
          have href := refTyped_of_typed_ref hinfo hk hok
          obtain ⟨rfl, hy⟩ := hload rf target _ r _ y st₅ s₅ hinv.cells href h₉
          obtain ⟨c, st₆, s₆, h₁₁, h₁₂⟩ := runI_bind _ _ _ _ _ _ _ _ h₁₀
          have hext := newCell_extend _ _ _ _ _ _ _ _ h₁₁
          have hok' := newCell_cellsOk prog _ _ _ _ _ _ _ _ hinv.cells (fun w hw => by cases hw; exact hy) h₁₁
          have hcs := hinv.cells.1
          obtain ⟨rfl, -, htys, rfl⟩ := newCell_run _ _ _ _ _ _ _ _ h₁₁
          rw [pure_bind] at h₁₂
          exact input_root_tail prog fn body rs st0 hslots fr _ hinv _ _ root info hi hslot rfl _ (⟨hext, hok', argOk_of_typed (typed_ref hinfo hk (refTyped_cell (by rw [htys, ← hcs]; simp)))⟩) r _ fr' st' s' h₁₂
        · exact absurd h₈ (runI_throw_bind_ne' _ _ _ _ _ _ _ _)
      · rw [pure_bind] at h₆
        exact input_root_tail prog fn body rs st0 hslots fr _ hinv _ _ root info hi hslot rfl _ (⟨StoreExtend.refl _, hinv.cells, hok⟩) r _ fr' st' s' h₆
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
      have href := (heffs.1 _ hin provider rfl _ hty p hp).extend hinv.ext.1
      obtain ⟨v, st₄, s₄, h₇, h₈⟩ := runI_bind _ _ _ _ _ _ _ _ h₆
      obtain ⟨rfl, hy⟩ := hload p.2 _ _ r _ v st₄ s₄ hinv.cells href h₇
      exact input_root_tail prog fn body rs st0 hslots fr _ hinv _ _ root info hi hslot rfl _ (⟨StoreExtend.refl _, hinv.cells, argOk_of_typed hy⟩) r _ fr' st' s' h₈

theorem enterInputs_run (prog : Program) (host : Host ρ σ) (name : String) (args : Array Value)
    (effects : Array (Nat × Ref)) (fn : FuncId) (body : Body) (rs : Array (Option Ref)) (st0 : InterpState)
    (hslots : ∀ (i c : Nat) (info : RootInfo), rs[i]? = some (some (.cell c [])) →
      body.roots[i]? = some info → IsSlot info → st0.tys[c]? = some info.ty)
    (hargs : ArgsTyped prog st0.tys body args) (heffs : EffectsTyped prog st0.tys body effects)
    (hload : LoadTyped prog host) (hfresh : InputRootsFresh body) :
    ∀ (l : List Input), (∀ i ∈ l, i ∈ body.inputs) →
      ∀ (fr : Frame) (st : InterpState) (r : ρ) (s : σ) (fr' : Frame) (st' : InterpState) (s' : σ),
      InputInv prog fn body rs st0 fr st →
      runI (l.foldlM (enterInput prog host name args effects body) fr) st r s =
        some (.ok (.ok (fr', st'), s')) →
      InputInv prog fn body rs st0 fr' st'
  | [], _, fr, st, r, s, fr', st', s', hinv, h => by
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact hinv
  | input :: l, hl, fr, st, r, s, fr', st', s', hinv, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨fr₁, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
    have hinv₁ := enterInput_step prog host name args effects fn body rs st0 input
      (hl input (List.mem_cons_self ..)) hslots hargs heffs hload hfresh fr st r s fr₁ st₁ s₁ hinv h₁
    exact enterInputs_run prog host name args effects fn body rs st0 hslots hargs heffs hload hfresh
      l (fun i hi => hl i (List.mem_cons_of_mem _ hi)) fr₁ st₁ r s₁ fr' st' s' hinv₁ h₂

/-- `enter` builds a frame without a violation that runs its function's body; the store after it
    extends the one before and has no violation, so the frames below stay typed
    (`violation_extend`). -/
theorem enter_typed (prog : Program) (host : Host ρ σ) (func : FuncId) (args : Array Value)
    (effects : Array (Nat × Ref)) (st : InterpState) (r : ρ) (s : σ) (fr' : Frame)
    (st' : InterpState) (s' : σ)
    (hcells : CellsOk prog st)
    (hbody : ∀ f owner projection dropImpl result body, prog.funcs[func]? = some f →
      f.kind = .body owner projection dropImpl result body →
      ArgsTyped prog st.tys body args ∧ EffectsTyped prog st.tys body effects ∧
        InputRootsFresh body)
    (hload : LoadTyped prog host) (hempty : EmptyValueTyped (ρ := ρ) (σ := σ) prog)
    (h : runI (enter prog host func args effects) st r s = some (.ok (.ok (fr', st'), s'))) :
    StoreExtend st st' ∧ CellsOk prog st' ∧ FrameOk prog st' 1023 fr' ∧
      Frame.ofProgram prog 1024 fr' := by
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
    obtain ⟨rfl, hlen, hextA, hokA, hrels⟩ := enterRoots_run prog hempty f.name effects
      body.roots.toList st r s rl stA sA hcells h₃'
    obtain ⟨fr₁, st₂, s₂, h₅, h₆⟩ := runI_bind _ _ _ _ _ _ _ _ h₄
    obtain ⟨flags, rfl, hst₂, hs₂⟩ := applyFlags_run _ _ _ _ _ _ _ _ h₅
    rw [hst₂, hs₂, ← Array.foldlM_toList] at h₆
    have hrel : ∀ (i : Nat) (info : RootInfo) (res : Option Ref), body.roots[i]? = some info →
        rl.toArray[i]? = some res → RootRel effects stA.tys info res :=
      fun i info res hi hres => hrels i info res (by simpa using hi) (by simpa using hres)
    have hslots : ∀ (i c : Nat) (info : RootInfo), rl.toArray[i]? = some (some (.cell c [])) →
        body.roots[i]? = some info → IsSlot info → stA.tys[c]? = some info.ty := by
      intro i c info hr hi hs
      have := hrel i info _ hi hr
      rcases hs with ⟨n, hk'⟩ | ⟨n, hk'⟩ <;> simp only [RootRel, hk'] at this <;>
      · obtain ⟨c', h1, h2⟩ := this
        cases h1
        exact h2
    have hinit : InputInv prog func body rl.toArray stA { enterFrame func body rl.toArray with flags } stA :=
      { hbody := rfl
        hfunc := rfl
        roots := fun _ _ h => h
        borrows := rfl
        pending := rfl
        sessions := rfl
        work := rfl
        ext := StoreExtend.refl _
        cells := hokA
        env := fun i x info he _ => by simp [enterFrame, Array.getElem?_replicate] at he }
    have hfinal := enterInputs_run prog host f.name args effects func body rl.toArray stA hslots
      (fun input hin index space sc hk ty hty x hx =>
        (hargs input hin index space sc hk ty hty x hx).extend hextA.1)
      ⟨fun input hin p hp ty hty q hq => (heffs.1 input hin p hp ty hty q hq).extend hextA.1,
        fun root hroot b hb q hq => (heffs.2 root hroot b hb q hq).extend hextA.1⟩
      hload hfresh body.inputs.toList (fun i hi => by simpa using hi) _ stA r sA fr' st' s'
      hinit h₆
    have hext : StoreExtend st st' := hextA.trans hfinal.ext
    refine ⟨hext, hfinal.cells, ?_, ?_⟩
    · have hb := hfinal.hbody
      refine { env := hfinal.env, roots := ?_, copies := ?_, work := ?_, sessions := ?_ }
      · intro i ref info hr hi
        rw [hb] at hi
        have hrs := hfinal.roots i _ hr
        have hrr := hrel i info _ hi hrs
        rcases hk' : info.kind with n | n | b | v | v <;> simp only [RootRel, hk'] at hrr
        · obtain ⟨c, hcr, hc⟩ := hrr
          cases hcr
          exact refTyped_cell (hfinal.ext.1 _ _ hc)
        · obtain ⟨c, hcr, hc⟩ := hrr
          cases hcr
          exact refTyped_cell (hfinal.ext.1 _ _ hc)
        · rcases hrr with ⟨p, hp, hpr⟩ | ⟨c, hpr, hc⟩
          · have hmem : info ∈ body.roots := Array.mem_of_getElem? hi
            have := heffs.2 info hmem b hk' p hp
            rw [← Option.some.inj hpr] at this
            exact this.extend hext.1
          · cases hpr
            exact refTyped_cell (hfinal.ext.1 _ _ hc)
        · cases hrr
        · cases hrr
      · intro c hc
        simp [checkedCopies, hfinal.borrows, hfinal.pending, hfinal.sessions, hfinal.work,
          workCopies] at hc
      · intro item hi
        rw [hfinal.work] at hi; cases hi
      · intro e he
        rw [hfinal.sessions] at he; simp at he
    · -- The frame runs the body of its function, and suspends no session.
      have hfunc : fr'.func = func := hfinal.hfunc
      unfold Frame.ofProgram
      refine ⟨⟨f, owner, projection, dropImpl, result, by rw [hfunc]; exact hf, by
        rw [hfinal.hbody]; exact hk⟩, ?_⟩
      intro e he
      rw [hfinal.sessions] at he; simp at he
  · exact absurd h₂ (runI_malformed_ne _ _ _ _ _ _ _)

end Fe.Sem.Frames
