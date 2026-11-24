import Fe.Sem.Theory.FramePreservation.Cells

/-!
# Preservation for `jump`

`jump` passes a successor's arguments as the parameters of its block: the frame stays without
a violation (`jump_frameOk`) if the arguments are of their parameters' types
(`SuccessorTyped`, what `BodyCtx.successor` checks), and it changes neither the interpreter's
nor the host's state (`jump_stateFree`).

`StateFree x`: a successful run of `x` leaves both states as they were.
-/

set_option linter.unusedSimpArgs false

namespace Fe.Sem.Frames

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- A successful run of `x` changes neither the interpreter's state nor the host's. -/
def StateFree {α : Type} (x : InterpM ρ σ α) : Prop :=
  ∀ (st : InterpState) (r : ρ) (s : σ) (a : α) (st' : InterpState) (s' : σ),
    runI x st r s = some (.ok (.ok (a, st'), s')) → st' = st ∧ s' = s

namespace StateFree

theorem pure' {α : Type} (a : α) : StateFree (pure a : InterpM ρ σ α) := by
  intro st r s b st' s' h
  obtain ⟨-, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
  exact ⟨rfl, rfl⟩

theorem bind' {α β : Type} {x : InterpM ρ σ α} {f : α → InterpM ρ σ β} (hx : StateFree x)
    (hf : ∀ a, StateFree (f a)) : StateFree (x >>= f) := by
  intro st r s b st' s' h
  obtain ⟨a, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨rfl, rfl⟩ := hx _ _ _ _ _ _ h₁
  exact hf a _ _ _ _ _ _ h₂

theorem throw' {α : Type} (e : SpecError) : StateFree (throwThe SpecError e : InterpM ρ σ α) := by
  intro st r s b st' s' h
  simp [runI, throwThe, MonadExceptOf.throw, StateT.run, ExceptT.run, ReaderT.run, StateT.lift,
    ExceptT.mk, pure, ReaderT.pure, StateT.pure, ExceptT.pure, bind, StateT.bind, ExceptT.bind,
    ExceptT.bindCont, ReaderT.bind, Option.bind, throw, liftM, monadLift, MonadLift.monadLift] at h

theorem _root_.Fe.Sem.runI_throw_bind_ne' {α β : Type} (e : SpecError) (f : α → InterpM ρ σ β)
    (st st' : InterpState) (r : ρ) (s s' : σ) (b : β) :
    runI ((throwThe SpecError e : InterpM ρ σ α) >>= f) st r s ≠ some (.ok (.ok (b, st'), s')) := by
  intro h
  obtain ⟨_, _, _, h₁, _⟩ := runI_bind _ _ _ _ _ _ _ _ h
  simp [runI, throwThe, MonadExceptOf.throw, StateT.run, ExceptT.run, ReaderT.run, StateT.lift,
    ExceptT.mk, pure, ReaderT.pure, StateT.pure, ExceptT.pure, bind, StateT.bind, ExceptT.bind,
    ExceptT.bindCont, ReaderT.bind, Option.bind, throw, liftM, monadLift, MonadLift.monadLift] at h₁

theorem malformed' {α : Type} (w : String) : StateFree (malformed w : InterpM ρ σ α) :=
  throw' _

theorem expectSome' {α : Type} (w : String) (o : Option α) :
    StateFree (expectSome w o : InterpM ρ σ α) := by
  cases o
  · exact malformed' _
  · exact pure' _

theorem map' {α β : Type} {x : InterpM ρ σ α} (f : α → β) (hx : StateFree x) :
    StateFree (f <$> x) := by
  rw [map_eq_pure_bind]
  exact bind' hx fun _ => pure' _

theorem value' (fr : Frame) (v : ValueId) : StateFree (fr.value v : InterpM ρ σ Value) := by
  intro st r s a st' s' h
  obtain ⟨-, h1, h2⟩ := value_run _ _ _ _ _ _ _ _ h
  exact ⟨h1, h2⟩

theorem foldlM' {α β : Type} {f : β → α → InterpM ρ σ β} (hf : ∀ b a, StateFree (f b a)) :
    ∀ (l : List α) (init : β), StateFree (l.foldlM f init)
  | [], _ => pure' _
  | a :: l, init => by
    rw [List.foldlM_cons]
    exact bind' (hf init a) fun b => foldlM' hf l b

theorem listMapM' {α β : Type} {f : α → InterpM ρ σ β} (hf : ∀ a, StateFree (f a)) :
    ∀ l : List α, StateFree (l.mapM f)
  | [] => pure' _
  | a :: l => by
    rw [List.mapM_cons]
    exact bind' (hf a) fun _ => bind' (listMapM' hf l) fun _ => pure' _

end StateFree

/-! ## `Frame.define` and `Frame.applyFlags` -/

/-- The frame `Frame.define` gives. -/
def _root_.Fe.Sem.Frame.defined (fr : Frame) (v : ValueId) (x : Value) (h : v < fr.env.size) : Frame :=
  { fr with
    env := fr.env.set v (some x) h,
    roots := (fr.roots.zip fr.body.roots).map fun (r, info) =>
      match info.kind with
      | .temporary source | .capabilityRepresentation source => if source == v then none else r
      | _ => r }

theorem define_run (fr : Frame) (v : ValueId) (x : Value) (st : InterpState) (r : ρ) (s : σ)
    (fr' : Frame) (st' : InterpState) (s' : σ)
    (h : runI (fr.define v x) st r s = some (.ok (.ok (fr', st'), s'))) :
    ∃ hv, fr' = fr.defined v x hv ∧ st' = st ∧ s' = s := by
  unfold Frame.define at h
  split at h
  · rename_i hv
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨hv, rfl, rfl, rfl⟩
  · obtain ⟨-, -⟩ := StateFree.malformed' (ρ := ρ) (σ := σ) (α := Frame) _ _ _ _ _ _ _ h
    exact absurd h (by
      simp [runI, malformed, throwThe, MonadExceptOf.throw, StateT.run, ExceptT.run, ReaderT.run,
        StateT.lift, ExceptT.mk, pure, ReaderT.pure, StateT.pure, ExceptT.pure, bind, StateT.bind,
        ExceptT.bind, ExceptT.bindCont, ReaderT.bind, Option.bind, throw, liftM, monadLift,
        MonadLift.monadLift])

theorem define_stateFree (fr : Frame) (v : ValueId) (x : Value) :
    StateFree (fr.define v x : InterpM ρ σ Frame) := by
  intro st r s a st' s' h
  obtain ⟨-, -, h1, h2⟩ := define_run _ _ _ _ _ _ _ _ _ h
  exact ⟨h1, h2⟩

/-- The roots of a defined frame are those of the frame, or none. -/
theorem defined_roots (fr : Frame) (v : ValueId) (x : Value) (hv : v < fr.env.size) (i : Nat)
    (ref : Ref) (h : (fr.defined v x hv).roots[i]? = some (some ref)) :
    fr.roots[i]? = some (some ref) := by
  simp only [Frame.defined, Array.getElem?_map] at h
  cases hz : (fr.roots.zip fr.body.roots)[i]? with
  | none => simp [hz] at h
  | some p =>
    obtain ⟨r0, info⟩ := p
    obtain ⟨hr, -⟩ := Array.getElem?_zip_eq_some.mp hz
    rw [hr]
    simp only [hz, Option.map_some, Option.some.injEq] at h
    split at h
    · split at h
      · simp at h
      · exact congrArg some h
    · split at h
      · simp at h
      · exact congrArg some h
    · exact congrArg some h

/-- `itemValues` reads only the frame's body. -/
theorem itemValues_body (prog : Program) {fr fr' : Frame} (h : fr'.body = fr.body) (item : Item) :
    itemValues prog fr' item = itemValues prog fr item := by
  cases item <;> simp [itemValues, h]

/-- A frame with the same body, cells and lane copies, and fewer roots and work items, has no
    violation if the frame has none. -/
theorem FrameOk.of_le {prog : Program} {st₀ : InterpState} {fuel : Nat} {fr fr' : Frame}
    (h : FrameOk prog st₀ fuel fr) (hbody : fr'.body = fr.body)
    (henv : EnvOk prog st₀.tys fr')
    (hroots : ∀ (i : Nat) (ref : Ref), fr'.roots[i]? = some (some ref) → fr.roots[i]? = some (some ref))
    (hcopies : ∀ c ∈ checkedCopies fr', c ∈ checkedCopies fr)
    (hwork : ∀ item ∈ fr'.work, item ∈ fr.work)
    (hsessions : ∀ e ∈ fr'.sessions, e ∈ fr.sessions) : FrameOk prog st₀ fuel fr' where
  env := henv
  roots := fun i id info hr hi => h.roots i id info (hroots i _ hr) (hbody ▸ hi)
  copies := fun c hc => h.copies c (hcopies c hc)
  work := fun item hi => by
    have := h.work item (hwork item hi)
    exact ⟨fun p hp => this.1 p (by rwa [itemValues_body prog hbody] at hp), this.2⟩
  sessions := fun e he => h.sessions e (hsessions e he)

theorem FrameOk.defined {prog : Program} {st₀ : InterpState} {fuel : Nat} {fr : Frame}
    (h : FrameOk prog st₀ fuel fr) (v : ValueId) (x : Value) (hv : v < fr.env.size)
    (hx : ∀ info, fr.body.values[v]? = some info → Typed prog st₀.tys info.ty x) :
    FrameOk prog st₀ fuel (fr.defined v x hv) := by
  refine h.of_le rfl ?_ (defined_roots fr v x hv) (fun c hc => hc) (fun i hi => hi) (fun e he => he)
  intro i y info he hi
  simp only [Frame.defined, Array.getElem?_set] at he
  split at he
  · rename_i hiv
    subst hiv
    simp only [Option.some.injEq] at he
    subst he
    exact hx info hi
  · exact h.env i y info he hi

theorem applyFlags_run (fr : Frame) (point : DropPoint) (st : InterpState) (r : ρ) (s : σ)
    (fr' : Frame) (st' : InterpState) (s' : σ)
    (h : runI (fr.applyFlags point) st r s = some (.ok (.ok (fr', st'), s'))) :
    ∃ flags, fr' = { fr with flags } ∧ st' = st ∧ s' = s := by
  unfold Frame.applyFlags at h
  split at h
  · obtain ⟨hfr, hst, hs⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨fr'.flags, by subst hfr; cases fr'; rfl, hst, hs⟩
  · obtain ⟨flags, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
    rw [← Array.foldlM_toList] at h₁
    obtain ⟨rfl, rfl⟩ := StateFree.foldlM' (fun flags update => by
      split
      · split
        · exact StateFree.pure' _
        · exact StateFree.malformed' _
      · exact StateFree.pure' _) _ _ _ _ _ _ _ _ h₁
    exact ⟨flags, rfl, rfl, rfl⟩

theorem FrameOk.withFlags {prog : Program} {st₀ : InterpState} {fuel : Nat} {fr : Frame}
    (h : FrameOk prog st₀ fuel fr) (flags : Array Bool) :
    FrameOk prog st₀ fuel { fr with flags } :=
  h.of_le rfl h.env (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)

/-! ## `jump` -/

/-- The arguments of `s` are of the types of its block's parameters (`BodyCtx.successor`). -/
def SuccessorTyped (body : Body) (s : Successor) : Prop :=
  ∀ block, body.blocks[s.block]? = some block →
    ∀ (i : Nat) (param : ValueId) (arg : Operand), block.params[i]? = some param →
      s.args[i]? = some arg → ∀ pinfo, body.values[param]? = some pinfo →
        ∃ ainfo, body.values[arg.value]? = some ainfo ∧ pinfo.ty = ainfo.ty

theorem mapM_value_run (fr : Frame) : ∀ (ops : List Operand) (st : InterpState) (r : ρ) (s : σ)
    (vs : List Value) (st' : InterpState) (s' : σ),
    runI (ops.mapM (fun o => fr.value o.value)) st r s = some (.ok (.ok (vs, st'), s')) →
      (vs.length = ops.length ∧ ∀ (i : Nat) (o : Operand) (v : Value), ops[i]? = some o →
        vs[i]? = some v → fr.env[o.value]? = some (some v)) ∧ st' = st ∧ s' = s
  | [], st, r, s, vs, st', s', h => by
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨⟨rfl, fun i o v _ hv => by simp at hv⟩, rfl, rfl⟩
  | o :: ops, st, r, s, vs, st', s', h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨hv, rfl, rfl⟩ := value_run _ _ _ _ _ _ _ _ h₁
    obtain ⟨vs', st₂, s₂, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₄
    obtain ⟨hall, rfl, rfl⟩ := mapM_value_run fr ops _ _ _ _ _ _ h₃
    refine ⟨⟨by simp [hall.1], ?_⟩, rfl, rfl⟩
    rintro (_ | i) o' v' ho hv'
    · simp at ho hv'; subst ho; subst hv'; exact hv
    · simp at ho hv'; exact hall.2 i o' v' ho hv'

/-- The defines of the parameters: each value defined is of its type. -/
theorem foldl_define_ok (prog : Program) (st₀ : InterpState) (fuel : Nat) :
    ∀ (pairs : List (ValueId × Value)) (fr : Frame) (st : InterpState) (r : ρ) (s : σ)
      (fr' : Frame) (st' : InterpState) (s' : σ),
    FrameOk prog st₀ fuel fr →
    (∀ p ∈ pairs, ∀ info, fr.body.values[p.1]? = some info → Typed prog st₀.tys info.ty p.2) →
    runI (pairs.foldlM (fun fr (param, arg) => fr.define param arg) fr) st r s =
      some (.ok (.ok (fr', st'), s')) →
    FrameOk prog st₀ fuel fr' ∧ fr'.body = fr.body ∧ fr'.sessions = fr.sessions ∧
      fr'.borrows = fr.borrows ∧ fr'.pending = fr.pending ∧ fr'.func = fr.func ∧ st' = st ∧ s' = s
  | [], fr, st, r, s, fr', st', s', hok, _, h => by
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨hok, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | (param, arg) :: pairs, fr, st, r, s, fr', st', s', hok, hty, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨fr₁, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨hv, rfl, rfl, rfl⟩ := define_run _ _ _ _ _ _ _ _ _ h₁
    have hok₁ := hok.defined param arg hv (hty _ (List.mem_cons_self ..))
    obtain ⟨hok', hb, hse, hbo, hpe, hfu, rfl, rfl⟩ := foldl_define_ok prog st₀ fuel pairs _ _ _ _
      _ _ _ hok₁ (fun p hp => hty p (List.mem_cons_of_mem _ hp)) h₂
    exact ⟨hok', hb, hse, hbo, hpe, hfu, rfl, rfl⟩

/-- `jump` keeps a frame without a violation, if the successor's arguments are of their
    parameters' types; the cells and the host are as they were. -/
theorem jump_frameOk (prog : Program) (fuel : Nat) (fr : Frame) (target : Successor)
    (st : InterpState) (r : ρ) (s : σ) (fr' : Frame) (st' : InterpState) (s' : σ)
    (st₀ : InterpState) (hok : FrameOk prog st₀ fuel fr) (hsucc : SuccessorTyped fr.body target)
    (h : runI (jump fr target) st r s = some (.ok (.ok (fr', st'), s'))) :
    FrameOk prog st₀ fuel fr' ∧ fr'.body = fr.body ∧ fr'.sessions = fr.sessions ∧
      fr'.borrows = fr.borrows ∧ fr'.pending = fr.pending ∧ fr'.work = [] ∧
      fr'.func = fr.func ∧ st' = st ∧ s' = s := by
  unfold jump at h
  obtain ⟨block, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  have hblock : fr.body.blocks[target.block]? = some block := by
    cases hb : fr.body.blocks[target.block]? with
    | none =>
      simp [hb, expectSome] at h₁
      exact absurd h₁ (by
        simp [runI, malformed, throwThe, MonadExceptOf.throw, StateT.run, ExceptT.run, ReaderT.run,
          StateT.lift, ExceptT.mk, pure, ReaderT.pure, StateT.pure, ExceptT.pure, bind, StateT.bind,
          ExceptT.bind, ExceptT.bindCont, ReaderT.bind, Option.bind, throw, liftM, monadLift,
          MonadLift.monadLift])
    | some b =>
      simp only [hb, expectSome] at h₁
      obtain ⟨rfl, -, -⟩ := runI_pure _ _ _ _ _ _ _ h₁
      rfl
  obtain ⟨rfl, rfl⟩ := StateFree.expectSome' _ _ _ _ _ _ _ _ h₁
  have h₄ : runI (do
      let args ← Array.mapM (fun x => fr.value x.value) target.args
      let fr ← Array.foldlM (fun fr x => match x with | (param, arg) => fr.define param arg) fr
        (block.params.zip args)
      ({ fr with block := target.block, stmt := 0, work := [] } : Frame).applyFlags
        (DropPoint.blockStart target.block)) st₁ r s₁ = some (.ok (.ok (fr', st'), s')) := by
    by_cases hs : (block.params.size != target.args.size) = true
    · simp only [hs, ↓reduceIte] at h₂
      exact absurd h₂ (runI_throw_bind_ne' _ _ _ _ _ _ _ _)
    · simpa only [hs, Bool.false_eq_true, ↓reduceIte] using h₂
  obtain ⟨args, st₃, s₃, h₅, h₆⟩ := runI_bind _ _ _ _ _ _ _ _ h₄
  rw [Array.mapM_eq_mapM_toList] at h₅
  obtain ⟨argList, st₄, s₄, h₇, h₈⟩ := runI_bind _ _ _ _ _ _ _ _ (by rwa [map_eq_pure_bind] at h₅)
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₈
  obtain ⟨hargs, rfl, rfl⟩ := mapM_value_run fr _ _ _ _ _ _ _ h₇
  obtain ⟨fr₁, st₅, s₅, h₉, h₁₀⟩ := runI_bind _ _ _ _ _ _ _ _ h₆
  rw [← Array.foldlM_toList, Array.toList_zip] at h₉
  have htyped : ∀ p ∈ block.params.toList.zip argList, ∀ info, fr.body.values[p.1]? = some info →
      Typed prog st₀.tys info.ty p.2 := by
    rintro ⟨param, x⟩ hp info hinfo
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    rw [List.getElem?_zip_eq_some] at hi
    obtain ⟨hpi, hxi⟩ := hi
    obtain ⟨op, hop, hopx⟩ : ∃ op, target.args.toList[i]? = some op ∧
        fr.env[op.value]? = some (some x) := by
      have hi' : i < argList.length := (List.getElem?_eq_some_iff.mp hxi).1
      have hi'' : i < target.args.toList.length := by rw [← hargs.1]; exact hi'
      exact ⟨_, List.getElem?_eq_getElem hi'', hargs.2 i _ x (List.getElem?_eq_getElem hi'') hxi⟩
    obtain ⟨ainfo, hainfo, heq⟩ := hsucc block hblock i param op (by simpa using hpi)
      (by simpa using hop) info hinfo
    rw [heq]
    exact hok.env _ _ _ hopx hainfo
  obtain ⟨hok₁, hb₁, hse₁, hbo₁, hpe₁, hfu₁, rfl, rfl⟩ :=
    foldl_define_ok prog st₀ fuel _ _ _ _ _ _ _ _ hok htyped h₉
  obtain ⟨flags, rfl, rfl, rfl⟩ := applyFlags_run _ _ _ _ _ _ _ _ h₁₀
  refine ⟨(FrameOk.withFlags (fr := { fr₁ with block := target.block, stmt := 0, work := [] })
    (hok₁.of_le (fr' := { fr₁ with block := target.block, stmt := 0, work := [] }) rfl hok₁.env (fun _ _ h => h) ?_ (by simp) (fun _ h => h)) flags),
    hb₁, hse₁, hbo₁, hpe₁, rfl, hfu₁, rfl, rfl⟩
  · intro c hc
    simp only [checkedCopies, workCopies, List.foldl_nil, Array.append_empty] at hc
    exact Array.mem_append_left _ hc

/-! ## Frames run their functions' bodies -/

/-- `Frame.ofProgram` reads only a frame's function, body and sessions. -/
theorem ofProgram_congr (prog : Program) {fr fr' : Frame} (hf : fr'.func = fr.func)
    (hb : fr'.body = fr.body) (hs : fr'.sessions = fr.sessions) :
    ∀ n, Frame.ofProgram prog n fr → Frame.ofProgram prog n fr'
  | 0, h => h
  | n + 1, h => by
    unfold Frame.ofProgram at h ⊢
    rw [hf, hb, hs]
    exact h

theorem ofProgram_succ (prog : Program) : ∀ (n : Nat) (fr : Frame),
    Frame.ofProgram prog n fr → Frame.ofProgram prog (n + 1) fr
  | 0, _, h => h.elim
  | n + 1, fr, h => by
    unfold Frame.ofProgram at h ⊢
    exact ⟨h.1, fun e he => ofProgram_succ prog n _ (h.2 e he)⟩

/-- A jump keeps a frame running its function's body. -/
theorem jump_ofProgram (prog : Program) (fr : Frame) (target : Successor) (st : InterpState)
    (r : ρ) (s : σ) (fr' : Frame) (st' : InterpState) (s' : σ) (n : Nat)
    (fuel : Nat) (hsucc : SuccessorTyped fr.body target) (hok : FrameOk prog st fuel fr)
    (h : runI (jump fr target) st r s = some (.ok (.ok (fr', st'), s')))
    (hp : Frame.ofProgram prog n fr) : Frame.ofProgram prog n fr' := by
  obtain ⟨-, hb, hse, -, -, -, hfu, -, -⟩ := jump_frameOk prog fuel fr target st r s fr' st' s' st hok
    hsucc h
  exact ofProgram_congr prog hfu hb hse n hp

end Fe.Sem.Frames
