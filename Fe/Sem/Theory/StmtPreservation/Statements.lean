import Fe.Sem.Theory.StmtPreservation.Items

/-!
# Preservation for the statements that need no cell or host

`statementWork` on `CheckIndex`, `End` of a value with no session (a borrow of a packed lane, or
nothing to do), and `Define` of an expression other than a call or a place expression, given what
the expression layer (`ExprPreservation.lean`) proves of `evalExpr`.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

theorem runI_liftHost_fail {α : Type} (f : Exit σ) (st : InterpState) (r : ρ) (s : σ) (a : α)
    (st' : InterpState) (s' : σ) : ¬ RunsTo (liftHost (Fe.M.fail f) : InterpM ρ σ α) st r s a st' s' := by
  simp [RunsTo, runI, liftHost, Fe.M.fail, throw, throwThe, MonadExceptOf.throw, StateT.run,
    ExceptT.run, ReaderT.run, ExceptT.mk, Functor.map, StateT.map, liftM, monadLift,
    MonadLift.monadLift, StateT.lift, bind, ExceptT.bind, ExceptT.bindCont, pure,
    ExceptT.pure, Option.bind]

theorem keeps_typeInfo (prog : Program) (ty : TypeId) : Keeps (typeInfo prog ty : InterpM ρ σ TypeInfo) :=
  keeps_expectSome _ _

theorem keeps_value (fr : Frame) (v : ValueId) : Keeps (fr.value v : InterpM ρ σ Value) := by
  intro st r s a st' s' h
  obtain ⟨_, rfl, rfl⟩ := value_run _ _ _ _ _ _ _ _ h
  exact ⟨rfl, rfl⟩

theorem keeps_indexNat (fr : Frame) (index : Index) : Keeps (indexNat fr index : InterpM ρ σ Nat) := by
  unfold indexNat
  split
  · exact keeps_pure _
  · refine keeps_bind _ _ (keeps_value _ _) fun x => ?_
    split
    · split
      · exact keeps_pure _
      · exact keeps_malformed _
    · exact keeps_malformed _

theorem statementWork_checkIndex (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (statement : Statement) (index : Index) (array : TypeId)
    (hkind : statement.kind = .checkIndex index array) (st : InterpState) (r : ρ) (s : σ)
    (m' : Machine) (st' : InterpState) (s' : σ) (hviol : Machine.violation prog st m = none)
    (hm : m.frames = fr :: rest)
    (hrun : RunsTo (statementWork prog host m fr rest statement) st r s m' st' s') :
    Machine.violation prog st' m' = none := by
  simp only [statementWork, hkind] at hrun
  obtain ⟨n, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨rfl, rfl⟩ := keeps_indexNat _ _ _ _ _ _ _ _ h₁
  obtain ⟨info, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨rfl, rfl⟩ := keeps_typeInfo _ _ _ _ _ _ _ _ h₂
  split at h₃
  · split at h₃
    · obtain ⟨fr₁, st₃, s₃, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₃
      obtain ⟨rfl, rfl, flags, hflags, rfl⟩ := next_run _ _ _ _ _ _ _ h₃
      obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₄
      exact violation_top hviol hm _ (fun h => frameOk_next h _ _) fun h => frameShape_next h _ _ hflags
    · exact absurd h₃ (runI_liftHost_fail _ _ _ _ _ _ _)
  · exact absurd h₃ (runsTo_malformed _ _ _ _ _ _ _)

/-- `End` of a value that is neither a session nor a borrow of a packed lane: the statement is
    done. -/
theorem statementWork_end_none (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (statement : Statement) (access : ValueId)
    (hkind : statement.kind = .end access) (hsess : fr.sessions.find? (·.1 == access) = none)
    (hborrow : fr.borrows.find? (·.1 == access) = none) (st : InterpState) (r : ρ) (s : σ)
    (m' : Machine) (st' : InterpState) (s' : σ) (hviol : Machine.violation prog st m = none)
    (hm : m.frames = fr :: rest)
    (hrun : RunsTo (statementWork prog host m fr rest statement) st r s m' st' s') :
    Machine.violation prog st' m' = none := by
  simp only [statementWork, hkind, hsess, hborrow] at hrun
  obtain ⟨fr₁, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨rfl, rfl, flags, hflags, rfl⟩ := next_run _ _ _ _ _ _ _ h₁
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
  exact violation_top hviol hm _ (fun h => frameOk_next h _ _) fun h => frameShape_next h _ _ hflags

/-- `End` of a `mut` borrow of a packed lane: its copy moves from the frame's borrows to the
    store-back the statement's work does. -/
theorem statementWork_end_borrow (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (statement : Statement) (access : ValueId) (b : ValueId × LaneCopy)
    (hkind : statement.kind = .end access) (hsess : fr.sessions.find? (·.1 == access) = none)
    (hborrow : fr.borrows.find? (·.1 == access) = some b) (st : InterpState) (r : ρ) (s : σ)
    (m' : Machine) (st' : InterpState) (s' : σ) (hviol : Machine.violation prog st m = none)
    (hm : m.frames = fr :: rest)
    (hrun : RunsTo (statementWork prog host m fr rest statement) st r s m' st' s') :
    Machine.violation prog st' m' = none := by
  obtain ⟨access', copy⟩ := b
  simp only [statementWork, hkind, hsess, hborrow] at hrun
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hrun
  have hmem : (access', copy) ∈ fr.borrows := Array.mem_of_find?_eq_some hborrow
  refine violation_top hviol hm _ (fun h => ⟨h.env, h.roots, fun c hc => h.copies c ?_, ?_,
    h.sessions⟩) fun h => ⟨h.env, h.roots, h.flags, h.block, h.located, by simp [GotOk, gotOk],
      fun _ => by simp [Item.waits]⟩
  · rw [mem_frameLaneCopies] at hc ⊢
    simp only [workCopies_cons, workCopies_nil, itemCopies, Array.mem_append] at hc
    rcases hc with (hc | hc | hc) | hc
    · simp only [Array.mem_map, Array.mem_filter] at hc
      obtain ⟨a, ⟨ha, _⟩, rfl⟩ := hc
      exact .inl (.inl (Array.mem_map_of_mem ha))
    · exact .inl (.inr (.inl hc))
    · exact .inl (.inr (.inr hc))
    · simp at hc
      subst hc
      exact .inl (.inl (Array.mem_map_of_mem hmem))
  · intro item hitem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hitem
    rcases hitem with rfl | rfl <;> exact ⟨by simp [itemValues], by simp [itemRefs]⟩

/-- What the expression layer proves of `evalExpr` on an expression the checker accepts, defining
    `result`, in a frame whose values are of their types: the frame and the cells are as they
    were, and the value is of `result`'s type.  (`ExprPreservation.lean` proves the typing part
    expression by expression; `evalExpr` returns its frame unchanged in every case and writes no
    cell.) -/
def ExprSound (prog : Program) (host : Host ρ σ) (fr : Frame) (expr : Expr) (result : ValueId) :
    Prop :=
  ∀ st r s v fr' st' s', RunsTo (evalExpr prog host fr expr) st r s (v, fr') st' s' →
    CellsOk prog st → EnvTyped prog st.tys fr →
    fr' = fr ∧ st' = st ∧ ∀ info, fr.body.values[result]? = some info →
      hasType prog st.tys (typeFuel prog) info.ty v = true

/-- An expression `statementWork` evaluates with `evalExpr`. -/
def PlainExpr : Expr → Prop
  | .call .. | .load .. | .borrow .. | .makeView .. => False
  | _ => True

theorem statementWork_define_expr (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (statement : Statement) (result : ValueId) (expr : Expr)
    (hkind : statement.kind = .define result expr) (hplain : PlainExpr expr)
    (hexpr : ExprSound prog host fr expr result) (st : InterpState) (r : ρ) (s : σ)
    (m' : Machine) (st' : InterpState) (s' : σ) (hviol : Machine.violation prog st m = none)
    (hm : m.frames = fr :: rest)
    (hrun : RunsTo (statementWork prog host m fr rest statement) st r s m' st' s') :
    Machine.violation prog st' m' = none := by
  have hfr : FrameOk prog st fr := ((violation_cons _ _ _ _ _ hm).1 hviol).2.2.1
  have hc : CellsOk prog st := ((violation_cons _ _ _ _ _ hm).1 hviol).2.1
  have hrun' : RunsTo (do
      let (v, fr) ← evalExpr prog host fr expr
      pure (α := Machine) { m with frames := (← (← fr.define result v).next) :: rest })
      st r s m' st' s' := by
    simp only [statementWork, hkind] at hrun
    cases expr <;> first | exact hrun | exact False.elim hplain
  obtain ⟨⟨v, fr₁⟩, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun'
  obtain ⟨rfl, rfl, hty⟩ := hexpr _ _ _ _ _ _ _ h₁ hc hfr.env
  obtain ⟨fr₂, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨rfl, rfl, hv, rfl⟩ := define_run _ _ _ _ _ _ _ _ _ h₂
  obtain ⟨fr₃, st₃, s₃, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₃
  obtain ⟨rfl, rfl, flags, hflags, rfl⟩ := next_run _ _ _ _ _ _ _ h₃
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₄
  exact violation_top hviol hm _ (fun h => frameOk_next (frameOk_define h _ _ hv hty) _ _)
    fun h => frameShape_next (frameShape_define h _ _ hv) _ _ hflags

end Fe.Sem
