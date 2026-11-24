import Fe.Sem.Theory.Progress

/-!
# No `malformed`: the pure helpers

`Frame.value`, `Frame.valueTy`, `typeInfo`, `intTyOf`, the cell store (`Value.get`/`set`,
`readCell`, `writeCell`), `indexNat`, `projectValue`, `binaryValue` and `unaryValue`: each
returns (or does not fail `malformed`) under the facts the checker and the invariant give.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-! ## Lookups -/

theorem Frame.value_returns (fr : Frame) (v : ValueId) (x : Value) (h : fr.env[v]? = some (some x))
    (st : InterpState) (r : ρ) (s : σ) : Returns (fr.value v : InterpM ρ σ Value) st r s x st s := by
  unfold Frame.value
  rw [h]
  exact Returns.pure x st r s

theorem Frame.valueTy_returns (fr : Frame) (v : ValueId) (info : ValueInfo)
    (h : fr.body.values[v]? = some info) (st : InterpState) (r : ρ) (s : σ) :
    Returns (fr.valueTy v : InterpM ρ σ TypeId) st r s info.ty st s := by
  unfold Frame.valueTy
  rw [h]
  simp only [Functor.map, Returns]
  rfl

theorem typeInfo_returns (prog : Program) (ty : TypeId) (info : TypeInfo)
    (h : prog.types[ty]? = some info) (st : InterpState) (r : ρ) (s : σ) :
    Returns (typeInfo prog ty : InterpM ρ σ TypeInfo) st r s info st s := by
  unfold typeInfo
  rw [h]
  exact Returns.pure info st r s

theorem intTyOf_returns (prog : Program) (ty : TypeId) (t : IntTy) (h : intTy? prog ty = some t)
    (st : InterpState) (r : ρ) (s : σ) :
    Returns (intTyOf prog ty : InterpM ρ σ IntTy) st r s t st s := by
  unfold intTyOf
  rw [h]
  exact Returns.pure t st r s

/-- An integer of type `ty` makes `ty` an integer type, which it fits. -/
theorem intTy?_of_hasType_int (prog : Program) (tys : Array TypeId) (fuel : Nat)
    (ty : TypeId) (n : Int) (h : hasType prog tys fuel ty (.int n) = true) :
    ∃ t, intTy? prog ty = some t ∧ t.fits n = true := by
  cases fuel with
  | zero => simp [hasType] at h
  | succ fuel =>
    unfold hasType at h
    unfold intTy?
    split at h <;> simp_all

/-- A value of an unsigned integer type is not negative. -/
theorem IntTy.nonneg_of_fits (bits : Nat) (n : Int) (h : (⟨bits, false⟩ : IntTy).fits n = true) :
    0 ≤ n := by
  simp only [IntTy.fits, decide_eq_true_eq, IntTy.min] at h
  simpa using h.1

/-! ## The cell store -/

/-- What `path` reaches of `v`: `some (some part)`, `some none` through a variant the value is
    not, `none` off its shape (the former `Value.reach` of `Typing.lean`). -/
def Value.reachPart : Value → List CellStep → Option (Option Value)
  | v, [] => some (some v)
  | .agg fields, .field i :: rest | .agg fields, .index i :: rest =>
    match fields[i]? with
    | some f => reachPart f rest
    | none => none
  | .variant idx fields, .variant v i :: rest =>
    if idx == v then
      match fields[i]? with
      | some f => reachPart f rest
      | none => none
    else some none
  | _, _ :: _ => none

/-- A path that reaches a part of a value reads it. -/
theorem Value.get_of_reach : ∀ (path : List CellStep) (v p : Value),
    v.reachPart path = some (some p) → v.get path = .ok p
  | [], v, p, h => by simp_all [Value.reachPart, Value.get, pure, Except.pure]
  | .field i :: rest, .agg fields, p, h | .index i :: rest, .agg fields, p, h => by
    simp only [Value.reachPart] at h
    simp only [Value.get]
    cases hf : fields[i]? with
    | none => simp [hf] at h
    | some f => simp only [hf] at h ⊢; exact Value.get_of_reach rest f p h
  | .variant var i :: rest, .variant tag fields, p, h => by
    simp only [Value.reachPart] at h
    simp only [Value.get]
    by_cases ht : tag = var
    · subst ht
      cases hf : fields[i]? with
      | none => simp [hf] at h
      | some f => simp only [hf, beq_self_eq_true, ↓reduceIte] at h ⊢; exact Value.get_of_reach rest f p h
    · simp [ht] at h
  | .field _ :: _, .int _, _, h | .field _ :: _, .bool _, _, h
  | .field _ :: _, .word _, _, h | .field _ :: _, .variant .., _, h
  | .field _ :: _, .ptr _, _, h | .field _ :: _, .ref _, _, h
  | .field _ :: _, .item, _, h
  | .index _ :: _, .int _, _, h | .index _ :: _, .bool _, _, h
  | .index _ :: _, .word _, _, h | .index _ :: _, .variant .., _, h
  | .index _ :: _, .ptr _, _, h | .index _ :: _, .ref _, _, h
  | .index _ :: _, .item, _, h
  | .variant .. :: _, .int _, _, h | .variant .. :: _, .bool _, _, h
  | .variant .. :: _, .word _, _, h | .variant .. :: _, .agg _, _, h
  | .variant .. :: _, .ptr _, _, h | .variant .. :: _, .ref _, _, h
  | .variant .. :: _, .item, _, h => by simp [Value.reachPart] at h

/-- A path that reaches a part of a value can be written. -/
theorem Value.set_of_reach : ∀ (path : List CellStep) (v p x : Value),
    v.reachPart path = some (some p) → ∃ v', v.set path x = .ok v'
  | [], v, p, x, _ => ⟨x, rfl⟩
  | .field i :: rest, .agg fields, p, x, h | .index i :: rest, .agg fields, p, x, h => by
    simp only [Value.reachPart] at h
    simp only [Value.set]
    cases hf : fields[i]? with
    | none => simp [hf] at h
    | some f =>
      simp only [hf] at h
      obtain ⟨w, hw⟩ := Value.set_of_reach rest f p x h
      exact ⟨.agg (fields.set! i w), by simp [hw, bind, Except.bind, pure, Except.pure]⟩
  | .variant var i :: rest, .variant tag fields, p, x, h => by
    simp only [Value.reachPart] at h
    simp only [Value.set]
    by_cases ht : tag = var
    · subst ht
      cases hf : fields[i]? with
      | none => simp [hf] at h
      | some f =>
        simp only [hf, beq_self_eq_true, ↓reduceIte] at h
        obtain ⟨w, hw⟩ := Value.set_of_reach rest f p x h
        exact ⟨.variant tag (fields.set! i w), by simp [hw, bind, Except.bind, pure, Except.pure]⟩
    · simp [ht] at h
  | .field _ :: _, .int _, _, _, h | .field _ :: _, .bool _, _, _, h
  | .field _ :: _, .word _, _, _, h | .field _ :: _, .variant .., _, _, h
  | .field _ :: _, .ptr _, _, _, h | .field _ :: _, .ref _, _, _, h
  | .field _ :: _, .item, _, _, h
  | .index _ :: _, .int _, _, _, h | .index _ :: _, .bool _, _, _, h
  | .index _ :: _, .word _, _, _, h | .index _ :: _, .variant .., _, _, h
  | .index _ :: _, .ptr _, _, _, h | .index _ :: _, .ref _, _, _, h
  | .index _ :: _, .item, _, _, h
  | .variant .. :: _, .int _, _, _, h | .variant .. :: _, .bool _, _, _, h
  | .variant .. :: _, .word _, _, _, h | .variant .. :: _, .agg _, _, _, h
  | .variant .. :: _, .ptr _, _, _, h | .variant .. :: _, .ref _, _, _, h
  | .variant .. :: _, .item, _, _, h => by simp [Value.reachPart] at h

/-- A read of a cell that holds a value the path reaches into. -/
theorem readCell_returns (id : Nat) (path : List CellStep) (v p : Value) (st : InterpState)
    (hcell : st.cells[id]? = some (some v)) (hreach : v.reachPart path = some (some p)) (r : ρ) (s : σ) :
    Returns (readCell id path : InterpM ρ σ Value) st r s p st s := by
  unfold readCell
  rw [Returns, runI_bind_eq]
  show runI (match st.cells[id]? with
    | some (some v) =>
      match v.get path with
      | .ok x => pure x
      | .error what => match v.pathFault path with
        | some o => obligation o what
        | none => malformed what
    | some none => obligation .uninitializedRead s!"read of cell {id} before it is initialized"
    | none => malformed s!"no cell {id}") st r s = _
  rw [hcell]
  simp only [Value.get_of_reach path v p hreach]
  rfl

/-- A reference that `refHasType` types, into a cell that holds a value the path reaches, reads
    that part.  The `refHasType` cases it leaves out (a cell holding nothing; a path through a
    variant the value is not now) are findings C3 and C2. -/
theorem readCell_noMal_of_reach (id : Nat) (path : List CellStep) (st : InterpState)
    (h : ∃ v p, st.cells[id]? = some (some v) ∧ v.reachPart path = some (some p)) (r : ρ) (s : σ) :
    NoMal (readCell id path : InterpM ρ σ Value) st r s := by
  obtain ⟨v, p, hcell, hreach⟩ := h
  exact NoMal.of_returns (readCell_returns id path v p st hcell hreach r s)

/-- A write into a cell that holds a value the path reaches into, or a whole write into a cell
    that exists. -/
theorem writeCell_noMal (id : Nat) (path : List CellStep) (x : Value) (st : InterpState)
    (h : (∃ v p, st.cells[id]? = some (some v) ∧ v.reachPart path = some (some p)) ∨
      (st.cells[id]? = some none ∧ path = [])) (r : ρ) (s : σ) :
    NoMal (writeCell id path x : InterpM ρ σ Unit) st r s := by
  have hlt : id < st.cells.size := by
    rcases h with ⟨v, p, hcell, _⟩ | ⟨hcell, _⟩ <;> exact (Array.getElem?_eq_some_iff.mp hcell).1
  intro w s' hrun
  rcases h with ⟨v, p, hcell, hreach⟩ | ⟨hcell, hpath⟩
  · have hv : st.cells[id] = some v := by
      rw [Array.getElem?_eq_some_iff] at hcell; exact hcell.2
    obtain ⟨v', hv'⟩ := Value.set_of_reach path v p x hreach
    simp [runI, writeCell, hlt, hv, hv', getThe, MonadStateOf.get, StateT.get, bind,
      StateT.bind, pure, StateT.pure, ExceptT.pure, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      MonadStateOf.set, StateT.set, StateT.run, ExceptT.run, ReaderT.run, ReaderT.pure,
      ReaderT.bind] at hrun
  · have hv : st.cells[id] = none := by
      rw [Array.getElem?_eq_some_iff] at hcell; exact hcell.2
    subst hpath
    simp [runI, writeCell, hlt, hv, getThe, MonadStateOf.get, StateT.get, bind,
      StateT.bind, pure, StateT.pure, ExceptT.pure, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      MonadStateOf.set, StateT.set, StateT.run, ExceptT.run, ReaderT.run, ReaderT.pure,
      ReaderT.bind] at hrun

/-! ## Indices and projections -/

/-- An index is a value of an unsigned type (`Verify.BodyCtx.stepTy .index`, which requires
    `usize`), so `indexNat` returns it. -/
theorem indexNat_returns (fr : Frame) (index : Index) (st : InterpState) (r : ρ) (s : σ)
    (h : ∀ v, index = .value v → ∃ n : Int, fr.env[v]? = some (some (.int n)) ∧ 0 ≤ n) :
    ∃ n, Returns (indexNat fr index : InterpM ρ σ Nat) st r s n st s := by
  cases index with
  | const i => exact ⟨i, Returns.pure i st r s⟩
  | value v =>
    obtain ⟨n, hn, hpos⟩ := h v rfl
    refine ⟨n.toNat, ?_⟩
    unfold indexNat
    refine Returns.bind (Frame.value_returns fr v _ hn st r s) ?_
    simp only [ge_iff_le, hpos, ↓reduceIte]
    exact Returns.pure _ st r s

theorem projectValue_indexValue_returns (fr : Frame) (index : Index) (st : InterpState) (r : ρ)
    (s : σ) (h : ∀ v, index = .value v → ∃ n : Int, fr.env[v]? = some (some (.int n)) ∧ 0 ≤ n) :
    ∃ n, Returns (projectValue.indexValue fr index : InterpM ρ σ Nat) st r s n st s ∧
      ∀ i, index = .const i → n = i := by
  cases index with
  | const i => exact ⟨i, Returns.pure i st r s, fun _ h => by cases h; rfl⟩
  | value v =>
    obtain ⟨n, hn, hpos⟩ := h v rfl
    refine ⟨n.toNat, ?_, fun _ h => by cases h⟩
    unfold projectValue.indexValue
    refine Returns.bind (Frame.value_returns fr v _ hn st r s) ?_
    simp only [ge_iff_le, hpos, ↓reduceIte]
    exact Returns.pure _ st r s

/-- What a projection step needs of the value it projects: the step's part is there.  A field of
    a variant needs the value to *be* that variant, which neither the checker nor the invariant
    gives (finding C2); an element at a value index needs the index in range (finding C4). -/
def StepFits (fr : Frame) : Value → Step → Prop
  | .agg fields, .field i => i < fields.size
  | .variant idx fields, .variantField v i => idx = v ∧ i < fields.size
  | .agg elems, .index (.const i) => i < elems.size
  | .agg elems, .index (.value v) =>
    ∃ n : Int, fr.env[v]? = some (some (.int n)) ∧ 0 ≤ n ∧ n.toNat < elems.size
  | _, .entry _ => True
  | _, _ => False

theorem projectValue_noMal (fr : Frame) (v : Value) (step : Step) (h : StepFits fr v step)
    (st : InterpState) (r : ρ) (s : σ) :
    NoMal (projectValue fr v step : InterpM ρ σ Value) st r s := by
  unfold projectValue
  match v, step, h with
  | .agg fields, .field i, h =>
    simp only
    have : fields[i]? = some fields[i] := Array.getElem?_eq_getElem h
    rw [this]
    exact NoMal.of_returns (Returns.expectSome _ _ st r s)
  | .variant idx fields, .variantField var i, ⟨hidx, hi⟩ =>
    subst hidx
    simp only [beq_self_eq_true, ↓reduceIte]
    have : fields[i]? = some fields[i] := Array.getElem?_eq_getElem hi
    rw [this]
    exact NoMal.of_returns (Returns.expectSome _ _ st r s)
  | .agg elems, .index (.const i), h =>
    simp only
    refine NoMal.bind_returns (Returns.pure i st r s) ?_
    have : elems[i]? = some elems[i] := Array.getElem?_eq_getElem h
    rw [this]
    exact NoMal.pure _ _ _ _
  | .agg elems, .index (.value v), ⟨n, hn, hpos, hlt⟩ =>
    simp only
    refine NoMal.bind_returns (a := n.toNat) (st₁ := st) (s₁ := s) ?_ ?_
    · unfold projectValue.indexValue
      refine Returns.bind (Frame.value_returns fr v _ hn st r s) ?_
      simp only [ge_iff_le, hpos, ↓reduceIte]
      exact Returns.pure _ st r s
    · have : elems[n.toNat]? = some elems[n.toNat] := Array.getElem?_eq_getElem hlt
      rw [this]
      exact NoMal.pure _ _ _ _
  | .int _, .entry _, _ | .bool _, .entry _, _ | .word _, .entry _, _ | .agg _, .entry _, _
  | .variant .., .entry _, _ | .ptr _, .entry _, _ | .ref _, .entry _, _ | .item, .entry _, _ =>
    exact NoMal.unsupported _ st r s

/-! ## Operators -/

theorem liftOp_noMal {α : Type} (x : OpResult α) (st : InterpState) (r : ρ) (s : σ) :
    NoMal (liftOp x : InterpM ρ σ α) st r s := by
  unfold liftOp
  split
  · exact NoMal.pure _ st r s
  · exact NoMal.liftHost _ st r s
  · exact NoMal.liftHost _ st r s

/-- `binaryValue` fails `malformed` only for integer operands of a type that is no integer type,
    which an integer operand of type `ty` rules out (`intTy?_of_hasType_int`). -/
theorem binaryValue_noMal (prog : Program) (ty : TypeId) (op : BinOp) (a b : Value)
    (h : ∀ x, a = .int x → (intTy? prog ty).isSome) (st : InterpState) (r : ρ) (s : σ) :
    NoMal (binaryValue prog ty op a b : InterpM ρ σ Value) st r s := by
  unfold binaryValue
  split
  · exact NoMal.pure _ st r s
  · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (h _ rfl)
    simp only [Functor.map]
    exact NoMal.bind_returns (intTyOf_returns prog ty t ht st r s)
      (NoMal.bind (liftOp_noMal _ st r s) fun _ _ _ _ => NoMal.pure _ _ _ _)
  all_goals first
    | exact NoMal.pure _ st r s
    | exact NoMal.unsupported _ st r s

theorem unaryValue_noMal (prog : Program) (ty : TypeId) (op : UnOp) (a : Value)
    (h : ∀ x, a = .int x → (intTy? prog ty).isSome) (st : InterpState) (r : ρ) (s : σ) :
    NoMal (unaryValue prog ty op a : InterpM ρ σ Value) st r s := by
  unfold unaryValue
  split
  · exact NoMal.pure _ st r s
  · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (h _ rfl)
    simp only [Functor.map]
    exact NoMal.bind_returns (intTyOf_returns prog ty t ht st r s)
      (NoMal.bind (liftOp_noMal _ st r s) fun _ _ _ _ => NoMal.pure _ _ _ _)
  · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (h _ rfl)
    exact NoMal.bind_returns (intTyOf_returns prog ty t ht st r s) (NoMal.pure _ _ _ _)
  · exact NoMal.unsupported _ st r s

end Fe.Sem
