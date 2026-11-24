import Fe.Sem.Theory.FramePreservation.Terminators

/-!
# Preservation for `Return`

`Return` leaves the innermost frame and hands its value to the caller, by the caller's
`Pending`:

* `define result`: the caller's work becomes the store-back of the call's lane copies, then the
  definition of `result` (`execTerminator_return_define`).  The copies move from the caller's
  `pending` to its work, where `frameViolation` checks them as before.  The value must be of the
  type of `result`; `Machine.violation` does not say which function a frame above a caller is a
  call of, so this is a hypothesis about the stack before the step (`ReturnTyped`), which a
  call-linkage invariant (the callee's result type is the type of the value its caller's
  `Pending` defines) would discharge with the checker's `Return` rule.
* `slide`: the store-back, then the end of the caller's statement
  (`execTerminator_return_slide`).
* `item`: the caller's next work item is given the value by `deliver`
  (`execTerminator_return_item`), under the hypothesis that `deliver` keeps the caller typed
  (`DeliverKeeps`), which is the statement prover's lemma about `deliver`: it is the same function
  an intrinsic's result goes through.
* The outermost frame: the run's result is the value of the operand, of the operand's type, or
  unit (`execTerminator_return_outer`).
-/

set_option linter.unusedSimpArgs false

namespace Fe.Sem.Frames

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- The value `Return value` of `fr` gives is of type `ty`: the operand's type is `ty`, or there
    is no operand and unit is of `ty`. -/
def ReturnTyped (prog : Program) (cells : Array (Option Value)) (fr : Frame)
    (value : Option Operand) (ty : TypeId) : Prop :=
  match value with
  | some op => ∃ info, fr.body.values[op.value]? = some info ∧ info.ty = ty
  | none => Typed prog cells ty unitValue

/-- `v` is the value `Return value` of `fr` returns. -/
def ReturnedValue (fr : Frame) (value : Option Operand) (v : Value) : Prop :=
  match value with
  | some op => fr.env[op.value]? = some (some v)
  | none => v = unitValue

/-- What `execTerminator` reads as the returned value. -/
theorem return_value_run (fr : Frame) (value : Option Operand) (st : InterpState) (r : ρ) (s : σ)
    (v : Value) (st' : InterpState) (s' : σ)
    (h : runI (match value with
      | some operand => fr.value operand.value
      | none => (pure unitValue : InterpM ρ σ Value)) st r s = some (.ok (.ok (v, st'), s'))) :
    ReturnedValue fr value v ∧ st' = st ∧ s' = s := by
  cases value with
  | some op =>
    obtain ⟨he, rfl, rfl⟩ := value_run _ _ _ _ _ _ _ _ h
    exact ⟨he, rfl, rfl⟩
  | none =>
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨rfl, rfl, rfl⟩

theorem returnTyped_value {prog : Program} {cells : Array (Option Value)} {fr : Frame}
    {value : Option Operand} {ty : TypeId} {v : Value} (henv : EnvOk prog cells fr)
    (ht : ReturnTyped prog cells fr value ty)
    (hv : ReturnedValue fr value v) : Typed prog cells ty v := by
  cases value with
  | some op =>
    obtain ⟨info, hinfo, rfl⟩ := ht
    exact henv _ _ _ hv hinfo
  | none =>
    simp only [ReturnedValue] at hv
    subst hv
    exact ht

/-- What `Return` does once it has its value `v`. -/
def returnTo (prog : Program) (host : Host ρ σ) (m : Machine) (rest : List Frame) (v : Value) :
    InterpM ρ σ (Machine ⊕ Value) :=
  match rest with
  | [] => pure (.inr v)
  | caller :: rest => do
    let some pending := caller.pending | malformed "return to a frame that made no call"
    let caller := { caller with pending := none }
    let after := pending.copies.toList
    match pending.kind with
    | .define result =>
      pure (.inl { m with frames := { caller with work := [.storeBacks after, .define result v] } :: rest })
    | .slide => pure (.inl { m with frames := { caller with work := [.storeBacks after, .finish] } :: rest })
    | .item => do
      match caller.work with
      | item :: items => do
        let (work, caller) ← deliver prog host caller v item
        pure (.inl { m with frames := { caller with work := work ++ items } :: rest })
      | [] => malformed "a return to a work item that is not there"

theorem execTerminator_return_eq (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (value : Option Operand) :
    execTerminator prog host m fr rest (.return value) = (do
      if !fr.sessions.isEmpty || !fr.borrows.isEmpty then
        malformed s!"f{fr.func} returns with an access still open"
      let v ← match value with
        | some operand => fr.value operand.value
        | none => pure unitValue
      returnTo prog host m rest v) := by
  cases value <;> cases rest <;> rfl

/-- The part of `Return` before it looks at the caller: no access is open, and the value. -/
theorem return_prefix (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (value : Option Operand) (st : InterpState) (r : ρ) (s : σ)
    (x : Machine ⊕ Value) (st' : InterpState) (s' : σ)
    (h : runI (execTerminator prog host m fr rest (.return value)) st r s =
      some (.ok (.ok (x, st'), s'))) :
    ∃ v, ReturnedValue fr value v ∧
      runI (returnTo prog host m rest v) st r s = some (.ok (.ok (x, st'), s')) := by
  rw [execTerminator_return_eq] at h
  dsimp only at h
  split at h
  · exact absurd h (runI_throw_bind_ne' _ _ _ _ _ _ _ _)
  · cases value with
    | some op =>
      obtain ⟨v, st₂, s₂, h₃, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h
      obtain ⟨hv, rfl, rfl⟩ := value_run _ _ _ _ _ _ _ _ h₃
      exact ⟨v, hv, h₄⟩
    | none =>
      rw [pure_bind] at h
      exact ⟨unitValue, rfl, h⟩

/-- The outermost `Return` is the run's result: the operand's value, of the operand's type, or
    unit. -/
theorem execTerminator_return_outer (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (value : Option Operand) (st : InterpState) (r : ρ) (s : σ) (v : Value) (st' : InterpState)
    (s' : σ) (hfr : EnvOk prog st.cells fr)
    (h : runI (execTerminator prog host m fr [] (.return value)) st r s =
      some (.ok (.ok (.inr v, st'), s'))) :
    st' = st ∧ s' = s ∧ match value with
      | some op => ∀ info, fr.body.values[op.value]? = some info → Typed prog st.cells info.ty v
      | none => v = unitValue := by
  obtain ⟨w, hw, h'⟩ := return_prefix prog host m fr [] value st r s _ st' s' h
  simp only [returnTo] at h'
  obtain ⟨he, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h'
  cases he
  refine ⟨rfl, rfl, ?_⟩
  cases value with
  | some op => exact fun info hi => hfr _ _ _ hw hi
  | none => exact hw

/-- A `Return` to a caller yields no machine unless the caller waits on a call. -/
theorem return_caller_pending (prog : Program) (host : Host ρ σ) (m : Machine) (fr caller : Frame)
    (rest : List Frame) (value : Option Operand) (st : InterpState) (r : ρ) (s : σ)
    (x : Machine ⊕ Value) (st' : InterpState) (s' : σ)
    (h : runI (execTerminator prog host m fr (caller :: rest) (.return value)) st r s =
      some (.ok (.ok (x, st'), s'))) : ∃ pending, caller.pending = some pending := by
  obtain ⟨w, -, h'⟩ := return_prefix prog host m fr _ value st r s _ st' s' h
  simp only [returnTo] at h'
  split at h'
  · exact ⟨_, by assumption⟩
  · exact absurd h' (runI_malformed_ne _ _ _ _ _ _ _)

theorem mem_checkedCopies (fr : Frame) (c : LaneCopy) :
    c ∈ checkedCopies fr ↔ c ∈ fr.borrows.map (·.2) ∨ c ∈ (fr.pending.map (·.copies)).getD #[] ∨
      c ∈ fr.sessions.flatMap (·.2.2) ∨ c ∈ workCopies fr.work := by
  simp only [checkedCopies, Array.mem_append, or_assoc]

theorem mem_workCopies_pair (a b : Item) (c : LaneCopy) :
    c ∈ workCopies [a, b] ↔ c ∈ workCopies [a] ∨ c ∈ workCopies [b] := by
  simp [workCopies, Array.mem_append]

theorem workCopies_storeBacks (l : List LaneCopy) : workCopies [.storeBacks l] = l.toArray := by
  simp [workCopies]

/-- The caller with its pending call replaced by the store-back of its copies and `item`. -/
theorem FrameOk.resume {prog : Program} {cells : Array (Option Value)} {fuel : Nat}
    {caller : Frame} {pending : Pending} (h : FrameOk prog cells fuel caller)
    (hp : caller.pending = some pending) (item : Item) (hitem : ItemOk prog cells caller item)
    (hcopies : workCopies [item] = #[]) :
    FrameOk prog cells fuel
      { caller with pending := none, work := [.storeBacks pending.copies.toList, item] } where
  env := h.env
  roots := h.roots
  copies := by
    intro c hc
    apply h.copies
    rw [mem_checkedCopies] at hc ⊢
    simp only [Option.map_none, Option.getD_none] at hc
    rcases hc with hc | hc | hc | hc
    · exact Or.inl hc
    · simp at hc
    · exact Or.inr (Or.inr (Or.inl hc))
    · rw [mem_workCopies_pair, workCopies_storeBacks, hcopies] at hc
      rw [hp]
      rcases hc with hc | hc
      · exact Or.inr (Or.inl (by simpa using hc))
      · simp at hc
  work := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨by simp [itemValues], by simp [itemRefs]⟩
    · exact ⟨hitem.1, hitem.2⟩
  sessions := h.sessions

/-- `Return` to a caller that waits to define `result` with the call's value. -/
theorem execTerminator_return_define (prog : Program) (host : Host ρ σ) (m : Machine)
    (fr caller : Frame) (rest : List Frame) (value : Option Operand) (result : ValueId)
    (copies : Array LaneCopy) (st : InterpState) (r : ρ) (s : σ) (m' : Machine)
    (st' : InterpState) (s' : σ)
    (hv : Machine.violation prog st.cells { frames := fr :: caller :: rest } = none)
    (hpending : caller.pending = some ⟨.define result, copies⟩)
    (hret : ∀ info, caller.body.values[result]? = some info →
      ReturnTyped prog st.cells fr value info.ty)
    (h : runI (execTerminator prog host m fr (caller :: rest) (.return value)) st r s =
      some (.ok (.ok (.inl m', st'), s'))) :
    Machine.violation prog st'.cells m' = none := by
  obtain ⟨hfr, hv'⟩ := (violation_cons _ _ _ _).mp hv
  obtain ⟨hcaller, hrest⟩ := (violation_cons _ _ _ _).mp hv'
  rw [show (1024 : Nat) = 1023 + 1 from rfl, frameViolation_succ_none_iff] at hfr hcaller
  obtain ⟨w, hw, h'⟩ := return_prefix prog host m fr _ value st r s _ st' s' h
  simp only [returnTo, hpending] at h'
  obtain ⟨he, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h'
  cases he
  refine violation_of_frameOk (hcaller.resume hpending _ ⟨?_, by simp [itemRefs]⟩ rfl) hrest
  intro p hp
  simp only [itemValues] at hp
  split at hp
  · rename_i info hinfo
    simp only [List.mem_singleton] at hp
    subst hp
    exact returnTyped_value hfr.env (hret info hinfo) hw
  · simp at hp

/-- `Return` to a caller whose session's slide it was. -/
theorem execTerminator_return_slide (prog : Program) (host : Host ρ σ) (m : Machine)
    (fr caller : Frame) (rest : List Frame) (value : Option Operand) (copies : Array LaneCopy)
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (hv : Machine.violation prog st.cells { frames := fr :: caller :: rest } = none)
    (hpending : caller.pending = some ⟨.slide, copies⟩)
    (h : runI (execTerminator prog host m fr (caller :: rest) (.return value)) st r s =
      some (.ok (.ok (.inl m', st'), s'))) :
    Machine.violation prog st'.cells m' = none := by
  obtain ⟨-, hv'⟩ := (violation_cons _ _ _ _).mp hv
  obtain ⟨hcaller, hrest⟩ := (violation_cons _ _ _ _).mp hv'
  rw [show (1024 : Nat) = 1023 + 1 from rfl, frameViolation_succ_none_iff] at hcaller
  obtain ⟨w, -, h'⟩ := return_prefix prog host m fr _ value st r s _ st' s' h
  simp only [returnTo, hpending] at h'
  obtain ⟨he, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h'
  cases he
  exact violation_of_frameOk
    (hcaller.resume hpending _ ⟨by simp [itemValues], by simp [itemRefs]⟩ rfl) hrest

/-- `deliver` keeps a frame typed: given a value of the type the item waits for, the frame with
    the work `deliver` returns has no violation in the state after it, and the state extends the
    one before.  The type the item waits for is the callee's result type, which the frame does
    not record; `ty` stands for it. -/
def DeliverKeeps (prog : Program) (host : Host ρ σ) (caller : Frame) (item : Item)
    (items : List Item) (v : Value) (st : InterpState) (r : ρ) (s : σ) : Prop :=
  ∀ work caller' st' s', runI (deliver prog host caller v item) st r s =
    some (.ok (.ok ((work, caller'), st'), s')) →
    CellsExtend st.cells st'.cells ∧
      FrameOk prog st'.cells 1023 { caller' with work := work ++ items }

/-- `Return` to a caller whose next work item waits for the call's value. -/
theorem execTerminator_return_item (prog : Program) (host : Host ρ σ) (m : Machine)
    (fr caller : Frame) (rest : List Frame) (value : Option Operand) (copies : Array LaneCopy)
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (hv : Machine.violation prog st.cells { frames := fr :: caller :: rest } = none)
    (hpending : caller.pending = some ⟨.item, copies⟩)
    (hdeliver : ∀ v item items, caller.work = item :: items →
      DeliverKeeps prog host { caller with pending := none } item items v st r s)
    (h : runI (execTerminator prog host m fr (caller :: rest) (.return value)) st r s =
      some (.ok (.ok (.inl m', st'), s'))) :
    Machine.violation prog st'.cells m' = none := by
  obtain ⟨-, hv'⟩ := (violation_cons _ _ _ _).mp hv
  obtain ⟨-, hrest⟩ := (violation_cons _ _ _ _).mp hv'
  obtain ⟨w, -, h'⟩ := return_prefix prog host m fr _ value st r s _ st' s' h
  simp only [returnTo, hpending] at h'
  split at h'
  · rename_i item items hwork
    obtain ⟨p, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h'
    obtain ⟨work, caller'⟩ := p
    obtain ⟨he, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
    cases he
    obtain ⟨hext, hok⟩ := hdeliver w item items hwork _ _ _ _ h₁
    exact violation_of_frameOk hok (violation_extend prog hext _ hrest)
  · exact absurd h' (runI_malformed_ne _ _ _ _ _ _ _)

end Fe.Sem.Frames
