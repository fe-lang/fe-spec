import Fe.Sem.Theory.Progress.Expr

/-!
# No `malformed`: frames, jumps and terminators

The structural invariant (`FrameWf`, `MachineWf`): what `Machine.violation` does not check but the
frames `run` builds satisfy, and the no-`malformed` lemmas that use it: `Frame.define`,
`Frame.applyFlags`, `jump`, and the terminators `goto`, `branch`, `fail`, `return` (the outermost
frame's).
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- The structural facts about a frame that `enter` establishes and the step functions keep (the
    class (s) obligations of the inventory in `Fe/Sem/Theory/Progress.lean`).  The definedness of
    the values the frame's current statement or terminator uses is stated where it is used
    (`Defined`): its source is `checkDefinedBeforeUse`, from which no fact can be proved as it
    stands (finding C1). -/
structure FrameWf (prog : Program) (fr : Frame) : Prop where
  /-- The frame runs the body of its function. -/
  body : ∃ f owner projection dropImpl result, prog.funcs[fr.func]? = some f ∧
    f.kind = .body owner projection dropImpl result fr.body
  /-- It is at a block of its body. -/
  block : fr.block < fr.body.blocks.size
  envSize : fr.env.size = fr.body.values.size
  rootsSize : fr.roots.size = fr.body.roots.size
  /-- The drop flags are those of the body's elaboration (`enter` starts them from it). -/
  flagsSize : ∀ drops, fr.body.drops = some drops → fr.flags.size = drops.flags.size
  /-- A root that names no location yet is a temporary or a capability's representation. -/
  rootsSome : ∀ (i : Nat) (info : RootInfo), fr.body.roots[i]? = some info → fr.roots[i]? = some none →
    (∃ v, info.kind = .temporary v) ∨ (∃ v, info.kind = .capabilityRepresentation v)

/-- The structural facts about a machine: it has a frame (`step` of `⟨[]⟩` is `malformed`, see
    `Counterexamples.empty_malformed`), each frame is well formed, and every frame but the
    innermost waits on a call. -/
structure MachineWf (prog : Program) (m : Machine) : Prop where
  nonempty : m.frames ≠ []
  frames : ∀ fr ∈ m.frames, FrameWf prog fr
  callers : ∀ fr ∈ m.frames.tail, fr.pending.isSome

/-! ## Defining values and flags -/

theorem Frame.define_returns (fr : Frame) (v : ValueId) (x : Value) (h : v < fr.env.size)
    (st : InterpState) (r : ρ) (s : σ) :
    ∃ fr', Returns (fr.define v x : InterpM ρ σ Frame) st r s fr' st s ∧ fr'.env.size = fr.env.size ∧
      fr'.flags = fr.flags ∧ fr'.body = fr.body ∧ fr'.block = fr.block ∧ fr'.stmt = fr.stmt := by
  unfold Frame.define
  simp only [h, ↓reduceDIte]
  exact ⟨_, Returns.pure _ st r s, by simp, rfl, rfl, rfl, rfl⟩

/-- The flag updates at a point, each of a flag in range (`checkDrops`). -/
theorem applyFlags_foldl_returns (point : DropPoint) (st : InterpState) (r : ρ) (s : σ) :
    ∀ (updates : List FlagUpdate) (flags : Array Bool),
      (∀ u ∈ updates, u.flag < flags.size) →
      ∃ flags', Returns (updates.foldlM (init := flags) fun flags update =>
          if update.«at» == point then
            if h : update.flag < flags.size then pure (flags.set update.flag update.initialized h)
            else (malformed s!"no drop flag {update.flag}" : InterpM ρ σ (Array Bool))
          else pure flags) st r s flags' st s ∧ flags'.size = flags.size
  | [], flags, _ => ⟨flags, Returns.pure _ _ _ _, rfl⟩
  | u :: us, flags, h => by
    simp only [List.foldlM_cons]
    have hu := h u (List.mem_cons_self ..)
    by_cases hat : (u.«at» == point) = true
    · simp only [hat, ↓reduceIte, hu, ↓reduceDIte]
      obtain ⟨flags', hr, hs⟩ := applyFlags_foldl_returns point st r s us
        (flags.set u.flag u.initialized hu)
        (fun u' hu' => by simpa using h u' (List.mem_cons_of_mem _ hu'))
      exact ⟨flags', Returns.bind (Returns.pure _ _ _ _) hr, by simpa using hs⟩
    · simp only [hat, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨flags', hr, hs⟩ := applyFlags_foldl_returns point st r s us flags
        (fun u' hu' => h u' (List.mem_cons_of_mem _ hu'))
      exact ⟨flags', Returns.bind (Returns.pure _ _ _ _) hr, hs⟩

/-- `applyFlags` of a frame whose flags are its elaboration's, each update of a flag in range
    (`checkDrops`). -/
theorem Frame.applyFlags_returns (fr : Frame) (point : DropPoint)
    (hflags : ∀ drops, fr.body.drops = some drops → ∀ u ∈ drops.updates.toList, u.flag < fr.flags.size)
    (st : InterpState) (r : ρ) (s : σ) :
    ∃ fr', Returns (fr.applyFlags point : InterpM ρ σ Frame) st r s fr' st s ∧
      fr'.env = fr.env ∧ fr'.body = fr.body ∧ fr'.block = fr.block ∧ fr'.flags.size = fr.flags.size := by
  unfold Frame.applyFlags
  cases hd : fr.body.drops with
  | none => exact ⟨fr, Returns.pure _ _ _ _, rfl, rfl, rfl, rfl⟩
  | some drops =>
    simp only
    rw [← Array.foldlM_toList]
    obtain ⟨flags', hr, hs⟩ := applyFlags_foldl_returns point st r s drops.updates.toList fr.flags
      (hflags drops hd)
    exact ⟨{ fr with flags := flags' }, Returns.bind hr (Returns.pure _ _ _ _), rfl, rfl, rfl, hs⟩

/-! ## Jumps -/

/-- Defining block parameters, one after another. -/
theorem define_params_returns (st : InterpState) (r : ρ) (s : σ) :
    ∀ (pairs : List (ValueId × Value)) (fr : Frame), (∀ p ∈ pairs, p.1 < fr.env.size) →
      ∃ fr', Returns (pairs.foldlM (init := fr) fun fr (param, arg) => fr.define param arg :
          InterpM ρ σ Frame) st r s fr' st s ∧ fr'.env.size = fr.env.size ∧ fr'.flags = fr.flags ∧
        fr'.body = fr.body
  | [], fr, _ => ⟨fr, Returns.pure _ _ _ _, rfl, rfl, rfl⟩
  | (param, arg) :: pairs, fr, h => by
    simp only [List.foldlM_cons]
    obtain ⟨fr₁, h₁, hs₁, hf₁, hb₁, -, -⟩ := fr.define_returns param arg (h _ (List.mem_cons_self ..)) st r s
    obtain ⟨fr₂, h₂, hs₂, hf₂, hb₂⟩ := define_params_returns st r s pairs fr₁
      (fun p hp => hs₁ ▸ h p (List.mem_cons_of_mem _ hp))
    exact ⟨fr₂, Returns.bind h₁ h₂, hs₂.trans hs₁, hf₂.trans hf₁, hb₂.trans hb₁⟩

/-- What a jump needs: the target block (`checkBody`'s `successor`: `block s.block`), as many
    arguments as it has parameters (`successor`'s arity check), each argument defined, each
    parameter a value of the body (`checkBody`: `value p`) in a frame whose environment has the
    body's size (`FrameWf.envSize`), and the flag updates in range (`checkDrops`,
    `FrameWf.flagsSize`). -/
theorem jump_noMal (fr : Frame) (target : Successor) (block : Block)
    (hblock : fr.body.blocks[target.block]? = some block)
    (hsize : block.params.size = target.args.size)
    (hdef : ∀ o ∈ target.args.toList, Defined fr o.value)
    (hparams : ∀ p ∈ block.params.toList, p < fr.env.size)
    (hflags : ∀ drops, fr.body.drops = some drops → ∀ u ∈ drops.updates.toList, u.flag < fr.flags.size)
    (st : InterpState) (r : ρ) (s : σ) :
    NoMal (jump fr target : InterpM ρ σ Frame) st r s := by
  unfold jump
  rw [hblock]
  refine NoMal.bind_returns (Returns.expectSome _ _ st r s) ?_
  simp only [hsize, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨args, hargs⟩ := values_returns_array fr st r s target.args hdef
  refine NoMal.bind_returns hargs ?_
  rw [← Array.foldlM_toList]
  obtain ⟨fr₁, h₁, hs₁, hf₁, hb₁⟩ := define_params_returns st r s (block.params.zip args).toList fr
    (fun p hp => hparams p.1 (by
      have := (Array.mem_toList_iff.mp hp)
      exact Array.mem_toList_iff.mpr (Array.of_mem_zip this).1))
  refine NoMal.bind_returns h₁ ?_
  obtain ⟨fr₂, h₂, -⟩ := Frame.applyFlags_returns ({ fr₁ with block := target.block, stmt := 0, work := [] })
    (.blockStart target.block) (fun drops hd u hu => by
      simp only at hd ⊢
      rw [hf₁]
      exact hflags drops (hb₁ ▸ hd) u hu) st r s
  exact NoMal.of_returns h₂

/-! ## Terminators -/

section
variable (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame) (rest : List Frame)
  (st : InterpState) (r : ρ) (s : σ)

/-- The jumps of a frame are all fine: the facts `jump_noMal` needs, for every successor. -/
def JumpsFit (fr : Frame) (target : Successor) : Prop :=
  ∃ block, fr.body.blocks[target.block]? = some block ∧ block.params.size = target.args.size ∧
    (∀ o ∈ target.args.toList, Defined fr o.value) ∧ (∀ p ∈ block.params.toList, p < fr.env.size) ∧
    (∀ drops, fr.body.drops = some drops → ∀ u ∈ drops.updates.toList, u.flag < fr.flags.size)

theorem execTerminator_goto_noMal (target : Successor) (h : JumpsFit fr target) :
    NoMal (execTerminator prog host m fr rest (.goto target)) st r s := by
  obtain ⟨block, hb, hs, hd, hp, hf⟩ := h
  exact NoMal.bind (jump_noMal fr target block hb hs hd hp hf st r s) fun _ _ _ _ => NoMal.pure _ _ _ _

/-- `Branch`: the condition is a `bool` (`Verify.terminator .branch`, `hasType`). -/
theorem execTerminator_branch_noMal (cond : Operand) (thenT elseT : Successor) (b : Bool)
    (hcond : fr.env[cond.value]? = some (some (.bool b)))
    (hthen : JumpsFit fr thenT) (helse : JumpsFit fr elseT) :
    NoMal (execTerminator prog host m fr rest (.branch cond thenT elseT)) st r s := by
  simp only [execTerminator]
  refine NoMal.bind_returns (Frame.value_returns fr _ _ hcond st r s) ?_
  cases b
  · obtain ⟨block, hb, hs, hd, hp, hf⟩ := helse
    exact NoMal.bind (jump_noMal fr _ block hb hs hd hp hf st r s) fun _ _ _ _ => NoMal.pure _ _ _ _
  · obtain ⟨block, hb, hs, hd, hp, hf⟩ := hthen
    exact NoMal.bind (jump_noMal fr _ block hb hs hd hp hf st r s) fun _ _ _ _ => NoMal.pure _ _ _ _

/-- A typed condition of a `bool` type is a `bool`. -/
theorem hasType_bool_shape {cells : Array (Option Value)} {fuel : Nat} {ty : TypeId}
    {v : Value} (h : hasType prog cells fuel ty v = true) {info : TypeInfo}
    (hinfo : prog.types[ty]? = some info) (hk : info.kind = .bool) : ∃ b, v = .bool b := by
  cases fuel with
  | zero => simp [hasType] at h
  | succ fuel =>
    obtain ⟨name, kind, m, st, p, d, g, nd, di⟩ := info
    simp only at hk
    subst hk
    unfold hasType at h
    rw [hinfo] at h
    cases v <;> simp_all

theorem execTerminator_fail_noMal (reason : FailReason) :
    NoMal (execTerminator prog host m fr rest (.fail reason)) st r s := by
  cases reason with
  | assert msg => cases msg <;> exact NoMal.liftHost _ _ _ _

/-- `Return` of a frame with no access open (finding C15 otherwise), its value defined: the
    outermost frame's ends the run; a caller's needs the call it waits on
    (`MachineWf.callers`), and if it is a work item's, the item (`FrameWf` of the work, open). -/
theorem execTerminator_return_noMal (value : Option Operand)
    (hopen : fr.sessions.isEmpty = true ∧ fr.borrows.isEmpty = true)
    (hdef : ∀ o, value = some o → Defined fr o.value)
    (hcaller : ∀ caller rest', rest = caller :: rest' →
      ∃ p, caller.pending = some p ∧ p.kind ≠ .item) :
    NoMal (execTerminator prog host m fr rest (.return value)) st r s := by
  cases value with
  | none =>
    simp only [execTerminator, hopen.1, hopen.2, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, pure_bind]
    cases rest with
    | nil => exact NoMal.pure _ _ _ _
    | cons caller rest' =>
      obtain ⟨p, hp, hk⟩ := hcaller caller rest' rfl
      simp only [hp]
      cases hpk : p.kind with
      | define result => exact NoMal.pure _ _ _ _
      | slide => exact NoMal.pure _ _ _ _
      | item => exact absurd hpk hk
  | some o =>
    obtain ⟨x, hx⟩ := hdef o rfl
    simp only [execTerminator, hopen.1, hopen.2, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte]
    refine NoMal.bind_returns (Frame.value_returns fr _ x hx st r s) ?_
    cases rest with
    | nil => exact NoMal.pure _ _ _ _
    | cons caller rest' =>
      obtain ⟨p, hp, hk⟩ := hcaller caller rest' rfl
      simp only [hp]
      cases hpk : p.kind with
      | define result => exact NoMal.pure _ _ _ _
      | slide => exact NoMal.pure _ _ _ _
      | item => exact absurd hpk hk

end

end Fe.Sem

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-! ## Statements that define a value without a call or a place -/

/-- A run that returns `(v, fr')` from `x >>= fun a => pure (g a, fr)` ends in `fr`. -/
theorem returns_bind_pure_frame {α : Type} {x : InterpM ρ σ α} {g : α → Value} {fr fr' : Frame}
    {st : InterpState} {r : ρ} {s : σ} {v : Value} {st' : InterpState} {s' : σ}
    (h : Returns (x >>= fun a => pure (g a, fr)) st r s (v, fr') st' s') : fr' = fr := by
  obtain ⟨a, st₁, s₁, -, hp⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨hp, -, -⟩ := runI_pure _ _ _ _ _ _ _ hp
  exact (Prod.mk.inj hp).2

theorem returns_pure_frame {fr fr' : Frame} {u v : Value}
    {st : InterpState} {r : ρ} {s : σ} {st' : InterpState} {s' : σ}
    (h : Returns (pure (u, fr) : InterpM ρ σ (Value × Frame)) st r s (v, fr') st' s') : fr' = fr := by
  obtain ⟨hp, -, -⟩ := runI_pure _ _ _ _ _ _ _ h
  exact (Prod.mk.inj hp).2

theorem returns_throw {α : Type} {e : SpecError} {st : InterpState} {r : ρ} {s : σ} {a : α}
    {st' : InterpState} {s' : σ}
    (h : Returns (throwThe SpecError e : InterpM ρ σ α) st r s a st' s') : False := by
  have : runI (throwThe SpecError e : InterpM ρ σ α) st r s = some (.ok (.error e, s)) := rfl
  rw [Returns, this] at h
  cases h

theorem evalExpr_frame (prog : Program) (host : Host ρ σ) (fr : Frame) (e : Expr) (st : InterpState)
    (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (h : Returns (evalExpr prog host fr e) st r s (v, fr') st' s') : fr' = fr := by
  unfold Returns at h
  cases e with
  | forward src => exact returns_bind_pure_frame h
  | projectValue value path =>
    simp only [evalExpr] at h
    obtain ⟨_, _, _, -, h⟩ := runI_bind _ _ _ _ _ _ _ _ h
    exact returns_bind_pure_frame h
  | load _ _ => exact (returns_throw h).elim
  | borrow _ _ _ => exact (returns_throw h).elim
  | makeView _ _ => exact (returns_throw h).elim
  | call _ _ _ _ => exact (returns_throw h).elim
  | structuralRepack _ _ => exact returns_bind_pure_frame h
  | codeRegionRef _ => exact returns_pure_frame h
  | unary _ _ =>
    simp only [evalExpr] at h
    obtain ⟨_, _, _, -, h⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨_, _, _, -, h⟩ := runI_bind _ _ _ _ _ _ _ _ h
    exact returns_bind_pure_frame h
  | binary _ _ _ =>
    simp only [evalExpr] at h
    obtain ⟨_, _, _, -, h⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨_, _, _, -, h⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨_, _, _, -, h⟩ := runI_bind _ _ _ _ _ _ _ _ h
    exact returns_bind_pure_frame h
  | scalarCast _ _ =>
    simp only [evalExpr] at h
    obtain ⟨_, _, _, -, h⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨_, _, _, -, h⟩ := runI_bind _ _ _ _ _ _ _ _ h
    exact returns_bind_pure_frame h
  | aggregateMake _ _ => exact returns_bind_pure_frame h
  | enumMake _ _ _ => exact returns_bind_pure_frame h
  | getEnumTag _ => exact returns_bind_pure_frame h
  | isEnumVariant _ _ => exact returns_bind_pure_frame h
  | arrayRepeat ty value =>
    simp only [evalExpr] at h
    obtain ⟨_, _, _, -, h⟩ := runI_bind _ _ _ _ _ _ _ _ h
    split at h
    · exact returns_bind_pure_frame h
    · exact (returns_throw h).elim
  | pointerCast value to =>
    simp only [evalExpr] at h
    obtain ⟨_, _, _, -, h⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨_, _, _, -, h⟩ := runI_bind _ _ _ _ _ _ _ _ h
    split at h
    · exact returns_pure_frame h
    · exact returns_pure_frame h
    · exact returns_pure_frame h
    · exact (returns_throw h).elim
  | «const» c =>
    simp only [evalExpr] at h
    split at h
    · exact returns_bind_pure_frame h
    · exact returns_bind_pure_frame h
    · exact returns_bind_pure_frame h
    · exact returns_bind_pure_frame h
    · exact (returns_throw h).elim
    · exact (returns_throw h).elim
  | codeRegionOffset t =>
    cases t with
    | resolved region =>
      simp only [evalExpr] at h
      split at h
      · obtain ⟨_, _, _, -, h⟩ := runI_bind _ _ _ _ _ _ _ _ h
        split at h
        · exact returns_bind_pure_frame h
        · obtain ⟨_, _, _, h, -⟩ := runI_bind _ _ _ _ _ _ _ _ h
          exact (returns_throw h).elim
      · exact (returns_throw h).elim
  | codeRegionLen t =>
    cases t with
    | resolved region =>
      simp only [evalExpr] at h
      split at h
      · obtain ⟨_, _, _, -, h⟩ := runI_bind _ _ _ _ _ _ _ _ h
        split at h
        · exact returns_bind_pure_frame h
        · obtain ⟨_, _, _, h, -⟩ := runI_bind _ _ _ _ _ _ _ _ h
          exact (returns_throw h).elim
      · exact (returns_throw h).elim



/-- `Frame.next` of a frame at a statement of its block, with its flag updates in range. -/
theorem Frame.next_noMal (fr : Frame) (block : Block) (statement : Statement)
    (hblock : fr.body.blocks[fr.block]? = some block) (hstmt : block.statements[fr.stmt]? = some statement)
    (hflags : ∀ drops, fr.body.drops = some drops → ∀ u ∈ drops.updates.toList, u.flag < fr.flags.size)
    (st : InterpState) (r : ρ) (s : σ) : NoMal (fr.next : InterpM ρ σ Frame) st r s := by
  unfold Frame.next
  have : (fr.body.blocks[fr.block]? >>= (·.statements[fr.stmt]?)) = some statement := by
    simp [hblock, hstmt]
  rw [this]
  refine NoMal.bind_returns (Returns.expectSome _ _ st r s) ?_
  obtain ⟨fr', h', -⟩ := fr.applyFlags_returns (.after statement.id) hflags st r s
  exact NoMal.bind_returns h' (NoMal.pure _ _ _ _)

/-- A `define` of an expression that `evalExpr` evaluates (no call, load, borrow or view, which
    `statementWork` matches first): if the evaluation does not fail `malformed`, nor does the
    statement.  `evalExpr` returns the frame it is given (`evalExpr_frame`), so the definition
    and `next` see the frame's body, block and flags. -/
theorem statementWork_define_noMal (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (statement : Statement) (result : ValueId) (expr : Expr)
    (hkind : statement.kind = .define result expr)
    (hexpr : (∀ a b c d, expr ≠ .call a b c d) ∧ (∀ p md, expr ≠ .load p md) ∧
      (∀ p k pr, expr ≠ .borrow p k pr) ∧ (∀ p a, expr ≠ .makeView p a))
    (block : Block) (hblock : fr.body.blocks[fr.block]? = some block)
    (hstmt : block.statements[fr.stmt]? = some statement)
    (hresult : result < fr.env.size)
    (hflags : ∀ drops, fr.body.drops = some drops → ∀ u ∈ drops.updates.toList, u.flag < fr.flags.size)
    (st : InterpState) (r : ρ) (s : σ)
    (heval : NoMal (evalExpr prog host fr expr) st r s) :
    NoMal (statementWork prog host m fr rest statement) st r s := by
  obtain ⟨hcall, hload, hborrow, hview⟩ := hexpr
  have hgoal : NoMal (do
      let (v, fr) ← evalExpr prog host fr expr
      pure (α := Machine) { m with frames := (← (← fr.define result v).next) :: rest }) st r s := by
    refine NoMal.bind heval fun ⟨v, fr'⟩ st₁ s₁ hret => ?_
    have hfr : fr' = fr := evalExpr_frame prog host fr expr st r s v fr' st₁ s₁ hret
    simp only [hfr]
    obtain ⟨fr₁, h₁, hs₁, hf₁, hb₁, hbl₁, hst₁⟩ := Frame.define_returns fr result v hresult st₁ r s₁
    refine NoMal.bind_returns h₁ ?_
    refine NoMal.bind (Frame.next_noMal fr₁ block statement (hb₁ ▸ hbl₁ ▸ hblock) (hst₁ ▸ hstmt) ?_
      st₁ r s₁) fun _ _ _ _ => NoMal.pure _ _ _ _
    · intro drops hd u hu; rw [hf₁]; exact hflags drops (hb₁ ▸ hd) u hu
  unfold statementWork
  rw [hkind]
  cases expr <;> first
    | exact absurd rfl (hcall _ _ _ _)
    | exact absurd rfl (hload _ _)
    | exact absurd rfl (hborrow _ _ _)
    | exact absurd rfl (hview _ _)
    | exact hgoal

end Fe.Sem
