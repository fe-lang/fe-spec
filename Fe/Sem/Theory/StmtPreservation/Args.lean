import Fe.Sem.Theory.StmtPreservation.Calls
import Fe.Sem.Theory.Run

/-!
# The arguments of a call

The values a call passes are of the types `argTypes` gives them when the checker accepts the call
(`BodyCtx.expr`'s `.call` case: each argument `callArgCompatible` with its parameter).  With it,
`Define` of a call of a body that takes no effect arguments, which leaves the `invoke` of the call
as the statement's work.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

theorem hasType_ref {prog : Program} {cells : Array (Option Value)} {k : Nat} {t : TypeId} {r : Ref}
    (h : hasType prog cells (k + 1) t (.ref r) = true) :
    ∃ info kd target, prog.types[t]? = some info ∧ info.kind = .capability kd target ∧
      refHasType prog cells k target r = true := by
  unfold hasType at h
  split at h <;> simp_all
  exact ⟨_, _, ⟨rfl, rfl⟩, h⟩

theorem hasType_cap_nonref {prog : Program} {cells : Array (Option Value)} {k : Nat} {t : TypeId}
    {info : TypeInfo} {kd : CapabilityKind} {target : TypeId} {x : Value}
    (hinfo : prog.types[t]? = some info) (hkind : info.kind = .capability kd target)
    (hx : ∀ r, x ≠ .ref r) : hasType prog cells (k + 1) t x = false := by
  unfold hasType
  obtain ⟨name, kind, memory, storage, pinned, dynString, dropGlue, needsDrop, dropImpl⟩ := info
  simp only at hkind
  subst hkind
  rw [hinfo]
  cases x <;> simp_all

theorem hasType_of_cap {prog : Program} {cells : Array (Option Value)} {k : Nat} {t : TypeId}
    {info : TypeInfo} {kd : CapabilityKind} {target : TypeId} {r : Ref}
    (hinfo : prog.types[t]? = some info) (hkind : info.kind = .capability kd target)
    (h : refHasType prog cells k target r = true) : hasType prog cells (k + 1) t (.ref r) = true := by
  unfold hasType
  obtain ⟨name, kind, memory, storage, pinned, dynString, dropGlue, needsDrop, dropImpl⟩ := info
  simp only at hkind
  subst hkind
  rw [hinfo]
  exact h

/-- An argument of type `actual`, passed for a parameter of type `expected` the checker finds it
    compatible with, is of the type `argTypes` gives it. -/
theorem arg_typed (prog : Program) (name : String) (func : Func) (body : Body)
    (cells : Array (Option Value)) (k : Nat) (actual expected : TypeId) (x : Value)
    (hx : hasType prog cells (k + 1) actual x = true)
    (hc : (BodyCtx.mk prog name func body).callArgCompatible actual expected = true) :
    hasType prog cells (k + 1)
      (match x, prog.types[expected]?.map (fun i : TypeInfo => i.kind) with
        | .ref _, _ => (expected, x)
        | _, some (TyKind.capability _ target) => (target, x)
        | _, _ => (expected, x)).1
      (match x, prog.types[expected]?.map (fun i : TypeInfo => i.kind) with
        | .ref _, _ => (expected, x)
        | _, some (TyKind.capability _ target) => (target, x)
        | _, _ => (expected, x)).2 = true := by
  unfold BodyCtx.callArgCompatible at hc
  simp only [kind?] at hc
  by_cases hxr : ∃ r, x = .ref r
  · obtain ⟨r, rfl⟩ := hxr
    simp only
    obtain ⟨ia, kda, ta, hia, hka, hr⟩ := hasType_ref hx
    rw [hia] at hc
    simp only [Option.map_some, hka] at hc
    cases hie : prog.types[expected]? with
    | none => simp [hie] at hc; subst hc; exact hx
    | some ie =>
      rw [hie] at hc
      simp only [Option.map_some] at hc
      split at hc
      · rename_i _ _ ak at_ ek et h1 h2
        simp only [Option.some.injEq] at h1 h2
        obtain ⟨rfl, rfl⟩ := TyKind.capability.inj h1
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨-, rfl⟩ := hc
        exact hasType_of_cap hie h2 hr
      · simp_all
      · simp only [beq_iff_eq] at hc; subst hc; exact hx
  · have hxr' : ∀ r, x ≠ .ref r := fun r h => hxr ⟨r, h⟩
    have hsplit : ∀ o : Option TyKind, (match x, o with
        | .ref _, _ => (expected, x)
        | _, some (TyKind.capability _ target) => (target, x)
        | _, _ => (expected, x)) = (match o with
        | some (TyKind.capability _ target) => (target, x)
        | _ => (expected, x)) := by
      intro o
      cases x <;> first
        | exact absurd rfl (hxr' _)
        | (cases o <;> try (rename_i kk; cases kk)) <;> rfl
    rw [hsplit]
    cases hia : prog.types[actual]? with
    | none => simp [hasType, hia] at hx
    | some ia =>
      have hacap : ∀ kd ta, ia.kind ≠ .capability kd ta := by
        intro kd ta hk
        rw [hasType_cap_nonref hia hk hxr'] at hx
        cases hx
      rw [hia] at hc
      simp only [Option.map_some] at hc
      split at hc
      · rename_i _ _ ak at_ ek et h1 h2
        simp only [Option.some.injEq] at h1
        exact absurd h1 (hacap _ _)
      · rename_i kd et heq _
        simp only [heq, beq_iff_eq] at hc ⊢
        subst hc
        exact hx
      · rename_i hn2 _
        split
        · rename_i _ target h4
          exact absurd h4 (hn2 _ _)
        · simp only [beq_iff_eq] at hc; subst hc; exact hx

/-- The arguments of a call statement the checker accepts: each argument with a parameter type is
    `callArgCompatible` with it (`BodyCtx.expr`, `.call`: `checkThat (c.callArgCompatible argTy
    param)` for each `(arg, some param)` of `args.zip (paramTys callee)`). -/
def CallArgsChecked (prog : Program) (name : String) (func : Func) (body : Body) (f : Func)
    (args : Array Operand) : Prop :=
  ∀ (i : Nat) (a : Operand) (param : TypeId), args[i]? = some a →
    (BodyCtx.paramTys f)[i]? = some (some param) → ∃ info : ValueInfo, body.values[a.value]? = some info ∧
      (BodyCtx.mk prog name func body).callArgCompatible info.ty param = true

theorem argTypes_typed (prog : Program) (cells : Array (Option Value)) (fr : Frame) (name : String)
    (func : Func) (callee : FuncId) (f : Func) (hf : prog.funcs[callee]? = some f)
    (args : Array Operand) (argValues : Array Value) (hlen : argValues.size = args.size)
    (hvals : ∀ (i : Nat) (a : Operand) (x : Value), args[i]? = some a → argValues[i]? = some x →
      fr.env[a.value]? = some (some x))
    (henv : EnvTyped prog cells fr) (hcompat : CallArgsChecked prog name func fr.body f args) :
    ∀ p ∈ argTypes prog callee argValues, hasType prog cells (typeFuel prog cells) p.1 p.2 = true := by
  intro p hp
  unfold argTypes at hp
  rw [hf] at hp
  simp only [List.mem_filterMap, Array.mem_toList_iff] at hp
  obtain ⟨⟨ty?, x⟩, hmem, hmap⟩ := hp
  rw [Array.mem_iff_getElem?] at hmem
  obtain ⟨i, hi⟩ := hmem
  rw [Array.getElem?_zip_eq_some] at hi
  obtain ⟨hty, hx⟩ := hi
  cases ty? with
  | none => simp at hmap
  | some ty =>
    simp only [Option.map_some, Option.some.injEq] at hmap
    have hia : i < args.size := by
      rw [← hlen]
      rcases Nat.lt_or_ge i argValues.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hx; cases hx
    obtain ⟨info, hinfo, hc⟩ := hcompat i args[i] ty (Array.getElem?_eq_getElem hia) hty
    have hxt := henv _ x info (hvals i _ x (Array.getElem?_eq_getElem hia) hx) hinfo
    obtain ⟨k, hk⟩ := typeFuel_succ prog cells
    rw [hk] at hxt ⊢
    have := arg_typed prog name func fr.body cells k info.ty ty x hxt hc
    rw [← hmap]
    revert this
    generalize Option.map (fun x => x.kind) prog.types[ty]? = o
    cases x <;> cases o <;> (try (rename_i kk; cases kk)) <;> exact id

theorem spec_list_mapM_value (fr : Frame) :
    ∀ l : List Operand, Spec (l.mapM (fun a => fr.value a.value) : InterpM ρ σ (List Value))
      fun xs => xs.length = l.length ∧
        ∀ (i : Nat) (a : Operand) (x : Value), l[i]? = some a → xs[i]? = some x →
          fr.env[a.value]? = some (some x)
  | [] => by
    rw [List.mapM_nil]
    exact spec_pure _ ⟨rfl, fun _ _ _ h => by simp at h⟩
  | a :: l => by
    rw [List.mapM_cons]
    intro st r s xs st' s' h
    obtain ⟨x, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨hx, rfl, rfl⟩ := value_run _ _ _ _ _ _ _ _ h₁
    obtain ⟨ys, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
    obtain ⟨rfl, rfl, hlen, hys⟩ := spec_list_mapM_value fr l _ _ _ _ _ _ h₂
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₃
    refine ⟨rfl, rfl, by simp [hlen], fun i b y hb hy => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hy
      subst hb hy
      exact hx
    | succ i => exact hys i b y (by simpa using hb) (by simpa using hy)

/-- `Define` of a call of a body with no effect arguments: the statement's work is the `invoke`
    of the call, whose arguments are of their parameters' types. -/
theorem statementWork_define_call_body (prog : Program) (host : Host ρ σ) (m : Machine)
    (fr : Frame) (rest : List Frame) (statement : Statement) (result : ValueId) (callSite : String)
    (callee : FuncId) (args : Array Operand) (effectArgs : Array EffectArg) (f : Func)
    (owner : Owner) (projection dropImpl : Bool) (resultTy : TypeId) (body : Body) (name : String)
    (func : Func)
    (hkind : statement.kind = .define result (.call callSite callee args effectArgs))
    (hf : prog.funcs[callee]? = some f) (hfk : f.kind = .body owner projection dropImpl resultTy body)
    (heffects : effectArgs.toList = []) (hargs : CallArgsChecked prog name func fr.body f args)
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (hviol : Machine.violation prog st.cells m = none) (hm : m.frames = fr :: rest)
    (hrun : RunsTo (statementWork prog host m fr rest statement) st r s m' st' s') :
    Machine.violation prog st'.cells m' = none := by
  have hfr : FrameOk prog st.cells 1023 fr :=
    (violation_eq_none _ _ _).1 hviol fr (by rw [hm]; exact List.mem_cons_self)
  simp only [statementWork, hkind] at hrun
  obtain ⟨f', st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hf', rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₁
  rw [hf] at hf'
  cases hf'
  obtain ⟨argValues, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  rw [Array.mapM_eq_mapM_toList, map_eq_pure_bind] at h₂
  obtain ⟨vs, st₃, s₃, h₂, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨rfl, rfl, hlen, hvals⟩ := spec_list_mapM_value fr args.toList _ _ _ _ _ _ h₂
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₄
  rw [hfk] at h₃
  simp only [heffects] at h₃
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₃
  refine violation_top hviol hm _ fun h => frameOk_set_work h _ ?_ ?_
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst hi
    refine ⟨fun p hp => ?_, by simp [itemRefs]⟩
    simp only [itemValues] at hp
    refine argTypes_typed prog st'.cells fr name func callee f hf args _ ?_ ?_ h.env hargs p hp
    · simpa using hlen
    · intro i a x ha hx
      exact hvals i a x (by simpa using ha) (by simpa using hx)
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst hi
    rfl

end Fe.Sem
