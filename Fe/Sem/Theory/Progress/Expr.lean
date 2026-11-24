import Fe.Sem.Theory.Progress.Pure

/-!
# No `malformed`: expressions

`evalExpr` form by form.  The hypotheses are the typing rule of the expression
(`BodyCtx.expr result e = .ok ()`), that the values the expression uses are defined in the frame
(`statementUses`; `checkDefinedBeforeUse` and the frame's position give it, see `FrameWf` and
finding C1), and that the frame's values are of their types (`EnvTyped`, the `own` clause of
`frameViolation`).
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- `v` is defined in the frame. -/
def Defined (fr : Frame) (v : ValueId) : Prop := ∃ x, fr.env[v]? = some (some x)

theorem Returns.map {α β : Type} {x : InterpM ρ σ α} {f : α → β} {st : InterpState} {r : ρ}
    {s : σ} {a : α} {st' : InterpState} {s' : σ} (h : Returns x st r s a st' s') :
    Returns (f <$> x) st r s (f a) st' s' := by
  rw [map_eq_pure_bind]
  exact Returns.bind h (Returns.pure _ _ _ _)

theorem NoMal.map {α β : Type} {x : InterpM ρ σ α} {f : α → β} {st : InterpState} {r : ρ}
    {s : σ} (h : NoMal x st r s) : NoMal (f <$> x) st r s := by
  rw [map_eq_pure_bind]
  exact NoMal.bind h fun _ _ _ _ => NoMal.pure _ _ _ _

/-- Reading defined operands, in order. -/
theorem values_returns (fr : Frame) (st : InterpState) (r : ρ) (s : σ) :
    ∀ (ops : List Operand), (∀ o ∈ ops, Defined fr o.value) →
      ∃ xs, Returns (ops.mapM (fun o => fr.value o.value) : InterpM ρ σ (List Value)) st r s xs st s
  | [], _ => ⟨[], by simpa using Returns.pure [] st r s⟩
  | o :: ops, h => by
    obtain ⟨x, hx⟩ := h o (List.mem_cons_self ..)
    obtain ⟨xs, hxs⟩ := values_returns fr st r s ops fun o' ho' => h o' (List.mem_cons_of_mem _ ho')
    refine ⟨x :: xs, ?_⟩
    simp only [List.mapM_cons]
    exact Returns.bind (Frame.value_returns fr o.value x hx st r s)
      (Returns.bind hxs (Returns.pure _ _ _ _))

theorem values_returns_array (fr : Frame) (st : InterpState) (r : ρ) (s : σ) (ops : Array Operand)
    (h : ∀ o ∈ ops.toList, Defined fr o.value) :
    ∃ xs, Returns (ops.mapM (fun o => fr.value o.value) : InterpM ρ σ (Array Value)) st r s xs st s := by
  obtain ⟨xs, hxs⟩ := values_returns fr st r s ops.toList h
  exact ⟨xs.toArray, by rw [Array.mapM_eq_mapM_toList]; exact Returns.map hxs⟩

/-- The type of a value the body has, from the typing rules' lookup. -/
theorem valueTy_ok {c : BodyCtx} {v : ValueId} {ty : TypeId} (h : c.valueTy v = .ok ty) :
    ∃ info, c.body.values[v]? = some info ∧ info.ty = ty := by
  unfold BodyCtx.valueTy at h
  split at h
  · rename_i info hinfo
    exact ⟨info, hinfo, by cases h; rfl⟩
  · cases h

/-- A typed value of an integer type is an integer. -/
theorem hasType_int_shape {prog : Program} {cells : Array (Option Value)} {fuel : Nat} {ty : TypeId}
    {v : Value} (h : hasType prog cells fuel ty v = true) {info : TypeInfo}
    (hinfo : prog.types[ty]? = some info) {bits : Nat} {signed : Bool}
    (hk : info.kind = .int bits signed) : ∃ n, v = .int n ∧ (⟨bits, signed⟩ : IntTy).fits n := by
  cases fuel with
  | zero => simp [hasType] at h
  | succ fuel =>
    obtain ⟨name, kind, m, st, p, d, g, nd, di⟩ := info
    simp only at hk
    subst hk
    unfold hasType at h
    rw [hinfo] at h
    cases v <;> simp_all

/-- A typed value of a pointer type is a pointer. -/
theorem hasType_ptr_shape {prog : Program} {cells : Array (Option Value)} {fuel : Nat} {ty : TypeId}
    {v : Value} (h : hasType prog cells fuel ty v = true) {info : TypeInfo}
    (hinfo : prog.types[ty]? = some info) {pointee : TypeId} {space : AddressSpace}
    (hk : info.kind = .ptr pointee space) : ∃ a, v = .ptr a := by
  cases fuel with
  | zero => simp [hasType] at h
  | succ fuel =>
    obtain ⟨name, kind, m, st, p, d, g, nd, di⟩ := info
    simp only at hk
    subst hk
    unfold hasType at h
    rw [hinfo] at h
    cases v <;> simp_all

/-- A typed value of an enum type is a variant of it. -/
theorem hasType_enum_shape {prog : Program} {cells : Array (Option Value)} {fuel : Nat} {ty : TypeId}
    {v : Value} (h : hasType prog cells fuel ty v = true) {info : TypeInfo}
    (hinfo : prog.types[ty]? = some info) {variants : Array VariantInfo}
    (hk : info.kind = .enum variants) : ∃ i xs, v = .variant i xs ∧ i < variants.size := by
  cases fuel with
  | zero => simp [hasType] at h
  | succ fuel =>
    obtain ⟨name, kind, m, st, p, d, g, nd, di⟩ := info
    simp only at hk
    subst hk
    unfold hasType at h
    rw [hinfo] at h
    cases v with
    | variant i xs =>
      refine ⟨i, xs, rfl, ?_⟩
      simp only at h
      cases hv : variants[i]? with
      | none => simp [hv] at h
      | some _ => exact (Array.getElem?_eq_some_iff.mp hv).1
    | _ => simp at h

/-! ## The forms -/

section
variable (prog : Program) (host : Host ρ σ) (fr : Frame) (st : InterpState) (r : ρ) (s : σ)

theorem evalExpr_forward_noMal (src : Operand) (h : Defined fr src.value) :
    NoMal (evalExpr prog host fr (.forward src)) st r s := by
  obtain ⟨x, hx⟩ := h
  exact NoMal.bind_returns (Frame.value_returns fr _ x hx st r s) (NoMal.pure _ _ _ _)

theorem evalExpr_structuralRepack_noMal (src : Operand) (mapping : Array RepackField)
    (h : Defined fr src.value) : NoMal (evalExpr prog host fr (.structuralRepack src mapping)) st r s := by
  obtain ⟨x, hx⟩ := h
  exact NoMal.bind_returns (Frame.value_returns fr _ x hx st r s) (NoMal.pure _ _ _ _)

theorem evalExpr_codeRegionRef_noMal (region : CodeRegion) :
    NoMal (evalExpr prog host fr (.codeRegionRef region)) st r s :=
  NoMal.pure _ _ _ _

/-- A code region of a named root (finding C11 for an unnamed one). -/
theorem evalExpr_codeRegion_noMal (name : String) (len : Bool) :
    NoMal (evalExpr prog host fr (if len then .codeRegionLen (.resolved (.manualContractRoot (some name)))
      else .codeRegionOffset (.resolved (.manualContractRoot (some name))))) st r s := by
  cases len <;>
  · simp only [evalExpr, Bool.false_eq_true, ↓reduceIte]
    refine NoMal.bind (NoMal.liftHost _ _ _ _) fun region _ _ _ => ?_
    cases region with
    | none => exact NoMal.bind (NoMal.unsupported _ _ _ _) fun _ _ _ _ => NoMal.pure _ _ _ _
    | some p => exact NoMal.bind_returns (Returns.pure p _ _ _) (NoMal.pure _ _ _ _)

theorem evalExpr_aggregateMake_noMal (ty : TypeId) (fields : Array Operand)
    (h : ∀ o ∈ fields.toList, Defined fr o.value) :
    NoMal (evalExpr prog host fr (.aggregateMake ty fields)) st r s := by
  obtain ⟨xs, hxs⟩ := values_returns_array fr st r s fields h
  exact NoMal.bind_returns hxs (NoMal.pure _ _ _ _)

theorem evalExpr_enumMake_noMal (ty : TypeId) (variant : Nat) (fields : Array Operand)
    (h : ∀ o ∈ fields.toList, Defined fr o.value) :
    NoMal (evalExpr prog host fr (.enumMake ty variant fields)) st r s := by
  obtain ⟨xs, hxs⟩ := values_returns_array fr st r s fields h
  exact NoMal.bind_returns hxs (NoMal.pure _ _ _ _)

/-- `ArrayRepeat`: `Verify.expr .arrayRepeat` makes the type an array. -/
theorem evalExpr_arrayRepeat_noMal (name : String) (func : Func) (result : ValueId) (ty : TypeId)
    (value : Operand) (hty : (BodyCtx.mk prog name func fr.body).expr result (.arrayRepeat ty value) = .ok ())
    (h : Defined fr value.value) :
    NoMal (evalExpr prog host fr (.arrayRepeat ty value)) st r s := by
  obtain ⟨x, hx⟩ := h
  simp only [BodyCtx.expr, bind, Except.bind] at hty
  split at hty
  · cases hty
  · rename_i resTy _
    simp only [kindOf] at hty
    cases hinfo : prog.types[ty]? with
    | none => simp [hinfo, throw, throwThe, MonadExceptOf.throw] at hty
    | some info =>
      simp only [hinfo, pure, Except.pure] at hty
      split at hty
      · rename_i elem len hk
        simp only [evalExpr]
        refine NoMal.bind_returns (typeInfo_returns prog ty info hinfo st r s) ?_
        simp only [hk]
        exact NoMal.bind_returns (Frame.value_returns fr _ x hx st r s) (NoMal.pure _ _ _ _)
      · rename_i hk
        simp [checkThat, throw, throwThe, MonadExceptOf.throw] at hty

/-- `Unary`: an integer operand is of an integer type (`hasType`). -/
theorem evalExpr_unary_noMal (op : UnOp) (value : Operand) (info : ValueInfo)
    (hinfo : fr.body.values[value.value]? = some info) (henv : EnvTyped prog st.cells fr)
    (h : Defined fr value.value) :
    NoMal (evalExpr prog host fr (.unary op value)) st r s := by
  obtain ⟨x, hx⟩ := h
  simp only [evalExpr]
  refine NoMal.bind_returns (Frame.valueTy_returns fr _ info hinfo st r s) ?_
  refine NoMal.bind_returns (Frame.value_returns fr _ x hx st r s) ?_
  refine NoMal.bind (unaryValue_noMal prog info.ty op x ?_ st r s) fun _ _ _ _ => NoMal.pure _ _ _ _
  intro n hn
  subst hn
  obtain ⟨t, ht, _⟩ := intTy?_of_hasType_int prog _ _ _ n (henv _ _ _ hx hinfo)
  simp [ht]

/-- `Binary`: as `Unary`, for the left operand, whose type `binaryValue` takes. -/
theorem evalExpr_binary_noMal (op : BinOp) (lhs rhs : Operand) (info : ValueInfo)
    (hinfo : fr.body.values[lhs.value]? = some info) (henv : EnvTyped prog st.cells fr)
    (hl : Defined fr lhs.value) (hr : Defined fr rhs.value) :
    NoMal (evalExpr prog host fr (.binary op lhs rhs)) st r s := by
  obtain ⟨x, hx⟩ := hl
  obtain ⟨y, hy⟩ := hr
  simp only [evalExpr]
  refine NoMal.bind_returns (Frame.valueTy_returns fr _ info hinfo st r s) ?_
  refine NoMal.bind_returns (Frame.value_returns fr _ x hx st r s) ?_
  refine NoMal.bind_returns (Frame.value_returns fr _ y hy st r s) ?_
  refine NoMal.bind (binaryValue_noMal prog info.ty op x y ?_ st r s) fun _ _ _ _ => NoMal.pure _ _ _ _
  intro n hn
  subst hn
  obtain ⟨t, ht, _⟩ := intTy?_of_hasType_int prog _ _ _ n (henv _ _ _ hx hinfo)
  simp [ht]

/-- `PointerCast`: `Verify.expr .pointerCast` allows a pointer to a pointer or an integer, and an
    integer to a pointer; the value is of its type (`hasType`). -/
theorem evalExpr_pointerCast_noMal (name : String) (func : Func) (result : ValueId)
    (value : Operand) (to : TypeId) (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.pointerCast value to) = .ok ())
    (hinfo : fr.body.values[value.value]? = some info) (henv : EnvTyped prog st.cells fr)
    (h : Defined fr value.value) :
    NoMal (evalExpr prog host fr (.pointerCast value to)) st r s := by
  obtain ⟨x, hx⟩ := h
  have hxty := henv _ _ _ hx hinfo
  simp only [evalExpr]
  refine NoMal.bind_returns (Frame.value_returns fr _ x hx st r s) ?_
  cases hres : fr.body.values[result]? with
  | none => simp [BodyCtx.expr, BodyCtx.valueTy, hres, throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind] at hty
  | some resInfo =>
  cases hto : prog.types[to]? with
  | none =>
    cases hfrom : prog.types[info.ty]? with
    | none => simp [BodyCtx.expr, BodyCtx.operandTy, BodyCtx.valueTy, hres, hinfo, kind?, hfrom,
        hto, checkThat, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hty
    | some fromInfo =>
      cases hk : fromInfo.kind <;>
      simp [BodyCtx.expr, BodyCtx.operandTy, BodyCtx.valueTy, hres, hinfo, kind?, hfrom, hto, hk,
        isInt, checkThat, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hty
  | some toInfo =>
    refine NoMal.bind_returns (typeInfo_returns prog to toInfo hto st r s) ?_
    cases hfrom : prog.types[info.ty]? with
    | none =>
      cases hk' : toInfo.kind <;>
      simp [BodyCtx.expr, BodyCtx.operandTy, BodyCtx.valueTy, hres, hinfo, kind?, hfrom, hto, hk',
        isInt, checkThat, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hty
    | some fromInfo =>
      cases hk : fromInfo.kind <;> cases hk' : toInfo.kind <;>
      simp [BodyCtx.expr, BodyCtx.operandTy, BodyCtx.valueTy, hres, hinfo, kind?, hfrom, hto, hk,
        hk', isInt, checkThat, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hty <;>
      first
      | exact (hasType_ptr_shape hxty hfrom hk).elim fun a ha => by subst ha; exact NoMal.pure _ _ _ _
      | exact (hasType_int_shape hxty hfrom hk).elim fun n ⟨hn, _⟩ => by subst hn; exact NoMal.pure _ _ _ _

end

end Fe.Sem
