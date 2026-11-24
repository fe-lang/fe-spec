import Fe.Sem.Theory.Run
import Fe.Sem.Theory.CellCodec

/-!
# Preservation for expressions

`evalExpr` on an expression the typing rules accept (`BodyCtx.expr`), in a frame whose values
are of their types (`EnvTyped`), gives a value of the result's type, for the forms whose result
the rules determine: `Forward` (`evalExpr_forward`), `Unary`, `Binary`, `IsEnumVariant`,
`GetEnumTag`, `PointerCast`, `CodeRegionOffset`/`Len`, `AggregateMake`, `EnumMake`,
`ArrayRepeat`.  Integer results need the type table's integer widths (`IntWidths`), which
`checkTypeTable` checks: every width is one of 8, 16, …, 256.
-/

set_option linter.unusedSimpArgs false

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- `IsEnumVariant` gives a `bool`, which its result is. -/
theorem evalExpr_isEnumVariant (prog : Program) (host : Host ρ σ) (fr : Frame) (src : Operand)
    (variant : Nat) (name : String) (func : Func) (result : ValueId) (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.isEnumVariant src variant) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (hrun : runI (evalExpr prog host fr (.isEnumVariant src variant)) st r s =
      some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys (typeFuel prog) info.ty v = true := by
  simp only [BodyCtx.expr, BodyCtx.valueTy, hinfo, bind, Except.bind, pure, Except.pure] at hty
  have hb : isBool prog info.ty = true := by
    split at hty
    · simp at hty
    split at hty
    · simp at hty
    split at hty
    · have := checkThat_ok hty; simp at this; exact this.1
    · simp [checkThat, throw, throwThe, MonadExceptOf.throw] at hty
  simp only [evalExpr] at hrun
  obtain ⟨tag, st₁, s₁, _, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp
  cases hv
  obtain ⟨k, hk⟩ := typeFuel_succ prog
  rw [hk]
  exact hasType_bool _ _ _ _ hb _

/-- `Unary` gives a value of its result's type: `not` a `bool`, `neg` and `bitNot` an integer of
    the operand's type. -/
theorem evalExpr_unary (prog : Program) (host : Host ρ σ) (widths : IntWidths prog) (fr : Frame)
    (src : Operand) (op : UnOp) (name : String) (func : Func) (result : ValueId) (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.unary op src) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (henv : EnvTyped prog st.tys fr)
    (hrun : runI (evalExpr prog host fr (.unary op src)) st r s =
      some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys (typeFuel prog) info.ty v = true := by
  cases hsrc : fr.body.values[src.value]? with
  | none =>
    simp [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hty
  | some srcInfo =>
  simp only [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, pure_bind] at hty
  obtain ⟨-, h1⟩ := checkThat_bind_ok hty
  obtain ⟨-, h2⟩ := checkThat_bind_ok h1
  have hok := checkThat_ok h2
  simp only [evalExpr, valueTy_eq fr hsrc, pure_bind] at hrun
  obtain ⟨a, st₁, s₁, ha, hrest⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hat, rfl, rfl⟩ := value_typed henv ha hsrc
  obtain ⟨w, st₂, s₂, hw, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hrest
  obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp
  cases hv
  cases op with
  | not =>
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hbs, hbr⟩ := hok
    have : kind? prog srcInfo.ty = some .bool := by simpa [isBool] using hbs
    obtain ⟨ti, hti, htk⟩ := kind?_some this
    cases a <;> simp only [unaryValue, unsupported] at hw
    all_goals first
      | (obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hw
         exact hasType_bool_fuel _ _ _ hbr _)
      | exact absurd hw (runI_throw_ne _ _ _ _ _ _ _)
      | skip
  | neg mode =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨heq, hint⟩ := hok
    obtain ⟨bits, hkd⟩ : ∃ bits, kind? prog srcInfo.ty = some (.int bits true) := by
      revert hint; split
      · intro _; exact ⟨_, by assumption⟩
      · simp
    obtain ⟨ti, hti, htk⟩ := kind?_some hkd
    obtain ⟨n, rfl, -⟩ := hasType_int_inv hti htk hat
    simp only [unaryValue, intTyOf_eq prog hti htk, pure_bind, map_eq_pure_bind] at hw
    obtain ⟨m, st₃, s₃, hm, hp'⟩ := runI_bind _ _ _ _ _ _ _ _ hw
    obtain ⟨hneg, rfl, rfl⟩ := runI_liftOp _ _ _ _ _ _ _ hm
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp'
    rw [← heq]
    exact hasType_int_fuel _ _ _ ti bits true hti htk _
      (IntTy.neg_fits _ (by have := (widths _ _ _ _ hti htk).1; simp; omega) _ _ _ hneg)
  | bitNot =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨heq, hint⟩ := hok
    obtain ⟨bits, signed, hkd⟩ : ∃ bits signed, kind? prog srcInfo.ty = some (.int bits signed) := by
      unfold isInt at hint
      revert hint; split
      · intro _; exact ⟨_, _, by assumption⟩
      · simp
    obtain ⟨ti, hti, htk⟩ := kind?_some hkd
    obtain ⟨n, rfl, -⟩ := hasType_int_inv hti htk hat
    simp only [unaryValue, intTyOf_eq prog hti htk, pure_bind] at hw
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hw
    rw [← heq]
    exact hasType_int_fuel _ _ _ ti bits signed hti htk _
      (IntTy.bitNot_fits _ (by have := (widths _ _ _ _ hti htk).1; simp; omega) _)
/-- A comparison gives a `bool`. -/
theorem binaryValue_comp (prog : Program) (ty : TypeId) (c : CompOp) (a b v : Value)
    (st st' : InterpState) (r : ρ) (s s' : σ)
    (h : runI (binaryValue prog ty (.comp c) a b : InterpM ρ σ Value) st r s =
      some (.ok (.ok (v, st'), s'))) : ∃ x, v = .bool x := by
  unfold binaryValue at h
  split at h
  all_goals first
    | (obtain ⟨rfl, -, -⟩ := runI_pure _ _ _ _ _ _ _ h; exact ⟨_, rfl⟩)
    | exact absurd h (runI_throw_ne _ _ _ _ _ _ _)
    | (rename_i hne; exact absurd rfl (hne _ _ _ rfl rfl))

/-- `Binary` gives a value of its result's type: a comparison a `bool`; an arithmetic or bitwise
    operation on integers an integer of the operands' type (`arith_fits`), on `bool`s a `bool`. -/
theorem evalExpr_binary (prog : Program) (host : Host ρ σ) (widths : IntWidths prog) (fr : Frame)
    (lhs rhs : Operand) (op : BinOp) (name : String) (func : Func) (result : ValueId)
    (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.binary op lhs rhs) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (henv : EnvTyped prog st.tys fr)
    (hrun : runI (evalExpr prog host fr (.binary op lhs rhs)) st r s =
      some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys (typeFuel prog) info.ty v = true := by
  cases hl : fr.body.values[lhs.value]? with
  | none =>
    simp [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hl, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hty
  | some lInfo =>
  cases hr : fr.body.values[rhs.value]? with
  | none =>
    simp [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hl, hr, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, checkThat] at hty
    split at hty <;> simp_all
  | some rInfo =>
  simp only [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hl, hr, pure_bind] at hty
  obtain ⟨-, h1⟩ := checkThat_bind_ok hty
  obtain ⟨-, h2⟩ := checkThat_bind_ok h1
  obtain ⟨-, h3⟩ := checkThat_bind_ok h2
  have hok := checkThat_ok h3
  simp only [evalExpr, valueTy_eq fr hl, pure_bind] at hrun
  obtain ⟨a, st₁, s₁, ha, hrest⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hat, rfl, rfl⟩ := value_typed henv ha hl
  obtain ⟨b, st₂, s₂, hb, hrest₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrest
  obtain ⟨hbt, rfl, rfl⟩ := value_typed henv hb hr
  obtain ⟨w, st₃, s₃, hw, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hrest₂
  obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp
  cases hv
  cases op with
  | comp c =>
    simp only [Bool.and_eq_true] at hok
    obtain ⟨x, rfl⟩ := binaryValue_comp prog _ c a b _ _ _ _ _ _ hw
    exact hasType_bool_fuel _ _ _ hok.1.2 _
  | _ =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hok
    obtain ⟨⟨heq, heq'⟩, hkind⟩ := hok
    rcases hkind with hint | ⟨hbool, hop⟩
    · obtain ⟨ti, bits, signed, hti, htk⟩ := isInt_some hint
      obtain ⟨x, rfl, hx⟩ := hasType_int_inv hti htk hat
      rw [← heq] at hbt
      obtain ⟨y, rfl, -⟩ := hasType_int_inv hti htk hbt
      simp only [binaryValue, intTyOf_eq prog hti htk, pure_bind, map_eq_pure_bind] at hw
      obtain ⟨m, st₄, s₄, hm, hp'⟩ := runI_bind _ _ _ _ _ _ _ _ hw
      obtain ⟨harith, rfl, rfl⟩ := runI_liftOp _ _ _ _ _ _ _ hm
      obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp'
      rw [← heq']
      exact hasType_int_fuel _ _ _ ti bits signed hti htk _
        (IntTy.arith_fits _ (widths _ _ _ _ hti htk).1 _ _ _ _ hx harith)
    · obtain ⟨x, rfl⟩ := hasType_bool_inv hbool hat
      rw [← heq] at hbt
      obtain ⟨y, rfl⟩ := hasType_bool_inv hbool hbt
      simp only [binaryValue] at hw hop
      first
        | (obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hw
           rw [← heq']; exact hasType_bool_fuel _ _ _ hbool _)
        | simp at hop

/-- `CodeRegionOffset` and `CodeRegionLen` give a `u256`: the host's offset or length modulo
    `2 ^ 256`. -/
theorem evalExpr_codeRegion (prog : Program) (host : Host ρ σ) (fr : Frame) (e : Expr)
    (target : CodeRegionTarget) (he : e = .codeRegionOffset target ∨ e = .codeRegionLen target)
    (name : String) (func : Func) (result : ValueId) (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result e = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (hrun : runI (evalExpr prog host fr e) st r s = some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys (typeFuel prog) info.ty v = true := by
  have hk : kind? prog info.ty = some (.int 256 false) := by
    rcases he with rfl | rfl <;>
    · simp only [BodyCtx.expr, BodyCtx.valueTy, hinfo, pure_bind] at hty
      simpa using checkThat_ok hty
  obtain ⟨ti, hti, htk⟩ := kind?_some hk
  obtain ⟨n, rfl⟩ : ∃ n, v = .int (n % wordMod) := by
    obtain ⟨region⟩ := target
    obtain ⟨name?⟩ := region
    rcases he with rfl | rfl <;> simp only [evalExpr] at hrun <;> cases name? <;>
      simp only [malformed, unsupported] at hrun
    all_goals first
      | exact absurd hrun (runI_throw_ne _ _ _ _ _ _ _)
      | (obtain ⟨o, st₁, s₁, -, hrest⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
         split at hrest
         · obtain ⟨p, st₂, s₂, -, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hrest
           obtain ⟨hv, -, -⟩ := runI_pure _ _ _ _ _ _ _ hp
           cases hv
           exact ⟨_, rfl⟩
         · exact absurd hrest (runI_throw_bind_ne _ _ _ _ _ _ _ _))
  refine hasType_int_fuel _ _ _ ti 256 false hti htk _ ?_
  have h0 := Int.emod_nonneg n (show (wordMod : Int) ≠ 0 by decide)
  have h1 := Int.emod_lt_of_pos n (show (0 : Int) < wordMod by decide)
  rw [IntTy.fits_iff]
  simp only [IntTy.min, IntTy.max, Bool.false_eq_true, ↓reduceIte]
  unfold wordMod at h0 h1 ⊢
  omega

/-- `PointerCast` gives a value of its target type: a pointer kept, a pointer's address wrapped
    into an integer type, an integer's bit pattern as an address. -/
theorem evalExpr_pointerCast (prog : Program) (host : Host ρ σ) (widths : IntWidths prog)
    (fr : Frame) (src : Operand) (to : TypeId) (name : String) (func : Func) (result : ValueId)
    (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.pointerCast src to) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (henv : EnvTyped prog st.tys fr)
    (hrun : runI (evalExpr prog host fr (.pointerCast src to)) st r s =
      some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys (typeFuel prog) info.ty v = true := by
  cases hsrc : fr.body.values[src.value]? with
  | none =>
    simp [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hty
  | some srcInfo =>
  simp only [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, pure_bind] at hty
  have hok := checkThat_ok hty
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨-, rfl⟩ := hok
  simp only [evalExpr] at hrun
  obtain ⟨a, st₁, s₁, ha, hrest⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hat, rfl, rfl⟩ := value_typed henv ha hsrc
  obtain ⟨ti, st₂, s₂, hrunTi, hrest₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrest
  obtain ⟨hti, rfl, rfl⟩ := typeInfo_run hrunTi
  obtain ⟨tname, tkind, _⟩ := ti
  cases a <;> cases tkind <;> simp only [malformed] at hrest₂
  all_goals first
    | exact absurd hrest₂ (runI_throw_ne _ _ _ _ _ _ _)
    | skip
  · obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hrest₂
    cases hv
    exact hasType_ptr _ _ _ _ hti _ _ (by rfl) _ (toNat_emod_lt _)
  · obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hrest₂
    cases hv
    exact hasType_int_fuel _ _ _ _ _ _ hti (by rfl) _
      (IntTy.wrap_fits _ (by have := (widths _ _ _ _ hti (by rfl)).1; simp; omega) _)
  · obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hrest₂
    cases hv
    exact hasType_ptr _ _ _ _ hti _ _ (by rfl) _ (hasType_ptr_lt hat)

/-- Every value the frame defines is of its type at typing fuel `f`. -/
def EnvTypedAt (prog : Program) (ctys : Array TypeId) (f : Nat) (fr : Frame) : Prop :=
  ∀ (i : Nat) x (info : ValueInfo), fr.env[i]? = some (some x) → fr.body.values[i]? = some info →
    hasType prog ctys f info.ty x = true

/-- `ArrayRepeat` gives an array of its length, each element the operand, of the element type:
    typed one fuel level above the frame's values.  (At the invariant's fixed fuel `typeFuel` this
    does not follow: an aggregate needs one level more than its parts; see `docs/design.md`.) -/
theorem evalExpr_arrayRepeat (prog : Program) (host : Host ρ σ) (fr : Frame) (aty : TypeId)
    (src : Operand) (name : String) (func : Func) (result : ValueId) (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.arrayRepeat aty src) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (f : Nat) (henv : EnvTypedAt prog st.tys f fr)
    (hrun : runI (evalExpr prog host fr (.arrayRepeat aty src)) st r s =
      some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys (f + 1) info.ty v = true := by
  cases hsrc : fr.body.values[src.value]? with
  | none =>
    simp only [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, pure_bind] at hty
    obtain ⟨k, -, hrest⟩ := except_bind_ok hty
    cases k <;> simp [checkThat, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest
  | some srcInfo =>
  simp only [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, pure_bind] at hty
  obtain ⟨k, hk, hrest⟩ := except_bind_ok hty
  obtain ⟨ai, hai, rfl⟩ : ∃ ai, prog.types[aty]? = some ai ∧ ai.kind = k := by
    unfold kindOf at hk
    split at hk
    · rename_i i heq; cases hk; exact ⟨i, heq, rfl⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at hk
  obtain ⟨aname, akind, _⟩ := ai
  cases akind <;> simp only [checkThat, Bool.false_eq_true, ↓reduceIte] at hrest
  all_goals first
    | (simp [throw, throwThe, MonadExceptOf.throw] at hrest; done)
    | skip
  rename_i elem len
  split at hrest
  case isFalse => simp [throw, throwThe, MonadExceptOf.throw] at hrest
  rename_i hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨rfl, rfl⟩ := hok
  simp only [evalExpr] at hrun
  obtain ⟨ti, st₁, s₁, hrunTi, hrest₁⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hti, rfl, rfl⟩ := typeInfo_run hrunTi
  rw [hai] at hti
  cases hti
  simp only at hrest₁
  obtain ⟨a, st₂, s₂, ha, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hrest₁
  obtain ⟨he, rfl, rfl⟩ := value_run _ _ _ _ _ _ _ _ ha
  have hat := henv _ _ _ he hsrc
  obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp
  cases hv
  simp only [hasType, hai]
  rw [Bool.and_eq_true]
  refine ⟨by simp, ?_⟩
  rw [Array.all_eq_true_iff_forall_mem]
  intro x hx
  rw [(Array.mem_replicate.mp hx).2]
  exact hat

/-- The fields of an `AggregateMake`, read from the frame: each typed at fuel `f`, of the type
    the typing rule gives it. -/
theorem aggregate_fields (prog : Program) (fr : Frame) (name : String) (func : Func) (f : Nat)
    (fields : Array Operand) (tys : Array TypeId)
    (htys : fields.mapM (BodyCtx.mk prog name func fr.body).operandTy = .ok tys)
    (ctys : Array TypeId) (henv : EnvTypedAt prog ctys f fr)
    (st st' : InterpState) (r : ρ) (s s' : σ) (xs : Array Value)
    (hrun : runI (fields.mapM (fun o => fr.value o.value)) st r s = some (.ok (.ok (xs, st'), s'))) :
    st' = st ∧ s' = s ∧ tys.size = fields.size ∧ xs.size = fields.size ∧
      ∀ i (h₁ : i < tys.size) (h₂ : i < xs.size), hasType prog ctys f tys[i] xs[i] = true := by
  rw [Array.mapM_eq_mapM_toList, map_eq_pure_bind] at htys hrun
  obtain ⟨tysL, htysL, hp⟩ := except_bind_ok htys
  simp only [pure, Except.pure, Except.ok.injEq] at hp
  subst hp
  obtain ⟨xsL, st₁, s₁, hxs, hp'⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp'
  obtain ⟨rfl, rfl, hlen, hvals⟩ := runI_values fr r _ _ _ _ _ _ hxs
  obtain ⟨hlen', htyl⟩ := operandTys_ok _ _ _ htysL
  simp only [List.size_toArray, Array.length_toList] at hlen hlen' ⊢
  refine ⟨trivial, trivial, hlen', hlen, fun i h₁ h₂ => ?_⟩
  try simp only [List.size_toArray] at h₁ h₂
  obtain ⟨vi, hvi, hvt⟩ := htyl i (by simp; omega) h₁
  have he := hvals i (by simp; omega) h₂
  simp only [List.getElem_toArray]
  rw [← hvt]
  exact henv _ _ _ he hvi

/-- `AggregateMake` gives an aggregate of its type: an array of its length, or a product of its
    fields' types, typed one fuel level above the frame's values. -/
theorem evalExpr_aggregateMake (prog : Program) (host : Host ρ σ) (fr : Frame) (aty : TypeId)
    (fields : Array Operand) (name : String) (func : Func) (result : ValueId) (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.aggregateMake aty fields) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (f : Nat) (henv : EnvTypedAt prog st.tys f fr)
    (hrun : runI (evalExpr prog host fr (.aggregateMake aty fields)) st r s =
      some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys (f + 1) info.ty v = true := by
  simp only [BodyCtx.expr, BodyCtx.valueTy, hinfo, pure_bind] at hty
  obtain ⟨tys, htys, hok⟩ := except_bind_ok hty
  have hok := checkThat_ok hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨rfl, hshape⟩ := hok
  simp only [evalExpr] at hrun
  obtain ⟨xs, st₁, s₁, hxs, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp
  cases hv
  obtain ⟨rfl, rfl, htsz, hxsz, htyped⟩ :=
    aggregate_fields prog fr name func f fields tys htys st.tys henv _ _ _ _ _ xs hxs
  cases hk : kind? prog info.ty with
  | none =>
    simp [hk, productFields] at hshape
  | some k =>
  obtain ⟨ai, hai, hak⟩ := kind?_some hk
  obtain ⟨aname, akind, _⟩ := ai
  simp only at hak
  subst hak
  cases akind <;> simp only [hk, productFields, Option.some.injEq, Bool.and_eq_true, beq_iff_eq,
    Array.all_eq_true, reduceCtorEq, Bool.false_eq_true] at hshape
  case array elem len =>
    obtain ⟨hlen, helem⟩ := hshape
    simp only [hasType, hai, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true]
    refine ⟨by omega, fun i hi => ?_⟩
    have := htyped i (by omega) hi
    rw [show tys[i] = elem by simpa using helem i (by omega)] at this
    exact this
  case tuple fs | closure fs =>
    subst hshape
    simp only [hasType, hai, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true]
    refine ⟨by omega, fun i hi => ?_⟩
    simp only [Array.getElem_zip]
    simp only [Array.size_zip] at hi
    exact htyped i (by omega) (by omega)
  case struct fs =>
    subst hshape
    simp only [Array.size_map] at htsz
    simp only [hasType, hai, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true]
    refine ⟨by omega, fun i hi => ?_⟩
    simp only [Array.getElem_zip]
    simp only [Array.size_zip] at hi
    have := htyped i (by simp; omega) (by omega)
    simpa using this

/-- `EnumMake` gives a variant of its enum with its fields' types, typed one fuel level above the
    frame's values. -/
theorem evalExpr_enumMake (prog : Program) (host : Host ρ σ) (fr : Frame) (ety : TypeId)
    (variant : Nat) (fields : Array Operand) (name : String) (func : Func) (result : ValueId)
    (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.enumMake ety variant fields) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (f : Nat) (henv : EnvTypedAt prog st.tys f fr)
    (hrun : runI (evalExpr prog host fr (.enumMake ety variant fields)) st r s =
      some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys (f + 1) info.ty v = true := by
  simp only [BodyCtx.expr, BodyCtx.valueTy, hinfo, pure_bind] at hty
  obtain ⟨k, hk, hrest⟩ := except_bind_ok hty
  obtain ⟨ei, hei, rfl⟩ : ∃ ei, prog.types[ety]? = some ei ∧ ei.kind = k := by
    unfold kindOf at hk
    split at hk
    · rename_i i heq; cases hk; exact ⟨i, heq, rfl⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at hk
  obtain ⟨ename, ekind, _⟩ := ei
  cases ekind <;> simp only [checkThat, Bool.false_eq_true, ↓reduceIte] at hrest
  all_goals first
    | (simp [throw, throwThe, MonadExceptOf.throw] at hrest; done)
    | skip
  rename_i variants
  cases hv : variants[variant]? with
  | none => simp [hv, throw, throwThe, MonadExceptOf.throw] at hrest
  | some vinfo =>
  simp only [hv] at hrest
  obtain ⟨tys, htys, hok⟩ := except_bind_ok hrest
  split at hok
  case isFalse => simp [throw, throwThe, MonadExceptOf.throw] at hok
  rename_i hok'
  simp only [Bool.and_eq_true, beq_iff_eq] at hok'
  obtain ⟨rfl, hfields⟩ := hok'
  simp only [evalExpr] at hrun
  obtain ⟨xs, st₁, s₁, hxs, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hv', rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp
  cases hv'
  obtain ⟨rfl, rfl, htsz, hxsz, htyped⟩ :=
    aggregate_fields prog fr name func f fields tys htys st.tys henv _ _ _ _ _ xs hxs
  subst hfields
  simp only [hasType, hei, hv, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true]
  refine ⟨by omega, fun i hi => ?_⟩
  simp only [Array.getElem_zip]
  simp only [Array.size_zip] at hi
  exact htyped i (by omega) (by omega)

/-- A panic is no success. -/
theorem runI_panic_ne {α : Type} (c : Nat) (st st' : InterpState) (r : ρ) (s s' : σ) (a : α) :
    runI (liftHost (Fe.M.panic c) : InterpM ρ σ α) st r s ≠ some (.ok (.ok (a, st'), s')) := by
  simp [runI_liftHost, runM, Fe.M.panic, Fe.M.fail, throw, throwThe, MonadExceptOf.throw,
    ReaderT.run, StateT.run, ExceptT.run, ReaderT.bind, StateT.bind, ExceptT.bind, ExceptT.mk,
    ExceptT.bindCont, StateT.lift, ExceptT.lift, bind, Option.bind, pure, ReaderT.pure,
    StateT.pure, ExceptT.pure, monadLift, MonadLift.monadLift, liftM]

/-- The tag of a value of an enum type is one of its variants. -/
theorem tag_lt {prog : Program} {ctys : Array TypeId} {fuel : Nat} {ty : TypeId}
    {info : TypeInfo} {variants : Array VariantInfo} (hty : prog.types[ty]? = some info)
    (hk : info.kind = .enum variants) {v : Value} (h : hasType prog ctys fuel ty v = true)
    {st st' : InterpState} {r : ρ} {s s' : σ} {tag : Nat}
    (hrun : runI (v.tag : InterpM ρ σ Nat) st r s = some (.ok (.ok (tag, st'), s'))) :
    tag < variants.size := by
  cases fuel with
  | zero => simp [hasType] at h
  | succ fuel =>
    obtain ⟨_, kind, _⟩ := info
    simp only at hk
    subst hk
    cases v <;> simp only [hasType, hty, Bool.false_eq_true] at h
    simp only [Value.tag] at hrun
    obtain ⟨hti, -, -⟩ := runI_pure _ _ _ _ _ _ _ hrun
    subst hti
    revert h; split
    · rename_i heq; intro _; exact (Array.getElem?_eq_some_iff.mp heq).1
    · simp

theorem zip_all_get {α β : Type} {as : Array α} {bs : Array β} {q : α × β → Bool} {i : Nat}
    {a : α} {b : β} (h : (as.zip bs).all q = true) (ha : as[i]? = some a) (hb : bs[i]? = some b) :
    q (a, b) = true := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  rw [Array.all_eq_true] at h
  have := h i (by simp only [Array.size_zip]; omega)
  simpa [Array.getElem_zip] using this

/-- Every cell holding a value holds one of its type (at some fuel): `cellViolation`'s check. -/
def CellsTyped (prog : Program) (st : InterpState) : Prop :=
  ∀ (id : Nat) w ty, st.cells[id]? = some (some w) → st.tys[id]? = some ty →
    ∃ f, hasType prog st.tys f ty w = true

/-- A part a path reaches of a value of a type is of the type the path reaches. -/
theorem get_typed (prog : Program) (ctys : Array TypeId) :
    ∀ (path : List CellStep) (ty t : TypeId) (w x : Value) (f : Nat),
      hasType prog ctys f ty w = true → w.get path = .ok x → cellPathTy prog ty path = some t →
      ∃ f', hasType prog ctys f' t x = true
  | [], ty, t, w, x, f, hw, hg, hp => by
    simp only [Value.get, pure, Except.pure, Except.ok.injEq] at hg
    simp only [cellPathTy, Option.some.injEq] at hp
    subst hg; subst hp; exact ⟨f, hw⟩
  | step :: rest, ty, t, w, x, f, hw, hg, hp => by
    cases f with
    | zero => simp [hasType] at hw
    | succ f =>
    cases hty : prog.types[ty]? with
    | none => simp [hasType, hty] at hw
    | some info =>
    obtain ⟨iname, kind, _⟩ := info
    simp only [cellPathTy, hty, bind, Option.bind] at hp
    cases kind <;> cases step <;> cases w <;>
      simp only [hasType, hty, Bool.false_eq_true, Value.get, throw, throwThe, MonadExceptOf.throw,
        reduceCtorEq] at hw hg hp
    all_goals first
      | (simp at hg; done)
      | (simp at hp; done)
      | skip
    case array.index.agg elem len i xs =>
      revert hg; split
      · rename_i p hpart; intro hg
        simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at hw
        split at hp
        · exact get_typed prog ctys rest elem t p x f (hw.2 p (Array.mem_of_getElem? hpart)) hg hp
        · simp at hp
      · simp
    case tuple.field.agg fs i xs | closure.field.agg fs i xs =>
      revert hg; split
      · rename_i p hpart; intro hg
        cases hfs : fs[i]? with
        | none => simp [hfs] at hp
        | some nt =>
          simp only [hfs] at hp
          simp only [Bool.and_eq_true, beq_iff_eq] at hw
          exact get_typed prog ctys rest nt t p x f (zip_all_get hw.2 hfs hpart) hg hp
      · simp
    case struct.field.agg fs i xs =>
      revert hg; split
      · rename_i p hpart; intro hg
        cases hfs : fs[i]? with
        | none => simp [hfs] at hp
        | some fi =>
          simp only [hfs, Functor.map, Option.map] at hp
          simp only [Bool.and_eq_true, beq_iff_eq] at hw
          exact get_typed prog ctys rest fi.ty t p x f (zip_all_get hw.2 hfs hpart) hg hp
      · simp
    case enum.variant.variant variants vr fi idx xs =>
      revert hg; split
      · rename_i hidx
        simp only [beq_iff_eq] at hidx
        subst hidx
        split
        · rename_i p hpart; intro hg
          cases hv : variants[idx]? with
          | none => simp [hv] at hp
          | some variant =>
            cases hfi : variant.fields[fi]? with
            | none => simp [hv, hfi] at hp
            | some nt =>
              simp only [hv, hfi] at hp
              simp only [hv, Bool.and_eq_true, beq_iff_eq] at hw
              exact get_typed prog ctys rest nt t p x f (zip_all_get hw.2 hfi hpart) hg hp
        · simp
      · simp

/-- A successful `readCell` reads a part of a cell that holds a value. -/
theorem readCell_inv (id : Nat) (path : List CellStep) (st st' : InterpState) (r : ρ) (s s' : σ)
    (x : Value) (h : runI (readCell id path : InterpM ρ σ Value) st r s = some (.ok (.ok (x, st'), s'))) :
    ∃ w, st.cells[id]? = some (some w) ∧ w.get path = .ok x := by
  unfold readCell at h
  rw [runI_bind_ok _ _ _ _ _ _ _ _ (runI_get st r s)] at h
  split at h
  · rename_i w hw
    split at h
    · rename_i y' hg
      obtain ⟨rfl, -, -⟩ := runI_pure _ _ _ _ _ _ _ h
      exact ⟨w, hw, hg⟩
    · split at h <;> exact absurd h (runI_throw_ne _ _ _ _ _ _ _)
  · exact absurd h (runI_throw_ne _ _ _ _ _ _ _)
  · exact absurd h (runI_throw_ne _ _ _ _ _ _ _)

/-- What `loadEnumTag` reads of a host location or a packed element passed the range check; of
    a cell, it is the tag of the value there. -/
theorem loadEnumTag_lt (prog : Program) (host : Host ρ σ) (r : Ref) (target : TypeId)
    (ti : TypeInfo) (variants : Array VariantInfo) (hti : prog.types[target]? = some ti)
    (htk : ti.kind = .enum variants)
    (st st' : InterpState) (rr : ρ) (s s' : σ) (hr : refHasType prog st.tys target r = true)
    (hcells : CellsTyped prog st) (tag : Nat)
    (h : runI (loadEnumTag prog host r target) st rr s = some (.ok (.ok (tag, st'), s'))) :
    tag < variants.size := by
  unfold loadEnumTag at h
  simp only [typeInfo, expectSome, hti, pure_bind, htk] at h
  cases r with
  | cell id path =>
    simp only at h
    -- `return` leaves the block with the cell value's tag.
    obtain ⟨x, st₁, s₁, hx, hrest⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨w, hw, hg⟩ := readCell_inv _ _ _ _ _ _ _ _ hx
    simp only [refHasType] at hr
    revert hr; split
    · rename_i cty hcty
      intro hr
      simp only [beq_iff_eq] at hr
      obtain ⟨f, hwt⟩ := hcells _ _ _ hw hcty
      obtain ⟨f', hxt⟩ := get_typed prog _ path cty target w x f hwt hg hr
      exact tag_lt hti htk hxt hrest
    · simp
  | host space addr lane =>
    have checked : ∀ {α : Type} (x : InterpM ρ σ α) (g : α → Nat) (st₀ : InterpState) (s₀ : σ),
        runI (do let a ← x; if g a < variants.size then pure (g a) else liftHost (Fe.M.panic 0x21))
          st₀ rr s₀ = some (.ok (.ok (tag, st'), s')) → tag < variants.size := by
      intro α x g st₀ s₀ hx
      obtain ⟨a, st₁, s₁, -, hrest⟩ := runI_bind _ _ _ _ _ _ _ _ hx
      split at hrest
      · obtain ⟨rfl, -, -⟩ := runI_pure _ _ _ _ _ _ _ hrest; assumption
      · exact absurd hrest (runI_panic_ne _ _ _ _ _ _ _)
    cases space <;> simp only at h
    case storage | transient => exact checked _ _ _ _ h
    all_goals
      obtain ⟨layout, st₁, s₁, -, hrest⟩ := runI_bind _ _ _ _ _ _ _ _ h
      split at hrest
      · exact checked _ _ _ _ hrest
      · simp only [unsupported] at hrest; exact absurd hrest (runI_throw_bind_ne _ _ _ _ _ _ _ _)
  | entryLane =>
    simp only [unsupported] at h
    exact absurd h (runI_throw_bind_ne _ _ _ _ _ _ _ _)

/-- Every enum of the table has at most `2 ^ 64` variants (`enum_tag_bits` gives at most 64). -/
def EnumCounts (prog : Program) : Prop :=
  ∀ (ty : TypeId) info variants, prog.types[ty]? = some info → info.kind = .enum variants →
    variants.size ≤ 2 ^ 64

theorem tagBits_bound (n : Nat) (h : n ≤ 2 ^ 64) : n ≤ 2 ^ BodyCtx.tagBits n := by
  simp only [BodyCtx.tagBits]
  by_cases h1 : n - 1 < 2 ^ 8
  · simp only [h1, ↓reduceIte]; omega
  · by_cases h2 : n - 1 < 2 ^ 16
    · simp only [h1, h2, ↓reduceIte]; omega
    · by_cases h3 : n - 1 < 2 ^ 32
      · simp only [h1, h2, h3, ↓reduceIte]; omega
      · simp only [h1, h2, h3, ↓reduceIte]; omega

theorem fits_unsigned (bits : Nat) (n : Nat) (h : n < 2 ^ bits) :
    (⟨bits, false⟩ : IntTy).fits (n : Int) = true := by
  rw [IntTy.fits_iff]
  simp only [IntTy.min, IntTy.max, Bool.false_eq_true, ↓reduceIte]
  have : (n : Int) < 2 ^ bits := by exact_mod_cast h
  omega

/-- `GetEnumTag` gives the variant of its operand as an integer of `enum_tag_ty`: of a value, its
    tag; through an access, the tag read (in range, as `loadEnumTag` checks). -/
theorem evalExpr_getEnumTag (prog : Program) (host : Host ρ σ) (counts : EnumCounts prog)
    (fr : Frame) (src : Operand) (name : String) (func : Func) (result : ValueId)
    (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.getEnumTag src) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (henv : EnvTyped prog st.tys fr)
    (hcells : CellsTyped prog st)
    (hrun : runI (evalExpr prog host fr (.getEnumTag src)) st r s =
      some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys (typeFuel prog) info.ty v = true := by
  cases hsrc : fr.body.values[src.value]? with
  | none =>
    simp [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hty
  | some srcInfo =>
  simp only [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, pure_bind] at hty
  obtain ⟨k, hk, hrest⟩ := except_bind_ok hty
  obtain ⟨ei, hei, rfl⟩ : ∃ ei, prog.types[capTarget prog srcInfo.ty]? = some ei ∧ ei.kind = k := by
    unfold kindOf at hk
    split at hk
    · rename_i i heq; cases hk; exact ⟨i, heq, rfl⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at hk
  obtain ⟨ename, ekind, _⟩ := ei
  cases ekind <;> simp only [Bool.false_eq_true] at hrest
  all_goals first
    | (simp [checkThat, throw, throwThe, MonadExceptOf.throw] at hrest; done)
    | skip
  rename_i variants
  have hres := checkThat_ok hrest
  have hres' : kind? prog info.ty = some (.int (BodyCtx.tagBits variants.size) false) := by simpa using hres
  obtain ⟨ri, hri, hrk⟩ := kind?_some hres'
  -- The tag is one of the variants.
  simp only [evalExpr] at hrun
  obtain ⟨tag, st₁, s₁, htag, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp
  cases hv
  have hlt : tag < variants.size := by
    unfold enumTag at htag
    obtain ⟨a, st₂, s₂, ha, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ htag
    obtain ⟨hat, rfl, rfl⟩ := value_typed henv ha hsrc
    rw [valueTy_eq fr hsrc, pure_bind] at h₂
    obtain ⟨ti, st₃, s₃, hti, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
    obtain ⟨hti', rfl, rfl⟩ := typeInfo_run hti
    obtain ⟨n, hn⟩ : ∃ n, typeFuel prog = n + 1 := typeFuel_succ prog
    rw [hn] at hat
    obtain ⟨tname, tkind, _⟩ := ti
    cases tkind
    case capability kind target =>
      have hcap : capTarget prog srcInfo.ty = target := by simp [capTarget, hti']
      rw [hcap] at hei
      cases a with
      | ref rf =>
        simp only [hasType, hti'] at hat
        exact loadEnumTag_lt prog host rf target _ variants hei rfl _ _ _ _ _ hat hcells _ h₃
      | _ => simp [hasType, hti'] at hat
    all_goals
      have hcap : capTarget prog srcInfo.ty = srcInfo.ty := by simp [capTarget, hti']
      rw [hcap] at hei
      exact tag_lt hei rfl (by rw [← hn] at hat; exact hat) h₃
  exact hasType_int_fuel _ _ _ ri _ _ hri hrk _
    (fits_unsigned _ _ (Nat.lt_of_lt_of_le hlt (tagBits_bound _ (counts _ _ _ hei rfl))))

theorem zip_all_transfer {α β γ : Type} (xs : Array α) (ys : Array β) (zs : Array γ)
    (p : α × γ → Bool) (q : β × γ → Bool) (hsize : xs.size = ys.size)
    (hpq : ∀ i (hx : i < xs.size) (hy : i < ys.size) (hz : i < zs.size),
      p (xs[i], zs[i]) = true → q (ys[i], zs[i]) = true)
    (h : (xs.zip zs).all p = true) : (ys.zip zs).all q = true := by
  rw [Array.all_eq_true] at h ⊢
  intro i hi
  simp only [Array.size_zip] at hi
  have := h i (by simp only [Array.size_zip]; omega)
  simp only [Array.getElem_zip] at this ⊢
  exact hpq i (by omega) (by omega) (by omega) this

/-- A value of a type is a value of every type of its shape (`sameShape`), at the same fuel. -/
theorem hasType_sameShape (prog : Program) (ctys : Array TypeId) (c : BodyCtx)
    (hc : c.prog = prog) :
    ∀ g f a b v, c.sameShape g a b = true → hasType prog ctys f a v = true →
      hasType prog ctys f b v = true
  | 0, _, _, _, _, h, _ => by simp [BodyCtx.sameShape] at h
  | g + 1, f, a, b, v, h, hv => by
    unfold BodyCtx.sameShape at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact hv
    cases f with
    | zero => simp [hasType] at hv
    | succ f =>
    subst hc
    cases ha : c.prog.types[a]? with
    | none => simp [hasType, ha] at hv
    | some ia =>
    cases hb : c.prog.types[b]? with
    | none => simp [kind?, hb] at h
    | some ib =>
    obtain ⟨_, ka, _⟩ := ia
    obtain ⟨_, kb, _⟩ := ib
    simp only [kind?, ha, hb, Option.map_some] at h
    cases ka <;> cases kb <;> simp only [Bool.and_eq_true, beq_iff_eq, reduceCtorEq,
      Bool.false_eq_true] at h
    case bool.bool | item.item => cases v <;> simp_all [hasType]
    case string.string | ptr.ptr => subst h; cases v <;> simp_all [hasType]
    case int.int => obtain ⟨rfl, rfl⟩ := h; cases v <;> simp_all [hasType]
    case capability.capability k x l y =>
      obtain ⟨rfl, rfl⟩ := h
      cases v <;> simp only [hasType, ha, hb, Bool.false_eq_true] at hv ⊢
      exact hv
    case array.array e n f' m =>
      obtain ⟨rfl, hs⟩ := h
      cases v <;> simp only [hasType, ha, hb, Bool.false_eq_true] at hv ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at hv ⊢
      exact ⟨hv.1, fun x hx => hasType_sameShape c.prog ctys c rfl g f e f' x hs (hv.2 x hx)⟩
    case tuple.tuple xs ys | closure.closure xs ys =>
      obtain ⟨hsz, hall⟩ := h
      cases v <;> simp only [hasType, ha, hb, Bool.false_eq_true] at hv ⊢
      simp only [Bool.and_eq_true, beq_iff_eq] at hv ⊢
      refine ⟨by omega, zip_all_transfer _ _ _ _ _ hsz (fun i hx hy hz hp => ?_) hv.2⟩
      rw [Array.all_eq_true] at hall
      have := hall i (by simp only [Array.size_zip]; omega)
      simp only [Array.getElem_zip] at this
      exact hasType_sameShape c.prog ctys c rfl g f _ _ _ this hp
    case struct.struct xs ys =>
      obtain ⟨hsz, hall⟩ := h
      simp only [Array.size_map] at hsz
      cases v <;> simp only [hasType, ha, hb, Bool.false_eq_true] at hv ⊢
      simp only [Bool.and_eq_true, beq_iff_eq] at hv ⊢
      refine ⟨by omega, zip_all_transfer _ _ _ _ _ hsz (fun i hx hy hz hp => ?_) hv.2⟩
      rw [Array.all_eq_true] at hall
      have := hall i (by simp only [Array.size_zip, Array.size_map]; omega)
      simp only [Array.getElem_zip, Array.getElem_map] at this
      exact hasType_sameShape c.prog ctys c rfl g f _ _ _ this hp
    case enum.enum xs ys =>
      obtain ⟨hsz, hall⟩ := h
      cases v <;> simp only [hasType, ha, hb, Bool.false_eq_true] at hv ⊢
      rename_i i vals
      rw [Array.all_eq_true] at hall
      revert hv
      cases hx : xs[i]? with
      | none => simp
      | some xv =>
        obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
        have hy : ys[i]? = some ys[i] := Array.getElem?_eq_getElem (by omega)
        simp only [hy, Bool.and_eq_true, beq_iff_eq]
        intro ⟨hvs, hvall⟩
        have := hall i (by simp only [Array.size_zip]; omega)
        simp only [Array.getElem_zip, Bool.and_eq_true, beq_iff_eq] at this
        obtain ⟨hfs, hfall⟩ := this
        refine ⟨by omega, zip_all_transfer _ _ _ _ _ hfs (fun j hx' hy' hz hp => ?_) hvall⟩
        rw [Array.all_eq_true] at hfall
        have := hfall j (by simp only [Array.size_zip]; omega)
        simp only [Array.getElem_zip] at this
        exact hasType_sameShape c.prog ctys c rfl g f _ _ _ this hp

/-- `StructuralRepack` forwards its source, which is of the result's type: the typing rule makes
    the two types of one shape. -/
theorem evalExpr_structuralRepack (prog : Program) (host : Host ρ σ) (fr : Frame) (src : Operand)
    (mapping : Array RepackField) (name : String) (func : Func) (result : ValueId) (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.structuralRepack src mapping) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (henv : EnvTyped prog st.tys fr)
    (hrun : runI (evalExpr prog host fr (.structuralRepack src mapping)) st r s =
      some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys (typeFuel prog) info.ty v = true := by
  cases hsrc : fr.body.values[src.value]? with
  | none =>
    simp [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hty
  | some srcInfo =>
  simp only [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, pure_bind] at hty
  have hshape := checkThat_ok hty
  simp only [evalExpr] at hrun
  obtain ⟨a, st₁, s₁, ha, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hat, rfl, rfl⟩ := value_typed henv ha hsrc
  obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp
  cases hv
  exact hasType_sameShape prog _ _ rfl _ _ _ _ _ hshape hat

/-- One step of a projection: the part a step reaches of a value typed at `f + 1` is typed at
    `f`, at the type `stepTy` gives the step. -/
theorem projectValue_step (prog : Program) (fr : Frame) (name : String) (func : Func)
    (ctys : Array TypeId) (f : Nat) (ty ty' : TypeId) (step : Step) (v x : Value)
    (hstep : (BodyCtx.mk prog name func fr.body).stepTy ty step = .ok ty')
    (hv : hasType prog ctys (f + 1) ty v = true)
    (st st' : InterpState) (r : ρ) (s s' : σ)
    (h : runI (projectValue fr v step : InterpM ρ σ Value) st r s = some (.ok (.ok (x, st'), s'))) :
    hasType prog ctys f ty' x = true ∧ st' = st ∧ s' = s := by
  cases hty : prog.types[ty]? with
  | none => simp [hasType, hty] at hv
  | some info =>
  obtain ⟨iname, kind, _⟩ := info
  have expectSome_run : ∀ {α : Type} (w : String) (o : Option α) (a : α) (st₀ st₁ : InterpState)
      (s₀ s₁ : σ), runI (expectSome w o : InterpM ρ σ α) st₀ r s₀ = some (.ok (.ok (a, st₁), s₁)) →
      o = some a ∧ st₁ = st₀ ∧ s₁ = s₀ := by
    intro α w o a st₀ st₁ s₀ s₁ hr
    cases o with
    | none => exact absurd hr (runI_throw_ne _ _ _ _ _ _ _)
    | some b =>
      obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hr
      exact ⟨rfl, rfl, rfl⟩
  cases step with
  | field i =>
    simp only [BodyCtx.stepTy, productFields, kind?, hty, Option.map_some] at hstep
    cases kind <;> simp only [throw, throwThe, MonadExceptOf.throw, BodyCtx.fail, reduceCtorEq] at hstep
    all_goals first
      | (simp at hstep; done)
      | skip
    all_goals
      revert hstep; split
      · rename_i t ht
        intro hstep
        simp only [pure, Except.pure, Except.ok.injEq] at hstep
        subst hstep
        cases v <;> simp only [hasType, hty, Bool.false_eq_true] at hv
        all_goals first
          | (simp only [projectValue, malformed] at h; exact absurd h (runI_throw_ne _ _ _ _ _ _ _))
          | skip
        rename_i xs
        simp only [projectValue] at h
        obtain ⟨hx, rfl, rfl⟩ := expectSome_run _ _ _ _ _ _ _ h
        simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at hv
        obtain ⟨hsz, hall⟩ := hv
        obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
        refine ⟨?_, rfl, rfl⟩
        try simp only [Array.getElem?_map, Option.map_eq_some_iff] at ht
        first
          | (obtain ⟨hfi, rfl⟩ := Array.getElem?_eq_some_iff.mp ht
             have := hall i (by simp only [Array.size_zip]; omega)
             simpa [Array.getElem_zip] using this)
          | (obtain ⟨fi, hfi, rfl⟩ := ht
             obtain ⟨hfi', rfl⟩ := Array.getElem?_eq_some_iff.mp hfi
             have := hall i (by simp only [Array.size_zip]; omega)
             simpa [Array.getElem_zip] using this)
      · simp
  | variantField vr i =>
    simp only [BodyCtx.stepTy, kindOf, hty, pure_bind] at hstep
    cases kind <;> simp only [BodyCtx.fail, throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at hstep
    all_goals first
      | (simp at hstep; done)
      | skip
    rename_i variants
    revert hstep; split
    · rename_i t ht
      intro hstep
      simp only [pure, Except.pure, Except.ok.injEq] at hstep
      subst hstep
      cases v <;> simp only [hasType, hty, Bool.false_eq_true] at hv
      all_goals first
        | (simp only [projectValue, malformed] at h; exact absurd h (runI_throw_ne _ _ _ _ _ _ _))
        | skip
      rename_i idx xs
      simp only [projectValue] at h
      split at h
      · rename_i hidx
        simp only [beq_iff_eq] at hidx
        subst hidx
        obtain ⟨hx, rfl, rfl⟩ := expectSome_run _ _ _ _ _ _ _ h
        refine ⟨?_, rfl, rfl⟩
        cases hvar : variants[idx]? with
        | none => simp [hvar, bind] at ht
        | some variant =>
        have hfi : variant.fields[i]? = some t := by simpa [hvar, bind] using ht
        simp only [hvar, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at hv
        obtain ⟨hsz, hall⟩ := hv
        obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
        obtain ⟨hfi', rfl⟩ := Array.getElem?_eq_some_iff.mp hfi
        have := hall i (by simp only [Array.size_zip]; omega)
        simpa [Array.getElem_zip] using this
      · simp only [obligation] at h; exact absurd h (runI_throw_ne _ _ _ _ _ _ _)
    · simp
  | index index =>
    simp only [BodyCtx.stepTy, kindOf, hty, pure_bind] at hstep
    cases kind <;> simp only [BodyCtx.fail, throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at hstep
    all_goals first
      | (simp at hstep; done)
      | skip
    rename_i elem len
    have hte : ty' = elem := by
      cases index with
      | const k =>
        obtain ⟨u, -, h2⟩ := except_bind_ok hstep
        simpa [pure, Except.pure] using h2.symm
      | value w =>
        obtain ⟨ity, -, h2⟩ := except_bind_ok hstep
        obtain ⟨u, -, h3⟩ := except_bind_ok h2
        simpa [pure, Except.pure] using h3.symm
    subst hte
    cases v <;> simp only [hasType, hty, Bool.false_eq_true] at hv
    all_goals first
      | (simp only [projectValue, malformed] at h; exact absurd h (runI_throw_ne _ _ _ _ _ _ _))
      | skip
    rename_i xs
    simp only [projectValue] at h
    obtain ⟨j, st₁, s₁, hj, h'⟩ := runI_bind _ _ _ _ _ _ _ _ h
    -- The index is read from the frame and changes nothing.
    have hj' : st₁ = st ∧ s₁ = s := by
      cases index with
      | const k =>
        obtain ⟨-, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hj; exact ⟨rfl, rfl⟩
      | value w =>
        simp only [projectValue.indexValue] at hj
        obtain ⟨a, st₂, s₂, ha, hrest⟩ := runI_bind _ _ _ _ _ _ _ _ hj
        obtain ⟨-, rfl, rfl⟩ := value_run _ _ _ _ _ _ _ _ ha
        cases a <;> simp only [malformed] at hrest
        all_goals first
          | exact absurd hrest (runI_throw_ne _ _ _ _ _ _ _)
          | skip
        split at hrest
        · obtain ⟨-, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hrest; exact ⟨rfl, rfl⟩
        · exact absurd hrest (runI_throw_ne _ _ _ _ _ _ _)
    obtain ⟨rfl, rfl⟩ := hj'
    split at h'
    · rename_i e hx
      obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h'
      refine ⟨?_, rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at hv
      exact hv.2 _ (Array.mem_of_getElem? hx)
    · simp only [obligation] at h'; exact absurd h' (runI_throw_ne _ _ _ _ _ _ _)
  | entry key =>
    simp only [projectValue] at h
    cases v <;> simp only [unsupported] at h <;> exact absurd h (runI_throw_ne _ _ _ _ _ _ _)

/-- A projection along a path: the part a path reaches of a value typed at `f + path.length` is
    typed at `f`, at the type `pathTy` gives the path. -/
theorem projectValue_path (prog : Program) (fr : Frame) (name : String) (func : Func)
    (ctys : Array TypeId) (r : ρ) :
    ∀ (l : List Step) (f : Nat) (ty ty' : TypeId) (v x : Value) (st st' : InterpState) (s s' : σ),
      l.foldlM (BodyCtx.mk prog name func fr.body).stepTy ty = .ok ty' →
      hasType prog ctys (f + l.length) ty v = true →
      runI (l.foldlM (projectValue fr) v : InterpM ρ σ Value) st r s = some (.ok (.ok (x, st'), s')) →
      hasType prog ctys f ty' x = true ∧ st' = st ∧ s' = s
  | [], f, ty, ty', v, x, st, st', s, s', hp, hv, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hp
    subst hp
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨hv, rfl, rfl⟩
  | step :: l, f, ty, ty', v, x, st, st', s, s', hp, hv, h => by
    rw [List.foldlM_cons] at hp h
    obtain ⟨ty₁, h₁, h₂⟩ := except_bind_ok hp
    obtain ⟨y, st₁, s₁, hy, hrest⟩ := runI_bind _ _ _ _ _ _ _ _ h
    rw [List.length_cons, show f + (l.length + 1) = (f + l.length) + 1 by omega] at hv
    obtain ⟨hyt, rfl, rfl⟩ := projectValue_step prog fr name func ctys _ ty ty₁ step v y h₁ hv _ _ _ _ _ hy
    exact projectValue_path prog fr name func ctys r l f ty₁ ty' y x _ _ _ _ h₂ hyt hrest

/-- `ProjectValue` gives a value of its result's type, typed `path.size` fuel levels below the
    frame's values. -/
theorem evalExpr_projectValue (prog : Program) (host : Host ρ σ) (fr : Frame) (src : Operand)
    (path : Path) (name : String) (func : Func) (result : ValueId) (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.projectValue src path) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (f : Nat) (henv : EnvTypedAt prog st.tys (f + path.size) fr)
    (hrun : runI (evalExpr prog host fr (.projectValue src path)) st r s =
      some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys f info.ty v = true := by
  cases hsrc : fr.body.values[src.value]? with
  | none =>
    simp [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hty
  | some srcInfo =>
  simp only [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, pure_bind,
    BodyCtx.pathTy] at hty
  obtain ⟨ty', hp, hok⟩ := except_bind_ok hty
  have hok := checkThat_ok hok
  simp only [beq_iff_eq] at hok
  subst hok
  simp only [evalExpr] at hrun
  obtain ⟨a, st₁, s₁, ha, h₁⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨he, rfl, rfl⟩ := value_run _ _ _ _ _ _ _ _ ha
  have hat := henv _ _ _ he hsrc
  obtain ⟨x, st₂, s₂, hx, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h₁
  obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
  cases hv
  rw [← Array.foldlM_toList] at hx
  rw [← Array.length_toList] at hat
  obtain ⟨hres, rfl, rfl⟩ := projectValue_path prog fr name func _ r path.toList f _ _ a _ _ _ _ _ hp hat hx
  exact hres

/-- A place expression or a call is no value `evalExpr` gives: the machine runs those as work
    items, and `evalExpr` of one fails. -/
theorem evalExpr_not_value (prog : Program) (host : Host ρ σ) (fr : Frame) (e : Expr)
    (he : (∃ p m, e = .load p m) ∨ (∃ p k m, e = .borrow p k m) ∨ (∃ p m, e = .makeView p m) ∨
      (∃ a b c d, e = .call a b c d))
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ) :
    runI (evalExpr prog host fr e) st r s ≠ some (.ok (.ok ((v, fr'), st'), s')) := by
  rcases he with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
    simp only [evalExpr, malformed] <;> exact runI_throw_ne _ _ _ _ _ _ _


theorem hasType_bool_at (prog : Program) (ctys : Array TypeId) (ty : TypeId) (f : Nat)
    (hf : 0 < f) (hb : isBool prog ty = true) (b : Bool) : hasType prog ctys f ty (.bool b) = true := by
  obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
  exact hasType_bool _ _ _ _ hb _

theorem hasType_int_at (prog : Program) (ctys : Array TypeId) (ty : TypeId) (f : Nat)
    (hf : 0 < f) (info : TypeInfo) (bits : Nat) (signed : Bool) (hty : prog.types[ty]? = some info)
    (hk : info.kind = .int bits signed) (n : Int) (hn : (⟨bits, signed⟩ : IntTy).fits n = true) :
    hasType prog ctys f ty (.int n) = true := by
  obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
  rw [hasType_int _ _ _ _ _ _ _ hty hk]; exact hn

theorem hasType_ptr_at (prog : Program) (ctys : Array TypeId) (ty : TypeId) (f : Nat)
    (hf : 0 < f) (info : TypeInfo) (hty : prog.types[ty]? = some info) (pointee : TypeId)
    (space : AddressSpace) (hk : info.kind = .ptr pointee space) (p : Nat) (hp : p < 2 ^ 256) :
    hasType prog ctys f ty (.ptr p) = true := by
  obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
  obtain ⟨_, kind, _⟩ := info
  simp only at hk
  subst hk
  simp [hasType, hty, hp]

theorem value_typed_at {prog : Program} {ctys : Array TypeId} {f : Nat} {fr : Frame}
    (henv : EnvTypedAt prog ctys f fr) {i : ValueId} {st st' : InterpState} {r : ρ} {s s' : σ}
    {x : Value} (h : runI (fr.value i) st r s = some (.ok (.ok (x, st'), s')))
    {info : ValueInfo} (hinfo : fr.body.values[i]? = some info) :
    hasType prog ctys f info.ty x = true ∧ st' = st ∧ s' = s := by
  obtain ⟨he, rfl, rfl⟩ := value_run _ _ _ _ _ _ _ _ h
  exact ⟨henv _ _ _ he hinfo, rfl, rfl⟩

/-! ### The same, at any fuel

Each theorem above restated for a frame whose values are typed at a fuel `f` (`EnvTypedAt`),
giving the result at `f`, so that they compose with the fuel-indexed ones below. -/

/-- `IsEnumVariant` gives a `bool`, which its result is. -/
theorem evalExpr_isEnumVariant_at (prog : Program) (host : Host ρ σ) (fr : Frame) (src : Operand)
    (variant : Nat) (name : String) (func : Func) (result : ValueId) (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.isEnumVariant src variant) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (f : Nat) (hf : 0 < f)
    (hrun : runI (evalExpr prog host fr (.isEnumVariant src variant)) st r s =
      some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys f info.ty v = true := by
  simp only [BodyCtx.expr, BodyCtx.valueTy, hinfo, bind, Except.bind, pure, Except.pure] at hty
  have hb : isBool prog info.ty = true := by
    split at hty
    · simp at hty
    split at hty
    · simp at hty
    split at hty
    · have := checkThat_ok hty; simp at this; exact this.1
    · simp [checkThat, throw, throwThe, MonadExceptOf.throw] at hty
  simp only [evalExpr] at hrun
  obtain ⟨tag, st₁, s₁, _, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp
  cases hv
  exact hasType_bool_at _ _ _ _ hf hb _

/-- `Unary` gives a value of its result's type: `not` a `bool`, `neg` and `bitNot` an integer of
    the operand's type. -/
theorem evalExpr_unary_at (prog : Program) (host : Host ρ σ) (widths : IntWidths prog) (fr : Frame)
    (src : Operand) (op : UnOp) (name : String) (func : Func) (result : ValueId) (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.unary op src) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (f : Nat) (hf : 0 < f) (henv : EnvTypedAt prog st.tys f fr)
    (hrun : runI (evalExpr prog host fr (.unary op src)) st r s =
      some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys f info.ty v = true := by
  cases hsrc : fr.body.values[src.value]? with
  | none =>
    simp [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hty
  | some srcInfo =>
  simp only [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, pure_bind] at hty
  obtain ⟨-, h1⟩ := checkThat_bind_ok hty
  obtain ⟨-, h2⟩ := checkThat_bind_ok h1
  have hok := checkThat_ok h2
  simp only [evalExpr, valueTy_eq fr hsrc, pure_bind] at hrun
  obtain ⟨a, st₁, s₁, ha, hrest⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hat, rfl, rfl⟩ := value_typed_at henv ha hsrc
  obtain ⟨w, st₂, s₂, hw, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hrest
  obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp
  cases hv
  cases op with
  | not =>
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hbs, hbr⟩ := hok
    have : kind? prog srcInfo.ty = some .bool := by simpa [isBool] using hbs
    obtain ⟨ti, hti, htk⟩ := kind?_some this
    cases a <;> simp only [unaryValue, unsupported] at hw
    all_goals first
      | (obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hw
         exact hasType_bool_at _ _ _ _ hf hbr _)
      | exact absurd hw (runI_throw_ne _ _ _ _ _ _ _)
      | skip
  | neg mode =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨heq, hint⟩ := hok
    obtain ⟨bits, hkd⟩ : ∃ bits, kind? prog srcInfo.ty = some (.int bits true) := by
      revert hint; split
      · intro _; exact ⟨_, by assumption⟩
      · simp
    obtain ⟨ti, hti, htk⟩ := kind?_some hkd
    obtain ⟨n, rfl, -⟩ := hasType_int_inv hti htk hat
    simp only [unaryValue, intTyOf_eq prog hti htk, pure_bind, map_eq_pure_bind] at hw
    obtain ⟨m, st₃, s₃, hm, hp'⟩ := runI_bind _ _ _ _ _ _ _ _ hw
    obtain ⟨hneg, rfl, rfl⟩ := runI_liftOp _ _ _ _ _ _ _ hm
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp'
    rw [← heq]
    exact hasType_int_at _ _ _ _ hf ti bits true hti htk _
      (IntTy.neg_fits _ (by have := (widths _ _ _ _ hti htk).1; simp; omega) _ _ _ hneg)
  | bitNot =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨heq, hint⟩ := hok
    obtain ⟨bits, signed, hkd⟩ : ∃ bits signed, kind? prog srcInfo.ty = some (.int bits signed) := by
      unfold isInt at hint
      revert hint; split
      · intro _; exact ⟨_, _, by assumption⟩
      · simp
    obtain ⟨ti, hti, htk⟩ := kind?_some hkd
    obtain ⟨n, rfl, -⟩ := hasType_int_inv hti htk hat
    simp only [unaryValue, intTyOf_eq prog hti htk, pure_bind] at hw
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hw
    rw [← heq]
    exact hasType_int_at _ _ _ _ hf ti bits signed hti htk _
      (IntTy.bitNot_fits _ (by have := (widths _ _ _ _ hti htk).1; simp; omega) _)
/-- `Binary` gives a value of its result's type: a comparison a `bool`; an arithmetic or bitwise
    operation on integers an integer of the operands' type (`arith_fits`), on `bool`s a `bool`. -/
theorem evalExpr_binary_at (prog : Program) (host : Host ρ σ) (widths : IntWidths prog) (fr : Frame)
    (lhs rhs : Operand) (op : BinOp) (name : String) (func : Func) (result : ValueId)
    (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.binary op lhs rhs) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (f : Nat) (hf : 0 < f) (henv : EnvTypedAt prog st.tys f fr)
    (hrun : runI (evalExpr prog host fr (.binary op lhs rhs)) st r s =
      some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys f info.ty v = true := by
  cases hl : fr.body.values[lhs.value]? with
  | none =>
    simp [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hl, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hty
  | some lInfo =>
  cases hr : fr.body.values[rhs.value]? with
  | none =>
    simp [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hl, hr, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, checkThat] at hty
    split at hty <;> simp_all
  | some rInfo =>
  simp only [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hl, hr, pure_bind] at hty
  obtain ⟨-, h1⟩ := checkThat_bind_ok hty
  obtain ⟨-, h2⟩ := checkThat_bind_ok h1
  obtain ⟨-, h3⟩ := checkThat_bind_ok h2
  have hok := checkThat_ok h3
  simp only [evalExpr, valueTy_eq fr hl, pure_bind] at hrun
  obtain ⟨a, st₁, s₁, ha, hrest⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hat, rfl, rfl⟩ := value_typed_at henv ha hl
  obtain ⟨b, st₂, s₂, hb, hrest₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrest
  obtain ⟨hbt, rfl, rfl⟩ := value_typed_at henv hb hr
  obtain ⟨w, st₃, s₃, hw, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hrest₂
  obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp
  cases hv
  cases op with
  | comp c =>
    simp only [Bool.and_eq_true] at hok
    obtain ⟨x, rfl⟩ := binaryValue_comp prog _ c a b _ _ _ _ _ _ hw
    exact hasType_bool_at _ _ _ _ hf hok.1.2 _
  | _ =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hok
    obtain ⟨⟨heq, heq'⟩, hkind⟩ := hok
    rcases hkind with hint | ⟨hbool, hop⟩
    · obtain ⟨ti, bits, signed, hti, htk⟩ := isInt_some hint
      obtain ⟨x, rfl, hx⟩ := hasType_int_inv hti htk hat
      rw [← heq] at hbt
      obtain ⟨y, rfl, -⟩ := hasType_int_inv hti htk hbt
      simp only [binaryValue, intTyOf_eq prog hti htk, pure_bind, map_eq_pure_bind] at hw
      obtain ⟨m, st₄, s₄, hm, hp'⟩ := runI_bind _ _ _ _ _ _ _ _ hw
      obtain ⟨harith, rfl, rfl⟩ := runI_liftOp _ _ _ _ _ _ _ hm
      obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp'
      rw [← heq']
      exact hasType_int_at _ _ _ _ hf ti bits signed hti htk _
        (IntTy.arith_fits _ (widths _ _ _ _ hti htk).1 _ _ _ _ hx harith)
    · obtain ⟨x, rfl⟩ := hasType_bool_inv hbool hat
      rw [← heq] at hbt
      obtain ⟨y, rfl⟩ := hasType_bool_inv hbool hbt
      simp only [binaryValue] at hw hop
      first
        | (obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hw
           rw [← heq']; exact hasType_bool_at _ _ _ _ hf hbool _)
        | simp at hop

/-- `CodeRegionOffset` and `CodeRegionLen` give a `u256`: the host's offset or length modulo
    `2 ^ 256`. -/
theorem evalExpr_codeRegion_at (prog : Program) (host : Host ρ σ) (fr : Frame) (e : Expr)
    (target : CodeRegionTarget) (he : e = .codeRegionOffset target ∨ e = .codeRegionLen target)
    (name : String) (func : Func) (result : ValueId) (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result e = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (f : Nat) (hf : 0 < f)
    (hrun : runI (evalExpr prog host fr e) st r s = some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys f info.ty v = true := by
  have hk : kind? prog info.ty = some (.int 256 false) := by
    rcases he with rfl | rfl <;>
    · simp only [BodyCtx.expr, BodyCtx.valueTy, hinfo, pure_bind] at hty
      simpa using checkThat_ok hty
  obtain ⟨ti, hti, htk⟩ := kind?_some hk
  obtain ⟨n, rfl⟩ : ∃ n, v = .int (n % wordMod) := by
    obtain ⟨region⟩ := target
    obtain ⟨name?⟩ := region
    rcases he with rfl | rfl <;> simp only [evalExpr] at hrun <;> cases name? <;>
      simp only [malformed, unsupported] at hrun
    all_goals first
      | exact absurd hrun (runI_throw_ne _ _ _ _ _ _ _)
      | (obtain ⟨o, st₁, s₁, -, hrest⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
         split at hrest
         · obtain ⟨p, st₂, s₂, -, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hrest
           obtain ⟨hv, -, -⟩ := runI_pure _ _ _ _ _ _ _ hp
           cases hv
           exact ⟨_, rfl⟩
         · exact absurd hrest (runI_throw_bind_ne _ _ _ _ _ _ _ _))
  refine hasType_int_at _ _ _ _ hf ti 256 false hti htk _ ?_
  have h0 := Int.emod_nonneg n (show (wordMod : Int) ≠ 0 by decide)
  have h1 := Int.emod_lt_of_pos n (show (0 : Int) < wordMod by decide)
  rw [IntTy.fits_iff]
  simp only [IntTy.min, IntTy.max, Bool.false_eq_true, ↓reduceIte]
  unfold wordMod at h0 h1 ⊢
  omega

/-- `PointerCast` gives a value of its target type: a pointer kept, a pointer's address wrapped
    into an integer type, an integer's bit pattern as an address. -/
theorem evalExpr_pointerCast_at (prog : Program) (host : Host ρ σ) (widths : IntWidths prog)
    (fr : Frame) (src : Operand) (to : TypeId) (name : String) (func : Func) (result : ValueId)
    (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.pointerCast src to) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (f : Nat) (hf : 0 < f) (henv : EnvTypedAt prog st.tys f fr)
    (hrun : runI (evalExpr prog host fr (.pointerCast src to)) st r s =
      some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys f info.ty v = true := by
  cases hsrc : fr.body.values[src.value]? with
  | none =>
    simp [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hty
  | some srcInfo =>
  simp only [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, pure_bind] at hty
  have hok := checkThat_ok hty
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨-, rfl⟩ := hok
  simp only [evalExpr] at hrun
  obtain ⟨a, st₁, s₁, ha, hrest⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hat, rfl, rfl⟩ := value_typed_at henv ha hsrc
  obtain ⟨ti, st₂, s₂, hrunTi, hrest₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrest
  obtain ⟨hti, rfl, rfl⟩ := typeInfo_run hrunTi
  obtain ⟨tname, tkind, _⟩ := ti
  cases a <;> cases tkind <;> simp only [malformed] at hrest₂
  all_goals first
    | exact absurd hrest₂ (runI_throw_ne _ _ _ _ _ _ _)
    | skip
  · obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hrest₂
    cases hv
    exact hasType_ptr_at _ _ _ _ hf _ hti _ _ (by rfl) _ (toNat_emod_lt _)
  · obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hrest₂
    cases hv
    exact hasType_int_at _ _ _ _ hf _ _ _ hti (by rfl) _
      (IntTy.wrap_fits _ (by have := (widths _ _ _ _ hti (by rfl)).1; simp; omega) _)
  · obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hrest₂
    cases hv
    exact hasType_ptr_at _ _ _ _ hf _ hti _ _ (by rfl) _ (hasType_ptr_lt hat)

/-- `GetEnumTag` gives the variant of its operand as an integer of `enum_tag_ty`: of a value, its
    tag; through an access, the tag read (in range, as `loadEnumTag` checks). -/
theorem evalExpr_getEnumTag_at (prog : Program) (host : Host ρ σ) (counts : EnumCounts prog)
    (fr : Frame) (src : Operand) (name : String) (func : Func) (result : ValueId)
    (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.getEnumTag src) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (f : Nat) (hf : 0 < f) (henv : EnvTypedAt prog st.tys f fr)
    (hcells : CellsTyped prog st)
    (hrun : runI (evalExpr prog host fr (.getEnumTag src)) st r s =
      some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys f info.ty v = true := by
  cases hsrc : fr.body.values[src.value]? with
  | none =>
    simp [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hty
  | some srcInfo =>
  simp only [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, pure_bind] at hty
  obtain ⟨k, hk, hrest⟩ := except_bind_ok hty
  obtain ⟨ei, hei, rfl⟩ : ∃ ei, prog.types[capTarget prog srcInfo.ty]? = some ei ∧ ei.kind = k := by
    unfold kindOf at hk
    split at hk
    · rename_i i heq; cases hk; exact ⟨i, heq, rfl⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at hk
  obtain ⟨ename, ekind, _⟩ := ei
  cases ekind <;> simp only [Bool.false_eq_true] at hrest
  all_goals first
    | (simp [checkThat, throw, throwThe, MonadExceptOf.throw] at hrest; done)
    | skip
  rename_i variants
  have hres := checkThat_ok hrest
  have hres' : kind? prog info.ty = some (.int (BodyCtx.tagBits variants.size) false) := by simpa using hres
  obtain ⟨ri, hri, hrk⟩ := kind?_some hres'
  -- The tag is one of the variants.
  simp only [evalExpr] at hrun
  obtain ⟨tag, st₁, s₁, htag, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp
  cases hv
  have hlt : tag < variants.size := by
    unfold enumTag at htag
    obtain ⟨a, st₂, s₂, ha, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ htag
    obtain ⟨hat, rfl, rfl⟩ := value_typed_at henv ha hsrc
    rw [valueTy_eq fr hsrc, pure_bind] at h₂
    obtain ⟨ti, st₃, s₃, hti, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
    obtain ⟨hti', rfl, rfl⟩ := typeInfo_run hti
    obtain ⟨n, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
    obtain ⟨tname, tkind, _⟩ := ti
    cases tkind
    case capability kind target =>
      have hcap : capTarget prog srcInfo.ty = target := by simp [capTarget, hti']
      rw [hcap] at hei
      cases a with
      | ref rf =>
        simp only [hasType, hti'] at hat
        exact loadEnumTag_lt prog host rf target _ variants hei rfl _ _ _ _ _ hat hcells _ h₃
      | _ => simp [hasType, hti'] at hat
    all_goals
      have hcap : capTarget prog srcInfo.ty = srcInfo.ty := by simp [capTarget, hti']
      rw [hcap] at hei
      exact tag_lt hei rfl hat h₃
  exact hasType_int_at _ _ _ _ hf ri _ _ hri hrk _
    (fits_unsigned _ _ (Nat.lt_of_lt_of_le hlt (tagBits_bound _ (counts _ _ _ hei rfl))))

/-- `StructuralRepack` forwards its source, which is of the result's type: the typing rule makes
    the two types of one shape. -/
theorem evalExpr_structuralRepack_at (prog : Program) (host : Host ρ σ) (fr : Frame) (src : Operand)
    (mapping : Array RepackField) (name : String) (func : Func) (result : ValueId) (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.structuralRepack src mapping) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (f : Nat) (henv : EnvTypedAt prog st.tys f fr)
    (hrun : runI (evalExpr prog host fr (.structuralRepack src mapping)) st r s =
      some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys f info.ty v = true := by
  cases hsrc : fr.body.values[src.value]? with
  | none =>
    simp [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hty
  | some srcInfo =>
  simp only [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, pure_bind] at hty
  have hshape := checkThat_ok hty
  simp only [evalExpr] at hrun
  obtain ⟨a, st₁, s₁, ha, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hat, rfl, rfl⟩ := value_typed_at henv ha hsrc
  obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp
  cases hv
  exact hasType_sameShape prog _ _ rfl _ _ _ _ _ hshape hat

theorem evalExpr_forward_at (prog : Program) (host : Host ρ σ) (fr : Frame) (src : Operand)
    (name : String) (func : Func) (result : ValueId) (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.forward src) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (f : Nat) (henv : EnvTypedAt prog st.tys f fr)
    (hrun : runI (evalExpr prog host fr (.forward src)) st r s = some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.tys f info.ty v = true := by
  cases hsrc : fr.body.values[src.value]? with
  | none =>
    simp [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hty
  | some srcInfo =>
  simp only [BodyCtx.expr, BodyCtx.valueTy, BodyCtx.operandTy, hinfo, hsrc, pure_bind] at hty
  have hsame := checkThat_ok hty
  simp only [beq_iff_eq] at hsame
  simp only [evalExpr] at hrun
  obtain ⟨a, st₁, s₁, ha, hp⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hat, rfl, rfl⟩ := value_typed_at henv ha hsrc
  obtain ⟨hv, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp
  cases hv
  rw [← hsame]; exact hat

/-- A value is of a type when it is at some fuel. -/
def Typed (prog : Program) (ctys : Array TypeId) (ty : TypeId) (v : Value) : Prop :=
  ∃ f, hasType prog ctys f ty v = true

/-- Every value the frame defines is of its type (at some fuel). -/
def EnvTypedEx (prog : Program) (ctys : Array TypeId) (fr : Frame) : Prop :=
  ∀ (i : Nat) x (info : ValueInfo), fr.env[i]? = some (some x) → fr.body.values[i]? = some info →
    Typed prog ctys info.ty x

theorem EnvTypedAt.mono {prog : Program} {ctys : Array TypeId} {fr : Frame} {f f' : Nat}
    (h : EnvTypedAt prog ctys f fr) (hf : f ≤ f') : EnvTypedAt prog ctys f' fr :=
  fun i x info he hi => hasType_mono prog ctys f f' hf _ _ (h i x info he hi)

/-- The frame's finitely many values are typed at one fuel. -/
theorem envTypedAt_of_ex {prog : Program} {ctys : Array TypeId} {fr : Frame}
    (h : EnvTypedEx prog ctys fr) : ∃ f, EnvTypedAt prog ctys f fr := by
  have key : ∀ n : Nat, ∃ f, ∀ i : Nat, i < n → ∀ x (info : ValueInfo), fr.env[i]? = some (some x) →
      fr.body.values[i]? = some info → hasType prog ctys f info.ty x = true := by
    intro n
    induction n with
    | zero => exact ⟨0, fun _ hi => nomatch hi⟩
    | succ n ih =>
      obtain ⟨f, hf⟩ := ih
      have hn : ∃ g, ∀ x (info : ValueInfo), fr.env[n]? = some (some x) →
          fr.body.values[n]? = some info → hasType prog ctys g info.ty x = true := by
        cases he : fr.env[n]? with
        | none => exact ⟨0, fun _ _ h => nomatch h⟩
        | some o =>
          cases o with
          | none => exact ⟨0, fun _ _ h => nomatch h⟩
          | some x =>
            cases hi : fr.body.values[n]? with
            | none => exact ⟨0, fun _ _ _ h => nomatch h⟩
            | some info =>
              obtain ⟨g, hg⟩ := h n x info he hi
              exact ⟨g, fun x' info' hx hi' => by
                simp only [he, hi, Option.some.injEq] at hx hi'
                subst hx; subst hi'; exact hg⟩
      obtain ⟨g, hg⟩ := hn
      refine ⟨max f g, fun i hi x info he hinfo => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hasType_mono prog ctys f _ (Nat.le_max_left _ _) _ _ (hf i hi x info he hinfo)
      · exact hasType_mono prog ctys g _ (Nat.le_max_right _ _) _ _ (hg x info he hinfo)
  obtain ⟨f, hf⟩ := key fr.env.size
  refine ⟨f, fun i x info he hinfo => hf i ?_ x info he hinfo⟩
  exact (Array.getElem?_eq_some_iff.mp he).1

/-- Preservation for expressions, at one invariant: an expression of every form but `Const`,
    `ScalarCast` and `CodeRegionRef`, accepted by the typing rules, in a frame whose values are
    typed (`EnvTypedEx`), gives a value of the result's type, for a table with `IntWidths` and
    `EnumCounts`. -/
theorem evalExpr_typed (prog : Program) (host : Host ρ σ) (widths : IntWidths prog)
    (counts : EnumCounts prog) (fr : Frame) (e : Expr)
    (he : match e with
      | .const _ | .scalarCast .. | .codeRegionRef _ => False
      | _ => True)
    (name : String) (func : Func) (result : ValueId) (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result e = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (henv : EnvTypedEx prog st.tys fr)
    (hcells : CellsTyped prog st)
    (hrun : runI (evalExpr prog host fr e) st r s = some (.ok (.ok ((v, fr'), st'), s'))) :
    Typed prog st'.tys info.ty v := by
  obtain ⟨f₀, hf₀⟩ := envTypedAt_of_ex henv
  -- Fuel enough for every form: at least 1, and room for a projection's path.
  have hpos : 0 < f₀ + 1 := Nat.succ_pos _
  have henv1 := hf₀.mono (Nat.le_succ f₀)
  cases e with
  | forward src => exact ⟨_, evalExpr_forward_at prog host fr src name func result info hty hinfo
      st r s v fr' st' s' _ henv1 hrun⟩
  | projectValue src path =>
    exact ⟨f₀, evalExpr_projectValue prog host fr src path name func result info hty hinfo
      st r s v fr' st' s' f₀ (hf₀.mono (Nat.le_add_right _ _)) hrun⟩
  | load p m => exact absurd hrun (evalExpr_not_value prog host fr _ (.inl ⟨p, m, rfl⟩) _ _ _ _ _ _ _)
  | borrow p k m =>
    exact absurd hrun (evalExpr_not_value prog host fr _ (.inr (.inl ⟨p, k, m, rfl⟩)) _ _ _ _ _ _ _)
  | makeView p m =>
    exact absurd hrun (evalExpr_not_value prog host fr _ (.inr (.inr (.inl ⟨p, m, rfl⟩))) _ _ _ _ _ _ _)
  | call a b c d =>
    exact absurd hrun
      (evalExpr_not_value prog host fr _ (.inr (.inr (.inr ⟨a, b, c, d, rfl⟩))) _ _ _ _ _ _ _)
  | const => exact he.elim
  | scalarCast => exact he.elim
  | codeRegionRef => exact he.elim
  | unary op src => exact ⟨_, evalExpr_unary_at prog host widths fr src op name func result info
      hty hinfo st r s v fr' st' s' _ hpos henv1 hrun⟩
  | binary op l rr => exact ⟨_, evalExpr_binary_at prog host widths fr l rr op name func result
      info hty hinfo st r s v fr' st' s' _ hpos henv1 hrun⟩
  | pointerCast src to => exact ⟨_, evalExpr_pointerCast_at prog host widths fr src to name func
      result info hty hinfo st r s v fr' st' s' _ hpos henv1 hrun⟩
  | arrayRepeat ty src => exact ⟨_, evalExpr_arrayRepeat prog host fr ty src name func result info
      hty hinfo st r s v fr' st' s' _ hf₀ hrun⟩
  | aggregateMake ty fs => exact ⟨_, evalExpr_aggregateMake prog host fr ty fs name func result
      info hty hinfo st r s v fr' st' s' _ hf₀ hrun⟩
  | enumMake ty vr fs => exact ⟨_, evalExpr_enumMake prog host fr ty vr fs name func result info
      hty hinfo st r s v fr' st' s' _ hf₀ hrun⟩
  | getEnumTag src => exact ⟨_, evalExpr_getEnumTag_at prog host counts fr src name func result
      info hty hinfo st r s v fr' st' s' _ hpos henv1 hcells hrun⟩
  | isEnumVariant src vr => exact ⟨_, evalExpr_isEnumVariant_at prog host fr src vr name func
      result info hty hinfo st r s v fr' st' s' _ hpos hrun⟩
  | structuralRepack src m => exact ⟨_, evalExpr_structuralRepack_at prog host fr src m name func
      result info hty hinfo st r s v fr' st' s' _ henv1 hrun⟩
  | codeRegionOffset t => exact ⟨_, evalExpr_codeRegion_at prog host fr _ t (.inl rfl) name func
      result info hty hinfo st r s v fr' st' s' _ hpos hrun⟩
  | codeRegionLen t => exact ⟨_, evalExpr_codeRegion_at prog host fr _ t (.inr rfl) name func
      result info hty hinfo st r s v fr' st' s' _ hpos hrun⟩

end Fe.Sem
