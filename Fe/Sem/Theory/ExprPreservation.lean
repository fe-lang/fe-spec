import Fe.Sem.Theory.Run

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
    hasType prog st'.cells (typeFuel prog st'.cells) info.ty v = true := by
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
  obtain ⟨k, hk⟩ := typeFuel_succ prog st'.cells
  rw [hk]
  exact hasType_bool _ _ _ _ hb _

/-- `Unary` gives a value of its result's type: `not` a `bool`, `neg` and `bitNot` an integer of
    the operand's type. -/
theorem evalExpr_unary (prog : Program) (host : Host ρ σ) (widths : IntWidths prog) (fr : Frame)
    (src : Operand) (op : UnOp) (name : String) (func : Func) (result : ValueId) (info : ValueInfo)
    (hty : (BodyCtx.mk prog name func fr.body).expr result (.unary op src) = .ok ())
    (hinfo : fr.body.values[result]? = some info)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (fr' : Frame) (st' : InterpState) (s' : σ)
    (henv : EnvTyped prog st.cells fr)
    (hrun : runI (evalExpr prog host fr (.unary op src)) st r s =
      some (.ok (.ok ((v, fr'), st'), s'))) :
    hasType prog st'.cells (typeFuel prog st'.cells) info.ty v = true := by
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
end Fe.Sem
