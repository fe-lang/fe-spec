import Fe.Sem.Theory.StateCodec

/-!
# Runs and typing lookups

Lemmas the theorems about the interpreter share: successful runs of `InterpM` computations
(`runI`) taken apart, the checker's `Except` steps, and typing facts read off the type table.
-/

set_option linter.unusedSimpArgs false

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- A specification failure is no success. -/
theorem runI_throw_ne {α : Type} (e : SpecError) (st st' : InterpState) (r : ρ) (s s' : σ) (a : α) :
    runI (throwThe SpecError e : InterpM ρ σ α) st r s ≠ some (.ok (.ok (a, st'), s')) := by
  simp [runI, throwThe, MonadExceptOf.throw, StateT.run, ExceptT.run, ReaderT.run, StateT.lift,
    ExceptT.mk, pure, ReaderT.pure, StateT.pure, ExceptT.pure, bind, StateT.bind, ExceptT.bind,
    ExceptT.bindCont, ReaderT.bind, Option.bind, throw, liftM, monadLift, MonadLift.monadLift]

theorem runI_throw_bind_ne {α β : Type} (e : SpecError) (f : α → InterpM ρ σ β) (st st' : InterpState)
    (r : ρ) (s s' : σ) (b : β) :
    runI ((throwThe SpecError e : InterpM ρ σ α) >>= f) st r s ≠ some (.ok (.ok (b, st'), s')) := by
  intro h
  obtain ⟨_, _, _, h₁, _⟩ := runI_bind _ _ _ _ _ _ _ _ h
  exact runI_throw_ne _ _ _ _ _ _ _ h₁

/-- `zipExact` that succeeds had parts of one number. -/
theorem runI_zipExact {α β γ : Type} (what : String) (a : Array α) (b : Array β)
    (f : Array (α × β) → InterpM ρ σ γ) (st st' : InterpState) (r : ρ) (s s' : σ) (c : γ)
    (h : runI (zipExact what a b >>= f) st r s = some (.ok (.ok (c, st'), s'))) :
    a.size = b.size ∧ runI (f (a.zip b)) st r s = some (.ok (.ok (c, st'), s')) := by
  unfold zipExact at h
  split at h
  · rename_i hs
    rw [pure_bind] at h
    exact ⟨by simpa using hs, h⟩
  · exact absurd h (runI_throw_bind_ne _ _ _ _ _ _ _ _)

/-- Every integer type of the table has 2 to 256 bits (`checkTypeTable` checks 8 to 256). -/
def IntWidths (prog : Program) : Prop :=
  ∀ (ty : TypeId) info bits signed, prog.types[ty]? = some info → info.kind = .int bits signed →
    2 ≤ bits ∧ bits ≤ 256

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem checkThat_ok {b : Bool} {w : Unit → String} (h : checkThat b w = .ok ()) : b = true := by
  unfold checkThat at h
  by_cases hb : b = true
  · exact hb
  · simp [hb, throw, throwThe, MonadExceptOf.throw] at h

theorem typeFuel_succ (prog : Program) : ∃ k, typeFuel prog = k + 1 := ⟨_, rfl⟩

theorem kind?_some {prog : Program} {ty : TypeId} {k : TyKind} (h : kind? prog ty = some k) :
    ∃ info, prog.types[ty]? = some info ∧ info.kind = k := by
  unfold kind? at h
  cases hty : prog.types[ty]? with
  | none => simp [hty] at h
  | some info => simp [hty] at h; exact ⟨info, rfl, h⟩

theorem hasType_bool (prog : Program) (tys : Array TypeId) (fuel : Nat) (ty : TypeId)
    (hb : isBool prog ty = true) (b : Bool) : hasType prog tys (fuel + 1) ty (.bool b) = true := by
  have : kind? prog ty = some .bool := by simpa [isBool] using hb
  obtain ⟨info, hty, hk⟩ := kind?_some this
  obtain ⟨_, kind, _⟩ := info
  simp only at hk
  subst hk
  simp [hasType, hty]

theorem hasType_int (prog : Program) (tys : Array TypeId) (fuel : Nat) (ty : TypeId)
    (info : TypeInfo) (bits : Nat) (signed : Bool) (hty : prog.types[ty]? = some info)
    (hk : info.kind = .int bits signed) (n : Int) :
    hasType prog tys (fuel + 1) ty (.int n) = (⟨bits, signed⟩ : IntTy).fits n := by
  obtain ⟨_, kind, _⟩ := info
  simp only at hk
  subst hk
  simp [hasType, hty]

theorem hasType_int_inv {prog : Program} {tys : Array TypeId} {fuel : Nat} {ty : TypeId}
    {info : TypeInfo} {bits : Nat} {signed : Bool} (hty : prog.types[ty]? = some info)
    (hk : info.kind = .int bits signed) {v : Value} (h : hasType prog tys fuel ty v = true) :
    ∃ n, v = .int n ∧ (⟨bits, signed⟩ : IntTy).fits n = true := by
  cases fuel with
  | zero => simp [hasType] at h
  | succ fuel =>
    obtain ⟨_, kind, _⟩ := info
    simp only at hk
    subst hk
    cases v <;> simp [hasType, hty] at h
    exact ⟨_, rfl, h⟩

theorem hasType_bool_fuel (prog : Program) (tys : Array TypeId) (ty : TypeId)
    (hb : isBool prog ty = true) (b : Bool) :
    hasType prog tys (typeFuel prog) ty (.bool b) = true := by
  obtain ⟨k, hk⟩ := typeFuel_succ prog
  rw [hk]; exact hasType_bool _ _ _ _ hb _

theorem hasType_int_fuel (prog : Program) (tys : Array TypeId) (ty : TypeId)
    (info : TypeInfo) (bits : Nat) (signed : Bool) (hty : prog.types[ty]? = some info)
    (hk : info.kind = .int bits signed) (n : Int) (hn : (⟨bits, signed⟩ : IntTy).fits n = true) :
    hasType prog tys (typeFuel prog) ty (.int n) = true := by
  obtain ⟨k, hk'⟩ := typeFuel_succ prog
  rw [hk', hasType_int _ _ _ _ _ _ _ hty hk]; exact hn

theorem hasType_bool_inv {prog : Program} {tys : Array TypeId} {fuel : Nat} {ty : TypeId}
    (hb : isBool prog ty = true) {v : Value} (h : hasType prog tys fuel ty v = true) :
    ∃ b, v = .bool b := by
  have : kind? prog ty = some .bool := by simpa [isBool] using hb
  obtain ⟨info, hty, hk⟩ := kind?_some this
  cases fuel with
  | zero => simp [hasType] at h
  | succ fuel =>
    obtain ⟨_, kind, _⟩ := info
    simp only at hk
    subst hk
    cases v <;> simp [hasType, hty] at h
    exact ⟨_, rfl⟩

theorem isInt_some {prog : Program} {ty : TypeId} (h : isInt prog ty = true) :
    ∃ info bits signed, prog.types[ty]? = some info ∧ info.kind = .int bits signed := by
  cases hk : kind? prog ty with
  | none => simp [isInt, hk] at h
  | some k =>
    cases k <;> simp [isInt, hk] at h
    obtain ⟨info, hty, hk'⟩ := kind?_some hk
    exact ⟨info, _, _, hty, hk'⟩

/-- A pointer of any type is a word. -/
theorem hasType_ptr_lt {prog : Program} {tys : Array TypeId} {fuel : Nat} {ty : TypeId}
    {p : Nat} (h : hasType prog tys fuel ty (.ptr p) = true) : p < 2 ^ 256 := by
  cases fuel with
  | zero => simp [hasType] at h
  | succ fuel =>
    unfold hasType at h
    split at h <;> simp_all

theorem hasType_ptr (prog : Program) (tys : Array TypeId) (ty : TypeId) (info : TypeInfo)
    (hty : prog.types[ty]? = some info) (pointee : TypeId) (space : AddressSpace)
    (hk : info.kind = .ptr pointee space) (p : Nat) (hp : p < 2 ^ 256) :
    hasType prog tys (typeFuel prog) ty (.ptr p) = true := by
  obtain ⟨k, hk'⟩ := typeFuel_succ prog
  rw [hk']
  obtain ⟨_, kind, _⟩ := info
  simp only at hk
  subst hk
  simp [hasType, hty, hp]

theorem typeInfo_run {prog : Program} {ty : TypeId} {st st' : InterpState} {r : ρ} {s s' : σ}
    {i : TypeInfo} (h : runI (typeInfo prog ty : InterpM ρ σ TypeInfo) st r s =
      some (.ok (.ok (i, st'), s'))) :
    prog.types[ty]? = some i ∧ st' = st ∧ s' = s := by
  unfold typeInfo expectSome at h
  split at h
  · rename_i heq
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨heq, rfl, rfl⟩
  · exact absurd h (runI_throw_ne _ _ _ _ _ _ _)

theorem toNat_emod_lt (n : Int) : (n % (wordMod : Int)).toNat < 2 ^ 256 := by
  have h0 := Int.emod_nonneg n (show (wordMod : Int) ≠ 0 by decide)
  have h1 := Int.emod_lt_of_pos n (show (0 : Int) < wordMod by decide)
  unfold wordMod at h0 h1 ⊢; omega

/-- A defined value the frame reads is of its type. -/
theorem value_typed {prog : Program} {tys : Array TypeId} {fr : Frame}
    (henv : EnvTyped prog tys fr) {i : ValueId} {st st' : InterpState} {r : ρ} {s s' : σ}
    {x : Value} (h : runI (fr.value i) st r s = some (.ok (.ok (x, st'), s')))
    {info : ValueInfo} (hinfo : fr.body.values[i]? = some info) :
    hasType prog tys (typeFuel prog) info.ty x = true ∧ st' = st ∧ s' = s := by
  obtain ⟨he, rfl, rfl⟩ := value_run _ _ _ _ _ _ _ _ h
  exact ⟨henv _ _ _ he hinfo, rfl, rfl⟩

theorem checkThat_bind_ok {β : Type} {b : Bool} {w : Unit → String} {f : Unit → CheckM β} {x : β}
    (h : (checkThat b w >>= f) = .ok x) : b = true ∧ f () = .ok x := by
  unfold checkThat at h
  by_cases hb : b = true
  · simp only [hb, ↓reduceIte] at h; exact ⟨hb, h⟩
  · simp [hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem valueTy_eq (fr : Frame) {v : ValueId} {info : ValueInfo}
    (h : fr.body.values[v]? = some info) : (fr.valueTy v : InterpM ρ σ TypeId) = pure info.ty := by
  simp [Frame.valueTy, h, expectSome]

theorem intTyOf_eq (prog : Program) {ty : TypeId} {info : TypeInfo} {bits : Nat} {signed : Bool}
    (hty : prog.types[ty]? = some info) (hk : info.kind = .int bits signed) :
    (intTyOf prog ty : InterpM ρ σ IntTy) = pure ⟨bits, signed⟩ := by
  obtain ⟨_, kind, _⟩ := info
  simp only at hk
  subst hk
  simp [intTyOf, intTy?, hty, expectSome]

/-- A successful `liftOp` is the result it lifts. -/
theorem runI_liftOp {α : Type} (o : OpResult α) (st st' : InterpState) (r : ρ) (s s' : σ) (a : α)
    (h : runI (liftOp o : InterpM ρ σ α) st r s = some (.ok (.ok (a, st'), s'))) :
    o = .ok a ∧ st' = st ∧ s' = s := by
  cases o with
  | error e => exact absurd h (liftOp_error _ _ _ _ _ _ _)
  | ok b =>
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨rfl, rfl, rfl⟩

end Fe.Sem

namespace Fe.Sem

open Fe.IR

/-- Typing at a fuel holds at every larger fuel. -/
theorem hasType_mono (prog : Program) (tys : Array TypeId) :
    ∀ f f', f ≤ f' → ∀ ty v, hasType prog tys f ty v = true → hasType prog tys f' ty v = true
  | 0, _, _, _, _, h => by simp [hasType] at h
  | f + 1, f', hf, ty, v, h => by
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    have hfg : f ≤ g := by omega
    have ih := hasType_mono prog tys f g hfg
    cases hty : prog.types[ty]? with
    | none => simp [hasType, hty] at h
    | some info =>
      obtain ⟨_, kind, _⟩ := info
      cases kind <;> cases v <;> simp only [hasType, hty] at h ⊢ <;> try exact h
      case enum.variant =>
        revert h; split
        · simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem]
          exact fun ⟨hs, hall⟩ => ⟨hs, fun p hp => ih _ _ (hall p hp)⟩
        · simp
      all_goals
        simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at h ⊢
        exact ⟨h.1, fun p hp => ih _ _ (h.2 p hp)⟩

end Fe.Sem

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- A successful read of a list of operands reads each from the frame, and changes nothing. -/
theorem runI_values (fr : Frame) (r : ρ) :
    ∀ (l : List Operand) (xs : List Value) (st st' : InterpState) (s s' : σ),
      runI (l.mapM (fun o => fr.value o.value)) st r s = some (.ok (.ok (xs, st'), s')) →
      st' = st ∧ s' = s ∧ xs.length = l.length ∧
        ∀ i (h₁ : i < l.length) (h₂ : i < xs.length), fr.env[l[i].value]? = some (some xs[i])
  | [], xs, st, st', s, s', h => by
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
  | o :: l, xs, st, st', s, s', h => by
    rw [List.mapM_cons] at h
    obtain ⟨x, st₁, s₁, hx, h₁⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨he, rfl, rfl⟩ := value_run _ _ _ _ _ _ _ _ hx
    obtain ⟨ys, st₂, s₂, hys, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h₁
    obtain ⟨rfl, rfl, hlen, hall⟩ := runI_values fr r l ys _ _ _ _ hys
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
    refine ⟨rfl, rfl, by simp [hlen], fun i h₁ h₂ => ?_⟩
    cases i with
    | zero => exact he
    | succ i => exact hall i (by simp at h₁; omega) (by simp at h₂; omega)

/-- A successful check of a list of operands' types gives each operand's type. -/
theorem operandTys_ok (c : BodyCtx) :
    ∀ (l : List Operand) (tys : List TypeId), l.mapM c.operandTy = .ok tys →
      tys.length = l.length ∧ ∀ i (h₁ : i < l.length) (h₂ : i < tys.length),
        ∃ info, c.body.values[l[i].value]? = some info ∧ info.ty = tys[i]
  | [], tys, h => by
    simp [List.mapM_nil, pure, Except.pure] at h
    subst h; exact ⟨rfl, fun _ h => nomatch h⟩
  | o :: l, tys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨t, ht, h₁⟩ := except_bind_ok h
    obtain ⟨ts, hts, h₂⟩ := except_bind_ok h₁
    simp [pure, Except.pure] at h₂
    subst h₂
    obtain ⟨hlen, hall⟩ := operandTys_ok c l ts hts
    refine ⟨by simp [hlen], fun i h₁ h₂ => ?_⟩
    cases i with
    | zero =>
      simp only [BodyCtx.operandTy, BodyCtx.valueTy] at ht
      split at ht
      · rename_i info hinfo
        simp [pure, Except.pure] at ht
        exact ⟨info, hinfo, ht⟩
      · simp [throw, throwThe, MonadExceptOf.throw] at ht
    | succ i => exact hall i (by simp at h₁; omega) (by simp at h₂; omega)

end Fe.Sem
