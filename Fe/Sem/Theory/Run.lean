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

theorem typeFuel_succ (prog : Program) (cells : Array (Option Value)) :
    ∃ k, typeFuel prog cells = k + 1 :=
  ⟨typeFuel prog cells - 1, by
    have : 0 < typeFuel prog cells := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega⟩

theorem kind?_some {prog : Program} {ty : TypeId} {k : TyKind} (h : kind? prog ty = some k) :
    ∃ info, prog.types[ty]? = some info ∧ info.kind = k := by
  unfold kind? at h
  cases hty : prog.types[ty]? with
  | none => simp [hty] at h
  | some info => simp [hty] at h; exact ⟨info, rfl, h⟩

theorem hasType_bool (prog : Program) (cells : Array (Option Value)) (fuel : Nat) (ty : TypeId)
    (hb : isBool prog ty = true) (b : Bool) : hasType prog cells (fuel + 1) ty (.bool b) = true := by
  have : kind? prog ty = some .bool := by simpa [isBool] using hb
  obtain ⟨info, hty, hk⟩ := kind?_some this
  obtain ⟨_, kind, _⟩ := info
  simp only at hk
  subst hk
  simp [hasType, hty]

theorem hasType_int (prog : Program) (cells : Array (Option Value)) (fuel : Nat) (ty : TypeId)
    (info : TypeInfo) (bits : Nat) (signed : Bool) (hty : prog.types[ty]? = some info)
    (hk : info.kind = .int bits signed) (n : Int) :
    hasType prog cells (fuel + 1) ty (.int n) = (⟨bits, signed⟩ : IntTy).fits n := by
  obtain ⟨_, kind, _⟩ := info
  simp only at hk
  subst hk
  simp [hasType, hty]

theorem hasType_int_inv {prog : Program} {cells : Array (Option Value)} {fuel : Nat} {ty : TypeId}
    {info : TypeInfo} {bits : Nat} {signed : Bool} (hty : prog.types[ty]? = some info)
    (hk : info.kind = .int bits signed) {v : Value} (h : hasType prog cells fuel ty v = true) :
    ∃ n, v = .int n ∧ (⟨bits, signed⟩ : IntTy).fits n = true := by
  cases fuel with
  | zero => simp [hasType] at h
  | succ fuel =>
    obtain ⟨_, kind, _⟩ := info
    simp only at hk
    subst hk
    cases v <;> simp [hasType, hty] at h
    exact ⟨_, rfl, h⟩

theorem hasType_bool_fuel (prog : Program) (cells : Array (Option Value)) (ty : TypeId)
    (hb : isBool prog ty = true) (b : Bool) :
    hasType prog cells (typeFuel prog cells) ty (.bool b) = true := by
  obtain ⟨k, hk⟩ := typeFuel_succ prog cells
  rw [hk]; exact hasType_bool _ _ _ _ hb _

theorem hasType_int_fuel (prog : Program) (cells : Array (Option Value)) (ty : TypeId)
    (info : TypeInfo) (bits : Nat) (signed : Bool) (hty : prog.types[ty]? = some info)
    (hk : info.kind = .int bits signed) (n : Int) (hn : (⟨bits, signed⟩ : IntTy).fits n = true) :
    hasType prog cells (typeFuel prog cells) ty (.int n) = true := by
  obtain ⟨k, hk'⟩ := typeFuel_succ prog cells
  rw [hk', hasType_int _ _ _ _ _ _ _ hty hk]; exact hn

theorem hasType_bool_inv {prog : Program} {cells : Array (Option Value)} {fuel : Nat} {ty : TypeId}
    (hb : isBool prog ty = true) {v : Value} (h : hasType prog cells fuel ty v = true) :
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
theorem hasType_ptr_lt {prog : Program} {cells : Array (Option Value)} {fuel : Nat} {ty : TypeId}
    {p : Nat} (h : hasType prog cells fuel ty (.ptr p) = true) : p < 2 ^ 256 := by
  cases fuel with
  | zero => simp [hasType] at h
  | succ fuel =>
    unfold hasType at h
    split at h <;> simp_all

theorem hasType_ptr (prog : Program) (cells : Array (Option Value)) (ty : TypeId) (info : TypeInfo)
    (hty : prog.types[ty]? = some info) (pointee : TypeId) (space : AddressSpace)
    (hk : info.kind = .ptr pointee space) (p : Nat) (hp : p < 2 ^ 256) :
    hasType prog cells (typeFuel prog cells) ty (.ptr p) = true := by
  obtain ⟨k, hk'⟩ := typeFuel_succ prog cells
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
theorem value_typed {prog : Program} {cells : Array (Option Value)} {fr : Frame}
    (henv : EnvTyped prog cells fr) {i : ValueId} {st st' : InterpState} {r : ρ} {s s' : σ}
    {x : Value} (h : runI (fr.value i) st r s = some (.ok (.ok (x, st'), s')))
    {info : ValueInfo} (hinfo : fr.body.values[i]? = some info) :
    hasType prog cells (typeFuel prog cells) info.ty x = true ∧ st' = st ∧ s' = s := by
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
