import Fe.Sem.Int

/-!
# Integer results are in range

The scalar core of preservation: the integer operations give values their type has.
-/

namespace Fe.Sem.IntTy

open Fe.IR

theorem fits_iff (t : IntTy) (n : Int) : t.fits n = true ↔ t.min ≤ n ∧ n ≤ t.max := by
  simp [fits]

theorem ofPattern_fits (t : IntTy) (h : 0 < t.bits) (p : Nat) : t.fits (t.ofPattern p) = true := by
  rw [fits_iff]
  obtain ⟨b, hb⟩ : ∃ b, t.bits = b + 1 := ⟨t.bits - 1, by omega⟩
  have hlt : p % 2 ^ t.bits < 2 ^ t.bits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpow : (2 : Nat) ^ t.bits = 2 * 2 ^ b := by rw [hb, Nat.pow_succ]; omega
  have hI : (2 : Int) ^ t.bits = 2 * ((2 ^ b : Nat) : Int) := by
    rw [show (2 : Int) ^ t.bits = ((2 ^ t.bits : Nat) : Int) by push_cast; rfl, hpow]; push_cast; rfl
  have hI' : (2 : Int) ^ b = ((2 ^ b : Nat) : Int) := by push_cast; rfl
  have hb' : t.bits - 1 = b := by omega
  unfold ofPattern min max
  rw [hb', hI, hI']
  generalize p % 2 ^ t.bits = q at *
  rw [hpow] at hlt
  generalize (2 : Nat) ^ b = B at *
  cases t.signed
  · simp; omega
  · simp only [Bool.true_and, ite_true]
    split <;> rename_i hq <;> simp only [decide_eq_true_eq] at hq <;>
      (try simp only [hpow]) <;> push_cast <;> omega

theorem wrap_fits (t : IntTy) (h : 0 < t.bits) (n : Int) : t.fits (t.wrap n) = true :=
  ofPattern_fits t h _

theorem checked_fits (t : IntTy) (n r : Int) (hr : t.checked n = .ok r) : t.fits r = true := by
  unfold checked at hr
  split at hr
  · cases hr; assumption
  · cases hr

theorem zero_fits (t : IntTy) : t.fits 0 = true := by
  rw [fits_iff]; unfold min max
  have h1 : (1 : Int) ≤ 2 ^ t.bits := by exact_mod_cast Nat.one_le_two_pow
  have h2 : (1 : Int) ≤ 2 ^ (t.bits - 1) := by exact_mod_cast Nat.one_le_two_pow
  cases t.signed <;> simp <;> omega

theorem tmod_bounds (a b : Int) : (0 ≤ a → 0 ≤ a.tmod b ∧ a.tmod b ≤ a) ∧ (a < 0 → a ≤ a.tmod b ∧ a.tmod b ≤ 0) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => have := Nat.mod_le m n; simp only [Int.tmod, Int.ofNat_eq_natCast]; omega
    | negSucc n => have := Nat.mod_le m (n + 1); simp only [Int.tmod, Int.ofNat_eq_natCast, Nat.succ_eq_add_one]; omega
  | negSucc m =>
    cases b with
    | ofNat n => have := Nat.mod_le (m + 1) n; simp only [Int.tmod, Int.negSucc_eq, Int.ofNat_eq_natCast, Nat.succ_eq_add_one]; omega
    | negSucc n => have := Nat.mod_le (m + 1) (n + 1); simp only [Int.tmod, Int.negSucc_eq, Int.ofNat_eq_natCast, Nat.succ_eq_add_one]; omega

theorem fdiv_bounds (a : Int) (k : Nat) : (0 ≤ a → 0 ≤ a.fdiv (k + 1 : Nat) ∧ a.fdiv (k + 1 : Nat) ≤ a) ∧
    (a < 0 → a ≤ a.fdiv (k + 1 : Nat) ∧ a.fdiv (k + 1 : Nat) < 0) := by
  cases a with
  | ofNat m =>
    have := Nat.div_le_self m (k + 1)
    cases m with
    | zero => simp [Int.fdiv]
    | succ m =>
      simp only [Int.fdiv, Int.ofNat_eq_natCast, Nat.succ_eq_add_one]
      have := Int.ediv_nonneg (a := ((m + 1 : Nat) : Int)) (b := ((k + 1 : Nat) : Int)) (by omega) (by omega)
      have := Int.ediv_le_self (((k + 1 : Nat) : Int)) (a := ((m + 1 : Nat) : Int)) (by omega)
      omega
  | negSucc m =>
    simp only [Int.fdiv, Int.negSucc_eq, Nat.succ_eq_add_one]
    have := Int.ediv_nonneg (a := (m : Int)) (b := ((k + 1 : Nat) : Int)) (by omega) (by omega)
    have := Int.ediv_le_self (((k + 1 : Nat) : Int)) (a := (m : Int)) (by omega)
    omega

theorem one_fits (t : IntTy) (h : 2 ≤ t.bits) : t.fits 1 = true := by
  rw [fits_iff]; unfold min max
  have h1 : (2 : Int) ≤ 2 ^ (t.bits - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (t.bits - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  have h2 : (2 : Int) ≤ 2 ^ t.bits := by
    have : 2 ^ 1 ≤ 2 ^ t.bits := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  cases t.signed <;> simp <;> omega

/-- Every result of `arith` on operands of a type of at least two bits is a value of the type. -/
theorem arith_fits (t : IntTy) (h : 2 ≤ t.bits) (op : BinOp) (a b r : Int)
    (ha : t.fits a = true) (hr : t.arith op a b = .ok r) : t.fits r = true := by
  have h0 : 0 < t.bits := by omega
  have hz := zero_fits t
  have h1 := one_fits t h
  have ha' := (fits_iff t a).mp ha
  cases op with
  | add o | sub o | mul o =>
    cases o <;> simp only [arith] at hr
    all_goals first
      | exact checked_fits t _ _ hr
      | (cases hr; exact wrap_fits t h0 _)
  | div o =>
    cases o <;> simp only [arith] at hr <;> split at hr <;> try cases hr
    · exact checked_fits t _ _ hr
    · exact wrap_fits t h0 _
  | rem =>
    simp only [arith] at hr
    split at hr
    · cases hr
    · cases hr
      rw [fits_iff] at hz ⊢
      have := tmod_bounds a b
      by_cases hn : 0 ≤ a
      · have := this.1 hn; omega
      · have := this.2 (by omega); omega
  | pow o =>
    cases o
    · simp only [arith, pow] at hr
      split at hr; · cases hr
      split at hr; · cases hr; split <;> assumption
      split at hr; · cases hr; assumption
      split at hr
      · cases hr; split; · assumption
        · subst_vars; exact ha
      split at hr; · cases hr
      exact checked_fits t _ _ hr
    · simp only [arith] at hr; cases hr; exact ofPattern_fits t h0 _
  | shl =>
    simp only [arith, shl] at hr; cases hr
    split
    · exact hz
    · exact wrap_fits t h0 _
  | shr =>
    simp only [arith, shr] at hr; cases hr
    rw [fits_iff] at hz ⊢
    split
    · split
      · rename_i hneg
        -- A negative operand is of a signed type, which has `-1`.
        have hm : t.min ≤ -1 := by unfold min at ha' ⊢; split at ha' <;> simp_all <;> omega
        omega
      · exact hz
    · obtain ⟨k, hk⟩ : ∃ k, 2 ^ t.pattern b = k + 1 := ⟨2 ^ t.pattern b - 1, by
        have := Nat.two_pow_pos (t.pattern b); omega⟩
      have hcast : ((2 : Int) ^ t.pattern b) = ((k + 1 : Nat) : Int) := by rw [← hk]; push_cast; rfl
      rw [hcast]
      have := fdiv_bounds a k
      by_cases hn : 0 ≤ a
      · have := this.1 hn; omega
      · have := this.2 (by omega); omega
  | bitAnd | bitOr | bitXor => simp only [arith, bitwise] at hr; cases hr; exact ofPattern_fits t h0 _
  | comp c => simp only [arith] at hr; cases hr; split <;> assumption

theorem neg_fits (t : IntTy) (h : 0 < t.bits) (o : Overflow) (a r : Int)
    (hr : t.neg o a = .ok r) : t.fits r = true := by
  cases o <;> simp only [neg] at hr
  · exact checked_fits t _ _ hr
  · cases hr; exact wrap_fits t h _

theorem bitNot_fits (t : IntTy) (h : 0 < t.bits) (a : Int) : t.fits (t.bitNot a) = true :=
  wrap_fits t h _

theorem min_le_max (t : IntTy) : t.min ≤ t.max := by
  unfold min max
  have h1 : (1 : Int) ≤ 2 ^ t.bits := by exact_mod_cast Nat.one_le_two_pow
  have h2 : (1 : Int) ≤ 2 ^ (t.bits - 1) := by exact_mod_cast Nat.one_le_two_pow
  cases t.signed <;> simp <;> omega

theorem clamp_fits (t : IntTy) (n : Int) : t.fits (t.clamp n) = true := by
  rw [fits_iff]
  have := min_le_max t
  unfold clamp
  split
  · omega
  · split <;> omega

theorem saturating_fits (t : IntTy) (op : SaturatingOp) (a b : Int) :
    t.fits (t.saturating op a b) = true := by
  cases op <;> exact clamp_fits t _

end Fe.Sem.IntTy
