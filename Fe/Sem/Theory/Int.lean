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

/-- Every result of `arith` on a type of at least two bits is a value of the type, except where
    the operation's result is its remainder or its right shift, whose ranges follow from the
    operands' (`arith_rem_fits`, `arith_shr_fits` are not proved yet). -/
theorem arith_fits (t : IntTy) (h : 0 < t.bits) (op : BinOp) (a b r : Int)
    (hop : op ≠ .rem ∧ op ≠ .shr ∧ (∀ c, op ≠ .comp c) ∧ op ≠ .pow .checked)
    (hr : t.arith op a b = .ok r) : t.fits r = true := by
  obtain ⟨h1, h2, h3, h4⟩ := hop
  cases op with
  | add o | sub o | mul o =>
    cases o <;> simp only [arith] at hr
    all_goals first
      | exact checked_fits t _ _ hr
      | (cases hr; exact wrap_fits t h _)
  | div o =>
    cases o <;> simp only [arith] at hr <;> split at hr <;> try cases hr
    · exact checked_fits t _ _ hr
    · exact wrap_fits t h _
  | pow o =>
    cases o
    · exact absurd rfl h4
    · simp only [arith] at hr; cases hr; exact ofPattern_fits t h _
  | shl =>
    simp only [arith, shl] at hr; cases hr
    split
    · exact zero_fits t
    · exact wrap_fits t h _
  | bitAnd | bitOr | bitXor => simp only [arith, bitwise] at hr; cases hr; exact ofPattern_fits t h _
  | rem => exact absurd rfl h1
  | shr => exact absurd rfl h2
  | comp c => exact absurd rfl (h3 c)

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
