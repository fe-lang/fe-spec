import Fe.Sem.Lemmas.Attr

/-!
# Normalizing word arithmetic

The ABI code converts a word between `usize`, `u64` and `i256` (`downcast_saturate`,
`sign_extend`, `from_word`): the interpreter's results are nests of `%`, casts, `toNat` and masks
of a host word.  These `fe_sem` lemmas reduce them to `n % 2 ^ k` for the moduli the EVM uses,
with the numerals as `simp`'s simprocs leave them.
-/

namespace Fe.Sem

/-- A cast numeral modulus moves inside the cast. -/
@[fe_sem] theorem natCast_emod_numeral (a m : Nat) :
    ((a : Int) % (no_index (OfNat.ofNat m) : Int)) = ((a % OfNat.ofNat m : Nat) : Int) := rfl

@[fe_sem] theorem toNat_natCast' (a : Nat) : ((a : Int)).toNat = a := Int.toNat_natCast a

/-- The `u64` mask. -/
@[fe_sem] theorem and_mask64 (n : Nat) :
    n &&& 18446744073709551615 = n % 18446744073709551616 := by
  rw [show (18446744073709551615 : Nat) = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

@[fe_sem] theorem mod64_mod256 (n : Nat) :
    n % 18446744073709551616 %
      115792089237316195423570985008687907853269984665640564039457584007913129639936 =
      n % 18446744073709551616 := by omega

@[fe_sem] theorem mod256_mod64 (n : Nat) :
    n % 115792089237316195423570985008687907853269984665640564039457584007913129639936 %
      18446744073709551616 = n % 18446744073709551616 := by omega

@[fe_sem] theorem mod_mod_self (n m : Nat) : n % m % m = n % m := Nat.mod_mod n m

/-- A `toNat` of a residue is below the modulus. -/
@[fe_sem] theorem toNat_emod_mod256 (a : Int) :
    (a % 115792089237316195423570985008687907853269984665640564039457584007913129639936).toNat % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = (a % 115792089237316195423570985008687907853269984665640564039457584007913129639936).toNat := by omega

/-- `i256::from_word` of a small difference of a `u64` and a constant: the difference itself. -/
@[fe_sem] theorem i256_of_u64_sub (n c : Nat) (hc : c < 18446744073709551616) :
    (if ((((n % 18446744073709551616 : Nat) : Int) - (no_index (OfNat.ofNat c : Int))) % 115792089237316195423570985008687907853269984665640564039457584007913129639936).toNat ≥ 57896044618658097711785492504343953926634992332820282019728792003956564819968
      then (((((n % 18446744073709551616 : Nat) : Int) - (OfNat.ofNat c : Int)) % 115792089237316195423570985008687907853269984665640564039457584007913129639936).toNat : Int) - 115792089237316195423570985008687907853269984665640564039457584007913129639936
      else (((((n % 18446744073709551616 : Nat) : Int) - (OfNat.ofNat c : Int)) % 115792089237316195423570985008687907853269984665640564039457584007913129639936).toNat : Int)) =
      ((n % 18446744073709551616 : Nat) : Int) - (OfNat.ofNat c : Int) := by
  have : (OfNat.ofNat c : Int) = (c : Int) := rfl
  rw [this]
  have h := Nat.mod_lt n (show 0 < 18446744073709551616 by decide)
  split <;> omega

/-- `i256_of_u64_sub` at the selector size, 4, the one std subtracts. -/
@[fe_sem] theorem i256_of_u64_sub4 (n : Nat) :
    (if ((((n % 18446744073709551616 : Nat) : Int) - 4) % 115792089237316195423570985008687907853269984665640564039457584007913129639936).toNat ≥ 57896044618658097711785492504343953926634992332820282019728792003956564819968
      then (((((n % 18446744073709551616 : Nat) : Int) - 4) % 115792089237316195423570985008687907853269984665640564039457584007913129639936).toNat : Int) - 115792089237316195423570985008687907853269984665640564039457584007913129639936
      else (((((n % 18446744073709551616 : Nat) : Int) - 4) % 115792089237316195423570985008687907853269984665640564039457584007913129639936).toNat : Int)) =
      ((n % 18446744073709551616 : Nat) : Int) - 4 := by
  have h := Nat.mod_lt n (show 0 < 18446744073709551616 by decide)
  split <;> omega

end Fe.Sem

namespace Fe.Sem

/-- The head check of one argument word, as a bound on the calldata size. -/
@[fe_sem] theorem natCast_sub4_lt32 (n : Nat) : ((((n : Nat) : Int) - 4) < 32) = (n < 36) := by
  apply propext; omega

end Fe.Sem
