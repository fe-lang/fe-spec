import Fe.Sem.Layout
import Fe.Sem.Theory.Int

/-!
# Codec round-trips, at the word

What `storeState` and `storeBytes` write of a scalar, `loadState` and `loadBytes` read back as the
scalar; a lane store leaves the slot's other bytes as they were.
-/

namespace Fe.Sem

namespace IntTy

/-- The pattern of `n` in `[-M, M)` modulo `M`, as a number. -/
theorem pattern_of_bounds (n : Int) (M : Nat) (lo : -(M : Int) ≤ n) (hi : n < M) :
    ((((n % (M : Int)).toNat % M : Nat)) : Int) = if n < 0 then n + M else n := by
  have hr : n % (M : Int) = if n < 0 then n + M else n := by
    split
    · rw [← Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
    · exact Int.emod_eq_of_lt (by omega) hi
  rw [hr]
  split <;> rename_i hn
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem two_pow_cast (k : Nat) : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by simp

/-- A value's bit pattern is the value again. -/
theorem ofPattern_pattern (t : IntTy) (hb : 0 < t.bits) (n : Int) (h : t.fits n = true) :
    t.ofPattern (t.pattern n) = n := by
  rw [fits_iff] at h
  unfold ofPattern pattern
  unfold min max at h
  rw [two_pow_cast, two_pow_cast] at h
  have hM : 0 < 2 ^ t.bits := Nat.two_pow_pos _
  cases hs : t.signed
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at h ⊢
    have := pattern_of_bounds n (2 ^ t.bits) (by omega) (by omega)
    simpa [show ¬ n < 0 by omega] using this
  · simp only [hs, ↓reduceIte, Bool.true_and] at h ⊢
    have h2 : 2 ^ t.bits = 2 * 2 ^ (t.bits - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have := pattern_of_bounds n (2 ^ t.bits) (by omega) (by omega)
    generalize (n % ((2 ^ t.bits : Nat) : Int)).toNat % 2 ^ t.bits = q at this ⊢
    rw [h2] at this ⊢
    generalize 2 ^ (t.bits - 1) = B at this h ⊢
    simp only [decide_eq_true_eq, ge_iff_le]
    split <;> split at this <;> omega

theorem pattern_lt (t : IntTy) (n : Int) : t.pattern n < 2 ^ t.bits := by
  unfold pattern
  have hM : (0 : Int) < ((2 ^ t.bits : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos _
  have := Int.emod_lt_of_pos n hM
  have := Int.emod_nonneg n (by omega : ((2 ^ t.bits : Nat) : Int) ≠ 0)
  omega

/-- A value of a type is a value of a type as wide or wider with its signedness. -/
theorem fits_widen (t u : IntTy) (hs : u.signed = t.signed) (hb : t.bits ≤ u.bits) (hpos : 0 < t.bits)
    (n : Int) (h : t.fits n = true) : u.fits n = true := by
  rw [fits_iff] at h ⊢
  unfold min max at h ⊢
  rw [hs]
  have h1 : (2 : Int) ^ (t.bits - 1) ≤ 2 ^ (u.bits - 1) := by
    rw [two_pow_cast, two_pow_cast]; exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : (2 : Int) ^ t.bits ≤ 2 ^ u.bits := by
    rw [two_pow_cast, two_pow_cast]; exact_mod_cast Nat.pow_le_pow_right (by decide) hb
  generalize (2 : Int) ^ (t.bits - 1) = a at *
  generalize (2 : Int) ^ (u.bits - 1) = b at *
  generalize (2 : Int) ^ t.bits = c at *
  generalize (2 : Int) ^ u.bits = d at *
  cases hs' : t.signed <;> simp [hs'] at h ⊢ <;> omega

end IntTy

namespace Lane

/-- The lane holds what was put in it. -/
theorem get_put (l : Lane) (w bits : Nat) (h : bits < 2 ^ (8 * l.width)) :
    l.get (l.put w bits) = bits := by
  unfold put; unfold get
  generalize hP : 2 ^ (8 * l.offset) = P
  generalize hW : 2 ^ (8 * l.width) = W at h
  have hP0 : 0 < P := hP ▸ Nat.two_pow_pos _
  have hw := Nat.mod_add_div w P
  have hq := Nat.mod_add_div (w / P) W
  generalize w / P / W = hi at hq
  generalize w / P % W = g at hq ⊢
  generalize hlo : w % P = lo at hw
  have hlo' : lo < P := hlo ▸ Nat.mod_lt _ hP0
  rw [← hq] at hw
  subst hw
  have e : lo + P * (g + W * hi) - g * P + bits * P = lo + P * (W * hi + bits) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm g P, Nat.mul_comm bits P]
    generalize P * g = x; generalize P * (W * hi) = y; generalize P * bits = z; omega
  rw [e, Nat.add_mul_div_left _ _ hP0, Nat.div_eq_of_lt hlo', Nat.zero_add,
    Nat.mul_add_mod, Nat.mod_eq_of_lt h]

/-- A lane store leaves the bytes below the lane as they were. -/
theorem put_low (l : Lane) (w bits : Nat) :
    l.put w bits % 2 ^ (8 * l.offset) = w % 2 ^ (8 * l.offset) := by
  unfold put; unfold get
  generalize hP : 2 ^ (8 * l.offset) = P
  generalize 2 ^ (8 * l.width) = W
  have hP0 : 0 < P := hP ▸ Nat.two_pow_pos _
  have hw := Nat.mod_add_div w P
  have hq := Nat.mod_add_div (w / P) W
  generalize w / P / W = hi at hq
  generalize w / P % W = g at hq ⊢
  generalize hlo : w % P = lo at hw
  rw [← hq] at hw
  subst hw
  have e : lo + P * (g + W * hi) - g * P + bits * P = lo + P * (W * hi + bits) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm g P, Nat.mul_comm bits P]
    generalize P * g = x; generalize P * (W * hi) = y; generalize P * bits = z; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlo ▸ Nat.mod_lt _ hP0)]

/-- A lane store leaves the bytes above the lane as they were. -/
theorem put_high (l : Lane) (w bits : Nat) (h : bits < 2 ^ (8 * l.width)) :
    l.put w bits / 2 ^ (8 * l.offset) / 2 ^ (8 * l.width) =
      w / 2 ^ (8 * l.offset) / 2 ^ (8 * l.width) := by
  unfold put; unfold get
  generalize hP : 2 ^ (8 * l.offset) = P
  generalize hW : 2 ^ (8 * l.width) = W at h
  have hP0 : 0 < P := hP ▸ Nat.two_pow_pos _
  have hW0 : 0 < W := hW ▸ Nat.two_pow_pos _
  have hw := Nat.mod_add_div w P
  have hq := Nat.mod_add_div (w / P) W
  generalize hhi : w / P / W = hi at hq ⊢
  generalize w / P % W = g at hq ⊢
  generalize hlo : w % P = lo at hw
  have hlo' : lo < P := hlo ▸ Nat.mod_lt _ hP0
  rw [← hq] at hw
  subst hw
  have e : lo + P * (g + W * hi) - g * P + bits * P = lo + P * (W * hi + bits) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm g P, Nat.mul_comm bits P]
    generalize P * g = x; generalize P * (W * hi) = y; generalize P * bits = z; omega
  rw [e, Nat.add_mul_div_left _ _ hP0, Nat.div_eq_of_lt hlo', Nat.zero_add,
    Nat.add_comm, Nat.add_mul_div_left _ _ hW0, Nat.div_eq_of_lt h, Nat.zero_add]

/-- An unshared lane's store, the bits at the lane's offset, holds the bits. -/
theorem get_shift (l : Lane) (bits : Nat) (h : bits < 2 ^ (8 * l.width)) :
    l.get (bits * 2 ^ (8 * l.offset)) = bits := by
  unfold get
  rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mod_eq_of_lt h]

/-- What `pack` makes of a value of type `t`, the lane gives back as the value. -/
theorem ofPattern_pack (l : Lane) (t : IntTy) (hw : 0 < l.width) (hb : 0 < t.bits) (n : Int)
    (hn : t.fits n = true) (bits : Nat) (h : l.pack t n = .ok bits) :
    (l.intTy t).ofPattern bits = n ∧ bits < 2 ^ (8 * l.width) := by
  unfold pack at h
  have hlt : (l.intTy t).pattern n < 2 ^ (8 * l.width) := IntTy.pattern_lt _ _
  by_cases hc : 8 * l.width < t.bits ∧ (l.intTy t).ofPattern ((l.intTy t).pattern n) ≠ n
  · simp [hc.1, hc.2, throw, throwThe, MonadExceptOf.throw] at h
  · have hb' : bits = (l.intTy t).pattern n := by
      by_cases h8 : 8 * l.width < t.bits
      · simp only [h8, decide_true, Bool.true_and, bne_iff_ne, ne_eq] at h
        split at h
        · cases h
        · simp [pure, Except.pure] at h; exact h.symm
      · simp [h8, pure, Except.pure] at h; exact h.symm
    subst hb'
    refine ⟨?_, hlt⟩
    by_cases h8 : 8 * l.width < t.bits
    · exact Classical.not_not.mp (fun hne => hc ⟨h8, hne⟩)
    · exact IntTy.ofPattern_pattern _ (by unfold intTy; simp; omega) _
        (IntTy.fits_widen t (l.intTy t) rfl (by unfold intTy; simp; omega) hb n hn)

end Lane

theorem foldl_natBytes (n : Nat) : ∀ (k acc : Nat),
    ((List.range k).reverse.map (fun i => UInt8.ofNat (n / 256 ^ i % 256))).foldl
      (fun acc (b : UInt8) => acc * 256 + b.toNat) acc = acc * 256 ^ k + n % 256 ^ k
  | 0, acc => by simp [Nat.mod_one]
  | k + 1, acc => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.foldl_cons, foldl_natBytes n k, Nat.mod_pow_succ]
    have hb : (UInt8.ofNat (n / 256 ^ k % 256)).toNat = n / 256 ^ k % 256 := by
      simp only [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    rw [hb, Nat.pow_succ]
    generalize n / 256 ^ k % 256 = d
    generalize 256 ^ k = B
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256 B, Nat.mul_comm d B]
    omega

/-- The bytes `storeBytes` writes of a number are the number again, modulo their range. -/
theorem bytesNat_natBytes (n len : Nat) : bytesNat (natBytes n len) = n % 256 ^ len := by
  unfold bytesNat natBytes
  rw [List.foldl_toArray, foldl_natBytes]; simp

/-- An integer stored in `size` bytes of memory, calldata or code and read back. -/
theorem ofPattern_bytes (t : IntTy) (hb : 0 < t.bits) (size : Nat) (hs : t.bits ≤ 8 * size)
    (n : Int) (hn : t.fits n = true) :
    t.ofPattern (bytesNat (natBytes (t.pattern n) size)) = n := by
  rw [bytesNat_natBytes]
  have h256 : 256 ^ size = 2 ^ (8 * size) := by rw [Nat.pow_mul]
  have hlt := IntTy.pattern_lt t n
  have hle : 2 ^ t.bits ≤ 2 ^ (8 * size) := Nat.pow_le_pow_right (by decide) hs
  rw [h256, Nat.mod_eq_of_lt (by omega)]
  exact IntTy.ofPattern_pattern t hb n hn


end Fe.Sem
