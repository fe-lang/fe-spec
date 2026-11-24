import Proofs.Programs.Ints
import Fe.Sem.Lemmas.Tactic

/-!
# `ints`: the `Narrow` arm

`tests/fixtures/ints.fe`:

```
Narrow { a, b } -> u8 {
    let sum = a + b
    let low = (sum >> 1) & 0x0f
    (sum - low) * 2 / b % 7
}
```

The exporter's golden model (`golden/ints.lean`, `recv_Narrow`) is the same computation on
`UInt256` with `IntTy.add/sub/mul (.u 8)`, `checkedDiv` and `checkedRem`.  `Shallow.narrow` states
it over `Int` with each check written out: a `u8` result out of range is `Panic(0x11)`, a zero
divisor `Panic(0x12)`; for values in `u8`'s range `>> 1` is `/ 2` and `& 0x0f` is `% 16`.

`narrow_spec`: on any host, from any interpreter state that is not fuel-bounded, the body of the
arm (function 1) on any `a` and a `u8` `b` returns what `Shallow.narrow` does.
-/

namespace Fe.Proofs.Ints

open Fe.IR Fe.Sem Fe.Host

variable {ρ σ : Type}

namespace Shallow

/-- A checked `u8` result. -/
def u8 (n : Int) : Fe.M ρ σ Int := if 0 ≤ n ∧ n ≤ 255 then pure n else Fe.M.panic 0x11

def narrow (a b : Int) : Fe.M ρ σ Int := do
  let sum ← u8 (a + b)
  let d ← u8 (sum - sum / 2 % 16)
  let m ← u8 (d * 2)
  if b = 0 then Fe.M.panic 0x12 else
  pure (m / b % 7)

end Shallow

open Shallow

example : ints.fn_1.name = "recv arm 0 of recv block 0 of contract `Ints`" := rfl

set_option maxHeartbeats 4000000 in
theorem narrow_spec (host : Host ρ σ) (a b : Int) (hb : 0 ≤ b ∧ b ≤ 255)
    (s : InterpState) (hs : s.fuel = none) :
    (callFunc ints host 1 #[.int a, .int b]).result s =
      (fun x => .ok (Value.int x)) <$> narrow a b := by
  simp [InterpM.result, -StateT.run_bind, go_bind, callFunc, enter, hs, Frame.applyFlags,
    Frame.define, materialize, typeInfo, Frame.valueTy, fe_prog]
  have hlow : ∀ x : Int, 0 ≤ x → x ≤ 255 →
      ((((x.fdiv 2 % 256).toNat &&& 15) % 256 : Nat) : Int) = x / 2 % 16 := by
    intro x h0 h1
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
    omega
  by_cases h1 : 0 ≤ a + b ∧ a + b ≤ 255
  · have h2 : 0 ≤ a + b - (a + b) / 2 % 16 ∧ a + b - (a + b) / 2 % 16 ≤ 255 := by omega
    by_cases h3 : 0 ≤ (a + b - (a + b) / 2 % 16) * 2 ∧ (a + b - (a + b) / 2 % 16) * 2 ≤ 255
    · by_cases hb0 : b = 0
      · subst hb0
        fe_run [h1, hlow (a + 0) h1.1 h1.2, h2, h3]
        simp only [narrow, u8, Fe.M.panic_eq_throw, Fe.M.map_throw, pure_bind, ite_of_pos h1,
          ite_of_pos h2, ite_of_pos h3, ite_true]
      · have hm := Int.tdiv_eq_ediv_of_nonneg (b := b) h3.1
        have h4 : 0 ≤ (a + b - (a + b) / 2 % 16) * 2 / b ∧ (a + b - (a + b) / 2 % 16) * 2 / b ≤ 255 :=
          ⟨Int.ediv_nonneg h3.1 hb.1, Int.le_trans (Int.ediv_le_self _ h3.1) h3.2⟩
        have hr := Int.tmod_eq_emod_of_nonneg (b := 7) h4.1
        fe_run [h1, hlow (a + b) h1.1 h1.2, h2, h3, hb0, hm, h4, hr]
        simp only [narrow, u8, pure_bind, ite_of_pos h1, ite_of_pos h2, ite_of_pos h3, ite_of_neg hb0, map_pure]
        rfl
    · fe_run [h1, hlow (a + b) h1.1 h1.2, h2, h3]
      simp only [narrow, u8, Fe.M.panic_eq_throw, Fe.M.throw_bind, Fe.M.map_throw, pure_bind, ite_of_pos h1, ite_of_pos h2, ite_of_neg h3]
  · fe_run [h1]
    simp only [narrow, u8, Fe.M.panic_eq_throw, Fe.M.throw_bind, Fe.M.map_throw, ite_of_neg h1]
