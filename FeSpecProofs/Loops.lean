import FeSpecProofs.Programs.Loops
import Fe.Sem.Lemmas.Tactic

/-!
# `loops`: a `while` loop over local slots

`tests/fixtures/loops.fe`:

```
Triangle { n } -> u256 {
    var total: u256 = 0
    var i: u256 = 0
    while i < n {
        i += 1
        total += i
    }
    total
}
```

The golden model (`golden/loops.lean`, `recv_Triangle`) is a `partial_fixpoint` loop with
`checkedAdd`.  `Shallow.triLoop` is that loop over `Int`.  The correspondence is an equality, not
partial correctness: the loop always terminates (each iteration that does not panic increments
`i` towards `n`), so `loop_spec` is by induction on `(n - i).toNat`, using the unfolding equation
of `run` on one side and of `triLoop` on the other; neither fixpoint induction principle is
needed.  `fe_run_to 1` runs one iteration of the loop body, to the loop head again.

`collatz_spec`: `Collatz { start, limit }`, a `loop` with a `break`, a call of `loops::step` and
a match on the `Option` it returns, for `u256` arguments: by induction on `limit - steps`.
-/

namespace Fe.Proofs.Loops

open Fe.IR Fe.Sem Fe.Host

variable {ρ σ : Type}

/-- A checked `u256` result. -/
def u256 (n : Int) : Fe.M ρ σ Int := if 0 ≤ n ∧ n ≤ 2 ^ 256 - 1 then pure n else Fe.M.panic 0x11

/-- The `while i < n { i += 1; total += i }` loop from `i` and `total`: the final `total` and
    `i`.  The golden `recv_Triangle`'s `loop`, over `Int`, with its `partial_fixpoint`. -/
def triLoop (n i total : Int) : Fe.M ρ σ (Int × Int) :=
  if i < n then do
    let i ← u256 (i + 1)
    let total ← u256 (total + i)
    triLoop n i total
  else pure (total, i)
partial_fixpoint

/-- The arm's frame at the loop head (block 1), with the local slots `total` and `i` the cells
    `c` and `c + 1`. -/
def headFrame (c : Nat) (env : Array (Option Value)) : Frame where
  func := loops.fn.«loops::Loops::recv<loops::LoopsMsg::Triangle>».id
  body := loops.fn.«loops::Loops::recv<loops::LoopsMsg::Triangle>».body
  block := 1
  stmt := 0
  env := env
  roots := #[some (Ref.cell c []), some (Ref.cell (c + 1) [])]
  borrows := #[]
  pending := none
  sessions := #[]

def head (c : Nat) (env : Array (Option Value)) : Machine := { frames := [headFrame c env] }

set_option maxHeartbeats 4000000 in
/-- The loop, from its head, for any SSA environment that holds `n` as `v0`: by induction on the
    iterations left, `n - i`.  The cells after the run hold the final `total` and `i`. -/
theorem loop_spec (host : Host ρ σ) (n : Int) (base : Array (Option Value)) (tys : Array TypeId)
    (k : Nat) :
    ∀ (i total : Int) (env : Array (Option Value)), (n - i).toNat = k → env.size = 20 →
      env[0]? = some (some (.int n)) →
      ((run loops host (head base.size env)).run
          ⟨(base.push (some (.int total))).push (some (.int i)), tys⟩).run =
        (fun p : Int × Int => Except.ok (Value.int p.1,
          ({ cells := (base.push (some (.int p.1))).push (some (.int p.2)), tys } : InterpState))) <$>
          triLoop n i total := by
  induction k with
  | zero =>
    intro i total env hk henv h0
    have hlt : ¬ i < n := by omega
    rw [triLoop.eq_1]
    simp only [head, headFrame]
    fe_run [henv, h0, hlt]
    simp only [map_pure]
  | succ k ih =>
    intro i total env hk henv h0
    have hlt : i < n := by omega
    rw [triLoop.eq_1]
    simp only [head, headFrame, ite_of_pos hlt]
    by_cases h1 : 0 ≤ i + 1 ∧ i + 1 ≤ 2 ^ 256 - 1
    · by_cases h2 : 0 ≤ total + (i + 1) ∧ total + (i + 1) ≤ 2 ^ 256 - 1
      · have h1' := h1
        have h2' := h2
        simp only [Int.reducePow, Int.reduceSub] at h1' h2'
        fe_run_to 1 [henv, h0, hlt, h1', h2']
        simp only [u256, ite_of_pos h1, ite_of_pos h2, pure_bind]
        exact ih (i + 1) (total + (i + 1)) _ (by omega) (by simp [henv]) (by simp [h0])
      · have h1' := h1
        have h2' := h2
        simp only [Int.reducePow, Int.reduceSub] at h1' h2'
        fe_run [henv, h0, hlt, h1', h2']
        simp only [u256, ite_of_pos h1, ite_of_neg h2, pure_bind, Fe.M.panic_bind, Fe.M.map_panic]
    · have h1' := h1
      simp only [Int.reducePow, Int.reduceSub] at h1'
      fe_run [henv, h0, hlt, h1']
      simp only [u256, ite_of_neg h1, Fe.M.panic_bind, Fe.M.map_panic]

set_option maxHeartbeats 4000000 in
/-- `Triangle { n }` on any host: `triLoop n 0 0`'s total. -/
theorem triangle_spec (host : Host ρ σ) (n : Int) (s : InterpState) :
    (callFunc loops host loops.fn.«loops::Loops::recv<loops::LoopsMsg::Triangle>».id #[.int n]).result s = (fun p : Int × Int => .ok (Value.int p.1)) <$> triLoop n 0 0 := by
  fe_simp [InterpM.result, callFunc]
  fe_run_to 1
  have hl := fun tys => loop_spec host n s.cells tys _ 0 0
    ((((((Array.replicate 20 none).setIfInBounds 0 (some (Value.int n))).setIfInBounds 1 (some (Value.int 0))).setIfInBounds 2 (some (Value.int 0))).setIfInBounds 3 (some (Value.int 0))).setIfInBounds 4 (some (Value.int 0)))
    rfl (by simp) (by simp)
  simp only [head, headFrame] at hl
  rw [hl]
  simp only [Functor.map_map, Except.map]

/-- `loops::step`: `None` at 1, else the next Collatz value, with checked `3 * v + 1`. -/
def stepF (v : Int) : Fe.M ρ σ (Option Int) :=
  if v = 1 then pure none
  else if v % 2 = 0 then pure (some (v / 2))
  else do
    let t ← u256 (3 * v)
    let t ← u256 (t + 1)
    pure (some t)

/-- The `loop` of `Collatz { start, limit }` from `value` and `steps`: the arm's result and the
    final `value` and `steps` (golden `recv_Collatz`'s `loop`). -/
def collatzLoop (limit value steps : Int) : Fe.M ρ σ (Int × Int × Int) :=
  if steps = limit then pure (limit, value, steps)
  else do
    match ← stepF value with
    | some next => do
      let steps ← u256 (steps + 1)
      collatzLoop limit next steps
    | none => pure (steps, value, steps)
partial_fixpoint

/-- `Collatz`'s frame at the loop head (block 1). -/
def colHead (c : Nat) (env : Array (Option Value)) : Frame where
  func := loops.fn.«loops::Loops::recv<loops::LoopsMsg::Collatz>».id
  body := loops.fn.«loops::Loops::recv<loops::LoopsMsg::Collatz>».body
  block := 1
  stmt := 0
  env := env
  roots := #[some (Ref.cell c []), some (Ref.cell (c + 1) [])]
  borrows := #[]
  pending := none
  sessions := #[]

/-- The largest `u256`. -/
abbrev wmax : Int := 2 ^ 256 - 1

set_option maxHeartbeats 8000000 in
/-- The loop from its head, for a `value` and `steps ≤ limit` in range: by induction on
    `limit - steps`.  An iteration calls `loops::step` and matches on the `Option` it returns. -/
theorem collatz_loop (host : Host ρ σ) (limit : Int) (hl : limit ≤ wmax) (base : Array (Option Value))
    (tys : Array TypeId) (k : Nat) : ∀ (value steps : Int) (env : Array (Option Value)), (limit - steps).toNat = k →
      0 ≤ steps → steps ≤ limit → 0 ≤ value → value ≤ wmax → env.size = 24 →
      env[1]? = some (some (.int limit)) →
      ((run loops host ⟨[colHead base.size env]⟩).run
          ⟨(base.push (some (.int value))).push (some (.int steps)), tys⟩).run =
        (fun p : Int × Int × Int => Except.ok (Value.int p.1,
          ({ cells := (base.push (some (.int p.2.1))).push (some (.int p.2.2)), tys } :
            InterpState))) <$>
          collatzLoop limit value steps := by
  induction k with
  | zero =>
    intro value steps env hk hs0 hsl hv0 hvm henv h1
    have heq : steps = limit := by omega
    subst heq
    rw [collatzLoop.eq_1]
    simp only [colHead, ite_true]
    fe_run [henv, h1]
    simp only [map_pure]
  | succ k ih =>
    intro value steps env hk hs0 hsl hv0 hvm henv h1
    have hne : ¬ steps = limit := by omega
    have hs1 : 0 ≤ steps + 1 ∧ steps + 1 ≤ 2 ^ 256 - 1 := by simp only [wmax] at hl; omega
    have hs1' := hs1
    simp only [Int.reducePow, Int.reduceSub] at hs1'
    rw [collatzLoop.eq_1]
    simp only [colHead, ite_of_neg hne, stepF]
    by_cases hv1 : value = 1
    · fe_run [henv, h1, hne, hv1]
      simp only [map_pure]
    · by_cases hev : value % 2 = 0
      · have hd : 0 ≤ value / 2 ∧ value / 2 ≤ 2 ^ 256 - 1 := by simp only [wmax] at hvm; omega
        have hd' := hd
        simp only [Int.reducePow, Int.reduceSub] at hd'
        fe_run_to 1 [henv, h1, hne, hv1, Int.tmod_eq_emod_of_nonneg hv0, hev,
          Int.tdiv_eq_ediv_of_nonneg hv0, hd', hs1']
        simp only [pure_bind, u256, ite_of_pos hs1]
        exact ih (value / 2) (steps + 1) _ (by omega) (by omega) (by omega) hd.1
          (by simp only [wmax]; omega) (by simp [henv]) (by simp [h1])
      · have hodd : value % 2 = 1 := by omega
        by_cases h3 : 0 ≤ 3 * value ∧ 3 * value ≤ 2 ^ 256 - 1
        · have h3' := h3
          simp only [Int.reducePow, Int.reduceSub] at h3'
          by_cases h4 : 0 ≤ 3 * value + 1 ∧ 3 * value + 1 ≤ 2 ^ 256 - 1
          · have h4' := h4
            simp only [Int.reducePow, Int.reduceSub] at h4'
            fe_run_to 1 [henv, h1, hne, hv1, Int.tmod_eq_emod_of_nonneg hv0, hodd, h3', h4', hs1']
            simp only [pure_bind, u256, ite_of_pos h3,
              ite_of_pos h4, ite_of_pos hs1]
            exact ih (3 * value + 1) (steps + 1) _ (by omega) (by omega) (by omega) h4.1
              (by simp only [wmax]; omega) (by simp [henv]) (by simp [h1])
          · have h4' := h4
            simp only [Int.reducePow, Int.reduceSub] at h4'
            fe_run [henv, h1, hne, hv1, Int.tmod_eq_emod_of_nonneg hv0, hodd, h3', h4']
            simp only [pure_bind, u256, ite_of_pos h3,
              ite_of_neg h4, Fe.M.panic_bind, Fe.M.map_panic]
        · have h3' := h3
          simp only [Int.reducePow, Int.reduceSub] at h3'
          fe_run [henv, h1, hne, hv1, Int.tmod_eq_emod_of_nonneg hv0, hodd, h3']
          simp only [u256, ite_of_neg h3,
            Fe.M.panic_bind, Fe.M.map_panic]

set_option maxHeartbeats 4000000 in
/-- `Collatz { start, limit }` on any host, for `u256` arguments. -/
theorem collatz_spec (host : Host ρ σ) (start limit : Int) (hst : 0 ≤ start ∧ start ≤ wmax)
    (hlim : 0 ≤ limit ∧ limit ≤ wmax) (s : InterpState) :
    (callFunc loops host loops.fn.«loops::Loops::recv<loops::LoopsMsg::Collatz>».id #[.int start, .int limit]).result s =
      (fun p : Int × Int × Int => .ok (Value.int p.1)) <$> collatzLoop limit start 0 := by
  fe_simp [InterpM.result, callFunc]
  fe_run_to 1
  have hl := fun tys => collatz_loop host limit hlim.2 s.cells tys _ start 0
    ((((((Array.replicate 24 none).setIfInBounds 0 (some (Value.int start))).setIfInBounds 1 (some (Value.int limit))).setIfInBounds 2 (some (Value.int start))).setIfInBounds 3 (some (Value.int 0))).setIfInBounds 4 (some (Value.int 0)))
    rfl (Int.le_refl 0) hlim.1 hst.1 hst.2 (by simp) (by simp)
  simp only [colHead] at hl
  rw [hl]
  simp only [Functor.map_map, Except.map]

end Fe.Proofs.Loops
