import FeSpecProofs.Programs.Enums
import Fe.Sem.Lemmas.Tactic

/-!
# `enums`: a call returning an enum, a match, and a mutable payload

`tests/fixtures/enums.fe`; the golden model is `golden/enums.lean`.

* `area_spec`: `Area { width, height }` calls `shape(width, height)` and matches on the `Shape` it
  returns; on any host it returns `Shallow.area`.
* `grow_spec`: `Grow { side }` writes `Square(side)` into a local slot, increments the payload
  through `if let Shape::Square(mut inner) = current`, and returns it: `Shallow.grow`.
-/

namespace Fe.Proofs.Enums

open Fe.IR Fe.Sem Fe.Host

variable {ρ σ : Type}

namespace Shallow

/-- `enums::Shape`. -/
inductive Shape where
  | empty
  | square (side : Int)
  | rect (width height : Int)

/-- `enums::shape`. -/
def shape (w h : Int) : Shape := if w = 0 then .empty else if w = h then .square w else .rect w h

/-- A checked `u256` result. -/
def u256 (n : Int) : Fe.M ρ σ Int := if 0 ≤ n ∧ n ≤ 2 ^ 256 - 1 then pure n else Fe.M.panic 0x11

/-- `Area`: the golden `recv_Area`'s `checkedMul` on the shape's fields. -/
def area (w h : Int) : Fe.M ρ σ Int :=
  match shape w h with
  | .empty => pure 0
  | .square side => u256 (side * side)
  | .rect w h => u256 (w * h)

/-- `Grow`: `current` is `Square(side)`, so the arm returns `side + 1` (golden `recv_Grow`:
    `checkedAdd current.Square_0 1`, then `current.Square_0`). -/
def grow (side : Int) : Fe.M ρ σ Int := u256 (side + 1)

end Shallow

open Shallow

set_option maxHeartbeats 4000000 in
/-- `Area { width, height }`, through its call of `enums::shape`. -/
theorem area_spec (host : Host ρ σ) (w h : Int) (s : InterpState) :
    (callFunc enums host enums.fn.«enums::Enums::recv<enums::EnumsMsg::Area>».id #[.int w, .int h]).result s = (fun x => .ok (Value.int x)) <$> area w h := by
  fe_simp [InterpM.result, callFunc]
  by_cases hw : w = 0
  · fe_run [hw]
    simp [area, shape, Except.map]
  · by_cases hwh : w = h
    · subst hwh
      by_cases hm : 0 ≤ w * w ∧ w * w ≤ 2 ^ 256 - 1
      · have hm' := hm
        simp only [Int.reducePow, Int.reduceSub] at hm'
        fe_run [hw, hm']
        simp only [area, shape, u256, ite_of_neg hw, ite_true, ite_of_pos hm, map_pure, Except.map]
      · have hm' := hm
        simp only [Int.reducePow, Int.reduceSub] at hm'
        fe_run [hw, hm']
        simp only [area, shape, u256, ite_of_neg hw, ite_true, ite_of_neg hm, Fe.M.map_panic]
    · by_cases hm : 0 ≤ w * h ∧ w * h ≤ 2 ^ 256 - 1
      · have hm' := hm
        simp only [Int.reducePow, Int.reduceSub] at hm'
        fe_run [hw, hwh, hm']
        simp only [area, shape, u256, ite_of_neg hw, ite_of_neg hwh, ite_of_pos hm, map_pure, Except.map]
      · have hm' := hm
        simp only [Int.reducePow, Int.reduceSub] at hm'
        fe_run [hw, hwh, hm']
        simp only [area, shape, u256, ite_of_neg hw, ite_of_neg hwh, ite_of_neg hm, Fe.M.map_panic]

set_option maxHeartbeats 4000000 in
/-- `Grow { side }`: `current` is a local slot (a cell), `mut inner` a borrow of
    its payload, which the increment writes through. -/
theorem grow_spec (host : Host ρ σ) (side : Int) (s : InterpState) :
    (callFunc enums host enums.fn.«enums::Enums::recv<enums::EnumsMsg::Grow>».id #[.int side]).result s = (fun x => .ok (Value.int x)) <$> grow side := by
  fe_simp [InterpM.result, callFunc]
  by_cases hm : 0 ≤ side + 1 ∧ side + 1 ≤ 2 ^ 256 - 1
  · have hm' := hm
    simp only [Int.reducePow, Int.reduceSub] at hm'
    fe_run [hm']
    simp only [grow, u256, ite_of_pos hm, map_pure, Except.map]
  · have hm' := hm
    simp only [Int.reducePow, Int.reduceSub] at hm'
    fe_run [hm']
    simp only [grow, u256, ite_of_neg hm, Fe.M.map_panic]

end Fe.Proofs.Enums
