import FeSpecProofs.Programs.Ints
import FeSpecProofs.Programs.Loops
import FeSpecProofs.Programs.ScalarStore
import Fe.Sem.Bounded
import Fe.Host.Reference

/-!
# Concrete runs the kernel evaluates

`run` is a `partial_fixpoint`, so a concrete run is evaluated through `runBounded`, by
`decide +kernel` on a `Bool` test of the outcome.  These keep the fixtures' runs evaluable in
the kernel (every definition on the way structural); the costs are in `docs/design.md`.
-/

namespace Fe.Proofs.Kernel

open Fe.Sem Fe.Host

/-- The value a call returns on the reference host, from empty state. -/
def callOut (m : InterpM Reference.Env Reference.World Value) : Option Value :=
  match Fe.M.exec ((m.run {}).run) {} {} with
  | some (.ok (.ok (v, _), _)) => some v
  | _ => none

/-- `narrow(10, 3)` of `ints` is 4. -/
example : (match callOut (callFunc ints Reference.host ints.fn.«ints::Ints::recv<ints::IntsMsg::Narrow>».id #[.int 10, .int 3]
    (runner := runBounded 1000 ints Reference.host)) with
  | some (.int 4) => true
  | _ => false) = true := by decide +kernel

/-- `triangle(10)` of `loops` is 55. -/
example : (match callOut (callFunc loops Reference.host loops.fn.«loops::Loops::recv<loops::LoopsMsg::Triangle>».id #[.int 10]
    (runner := runBounded 1000 loops Reference.host)) with
  | some (.int 55) => true
  | _ => false) = true := by decide +kernel

/-- FeScalarStore's runtime entry on calldata `get()`, with 7 in slot 0, stops with the 32-byte
    word 7. -/
example : (match Fe.M.exec (((runtime scalarStore Reference.host
      (runner := runBounded 1000 scalarStore Reference.host)).run {}).run)
    { calldata := ⟨#[0x6d, 0x4c, 0xe6, 0x3c]⟩ } { storage := [(0, 7)] } with
  | some (.error (.stop d _)) => d.data.toList == List.replicate 31 0 ++ [7]
  | _ => false) = true := by decide +kernel

end Fe.Proofs.Kernel
