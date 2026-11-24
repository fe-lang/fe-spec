import Fe.Sem.Contract
import Fe.Sem.Typing

/-!
# A bounded runner, for tools

`runBounded fuel` runs a machine for at most `fuel` steps; a run that does not finish within them
is taken as one that does not terminate (`Fe.M.diverge`, the bottom).  Tools that must finish,
such as the probe, pass it as the entry semantics' runner; the semantics proper is `run`.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

def runBounded (fuel : Nat) (prog : Program) (host : Host ρ σ) : Runner ρ σ := fun m => do
  match ← runFuel prog host fuel m with
  | .inr v => pure v
  | .inl _ => liftHost Fe.M.diverge

/-- `runBounded`, checking after every step that every value of the machine is of its type
    (`Machine.violation`); an ill-typed machine is `malformed`. -/
def runChecked (prog : Program) (host : Host ρ σ) : Nat → Runner ρ σ
  | 0, _ => liftHost Fe.M.diverge
  | fuel + 1, m => do
    match ← step prog host m with
    | .inr v => pure v
    | .inl m => do
      match m.violation prog (← getThe InterpState).cells with
      | some what => malformed s!"typing: {what}"
      | none => runChecked prog host fuel m

end Fe.Sem
