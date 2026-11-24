import Fe.Sem.Contract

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

end Fe.Sem
