import Fe.Sem.Lemmas.Monad
import Fe.Sem.Machine

/-!
# Unfolding `run`

`run` is defined by `partial_fixpoint`, so its only equation is `run.eq_1`: one step, then `run`
again.  `go_run` states it on a run from an interpreter state, in the form the stepping lemmas
reduce.  It is not a `simp` lemma (it would unfold forever); `fe_run` applies it one step at a
time.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

theorem go_run (prog : Program) (host : Host ρ σ) (m : Machine) (s : InterpState) :
    ((run prog host m).run s).run =
      (((step prog host m).run s).run >>= fun r => match r with
        | .ok (.inl m', s') => ((run prog host m').run s').run
        | .ok (.inr v, s') => pure (.ok (v, s'))
        | .error e => pure (.error e)) := by
  rw [run.eq_1]
  simp only [StateT.run_bind, ExceptT.run_bind]
  congr 1
  funext r
  rcases r with _ | ⟨_ | _, _⟩ <;> rfl

end Fe.Sem

namespace Fe.Sem

variable {ρ σ α : Type}

/-- What an interpreter computation returns from interpreter state `s`, with its final
    interpreter state (the cells it made) dropped: the form a correspondence theorem states. -/
def InterpM.result (m : InterpM ρ σ α) (s : InterpState) : Fe.M ρ σ (Except SpecError α) :=
  (fun r => r.map (·.1)) <$> (m.run s).run

end Fe.Sem
