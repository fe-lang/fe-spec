import Fe.Partial
import Fe.Sem.Machine

/-!
# Partial correctness of the machine

`run` is a `partial_fixpoint` in `InterpM`, so it comes with `run.fixpoint_induct` for
admissible predicates.  `admissible_interp` is the analogue of `Fe.M.admissible_exec` one layer
up: "every run that returns a value, from any interpreter state, satisfies `Q`" is admissible,
because a diverging run is `none`, the bottom of the flat order under `StateT` and `ExceptT`.

`run_partial` is the induction principle a proof uses: an invariant of machines that every step
keeps, and that implies `Q` of the value the outermost frame returns, holds of every result
`run` returns.  It says nothing of runs that diverge, exit (`Exit`) or give up (`SpecError`).
-/

open Lean.Order

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ α : Type}

/-- The outcome of an interpreter computation from interpreter state `s`, environment `env`
    and world `w`. -/
def InterpM.exec (m : InterpM ρ σ α) (s : InterpState) (env : ρ) (w : σ) :
    Option (Except (Fe.Exit σ) (Except SpecError (α × InterpState) × σ)) :=
  Fe.M.exec (m.run s).run env w

/-- Any property of every run's outcome that a diverging run has is admissible. -/
theorem admissible_interp_outcome
    (P : InterpState → ρ → σ → Option (Except (Fe.Exit σ) (Except SpecError (α × InterpState) × σ)) → Prop)
    (h : ∀ s env w, P s env w none) :
    admissible (fun (m : InterpM ρ σ α) => ∀ s env w, P s env w (m.exec s env w)) := by
  apply admissible_pi_apply (β := fun _ : InterpState => ExceptT SpecError (Fe.M ρ σ) (α × InterpState))
    (P := fun s g => ∀ env w, P s env w (Fe.M.exec g.run env w))
  intro s
  exact Fe.M.admissible_outcome (α := Except SpecError (α × InterpState)) (P s) (h s)

/-- "Every run that returns satisfies `Q`" is admissible. -/
theorem admissible_interp (Q : InterpState → ρ → σ → α → InterpState → σ → Prop) :
    admissible (fun (m : InterpM ρ σ α) =>
      ∀ s env w a s' w', m.exec s env w = some (.ok (.ok (a, s'), w')) → Q s env w a s' w') :=
  admissible_interp_outcome
    (fun s env w r => ∀ a s' w', r = some (.ok (.ok (a, s'), w')) → Q s env w a s' w')
    (fun _ _ _ _ _ _ h => by cases h)

theorem InterpM.exec_bind {β : Type} (m : InterpM ρ σ α) (k : α → InterpM ρ σ β)
    (s : InterpState) (env : ρ) (w : σ) :
    (m >>= k).exec s env w =
      match m.exec s env w with
      | none => none
      | some (.error e) => some (.error e)
      | some (.ok (.error e, w')) => some (.ok (.error e, w'))
      | some (.ok (.ok (a, s'), w')) => (k a).exec s' env w' := by
  simp only [InterpM.exec, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
  rcases Fe.M.exec (m.run s).run env w with _ | _ | ⟨_ | ⟨a, s'⟩, w'⟩ <;> rfl

theorem InterpM.exec_pure (a : α) (s : InterpState) (env : ρ) (w : σ) :
    (pure a : InterpM ρ σ α).exec s env w = some (.ok (.ok (a, s), w)) := rfl

/-- Partial correctness of `run`: an invariant of machines (with the interpreter state and the
    world they are in) that every step keeps, and that gives `Q` of the value the outermost
    frame returns, holds of every value a run returns. -/
theorem run_partial (prog : Program) (host : Host ρ σ) (env : ρ)
    (Inv : Machine → InterpState → σ → Prop) (Q : Value → InterpState → σ → Prop)
    (hstep : ∀ m s w r s' w', Inv m s w →
      (step prog host m).exec s env w = some (.ok (.ok (r, s'), w')) →
      match r with
      | .inl m' => Inv m' s' w'
      | .inr v => Q v s' w') :
    ∀ m s w v s' w', Inv m s w →
      (run prog host m).exec s env w = some (.ok (.ok (v, s'), w')) → Q v s' w' := by
  have key := run.fixpoint_induct prog host
    (motive := fun f => ∀ m, ∀ s env' w, env' = env → Inv m s w → ∀ v s' w',
      (f m).exec s env' w = some (.ok (.ok (v, s'), w')) → Q v s' w')
    (by
      apply Fe.M.admissible_arrow (α := Machine) (β := InterpM ρ σ Value)
        (P := fun m g => ∀ s env' w, env' = env → Inv m s w → ∀ v s' w',
          g.exec s env' w = some (.ok (.ok (v, s'), w')) → Q v s' w')
      intro m
      exact admissible_interp_outcome
        (fun s env' w r => env' = env → Inv m s w → ∀ v s' w',
          r = some (.ok (.ok (v, s'), w')) → Q v s' w')
        (fun _ _ _ _ _ _ _ _ h => by cases h))
    (by
      intro f ih m s env' w henv hinv v s' w' hrun
      subst henv
      rw [InterpM.exec_bind] at hrun
      have hs := hstep m s w
      cases hx : (step prog host m).exec s env' w with
      | none => rw [hx] at hrun; cases hrun
      | some r =>
        rw [hx] at hrun
        rcases r with e | ⟨e | ⟨r, s₁⟩, w₁⟩
        · cases hrun
        · cases hrun
        · have := hs r s₁ w₁ hinv hx
          cases r with
          | inl m' => exact ih m' s₁ env' w₁ rfl this v s' w' hrun
          | inr v' =>
            simp only [InterpM.exec_pure] at hrun
            cases hrun
            exact this)
  intro m s w v s' w' hinv hrun
  exact key m s env w rfl hinv v s' w' hrun

end Fe.Sem
