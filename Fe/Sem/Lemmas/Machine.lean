import Fe.Sem.Lemmas.Layout
import Fe.Sem.Machine

/-!
# Equations Lean does not generate

Lean 4.35 generates no equation lemmas for a `match` on an array literal (`| some #[field],
.agg #[x] => …`): `simp [peelScalar]` fails with "failed to generate equality theorems for
`match` expression".  These are the same definitions' equations with the literal patterns
replaced by size tests, proved by unfolding the definitions definitionally.  Only `peelScalar`
is done; `intrinsic` (its numeric arm, `| .binary op, #[a, b]`), `ofWord`, `storeState`,
`castValue` and `deliver` have the same problem (`docs/design.md`, provability requests).
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- `peelScalar` one level down. -/
@[fe_sem] theorem peelScalar_succ (prog : Program) (n : Nat) (ty : TypeId) (v : Value) :
    (peelScalar prog (n + 1) ty v : InterpM ρ σ (TypeId × Value)) =
      (do
        let info ← typeInfo prog ty
        match fieldTys info, v with
        | some fs, .agg xs =>
          if h : fs.size = 1 ∧ xs.size = 1 then peelScalar prog n (fs[0]'(by omega)) (xs[0]'(by omega))
          else pure (ty, v)
        | _, _ => pure (ty, v)) := by
  delta peelScalar
  dsimp only [Nat.brecOn, Nat.rec]
  delta peelScalar._f
  dsimp only
  apply bind_congr
  intro info
  rcases fieldTys info with _ | ⟨⟨_ | ⟨f, _ | ⟨f', fs⟩⟩⟩⟩ <;> rcases v with _ | _ | _ | ⟨⟨_ | ⟨x, _ | ⟨x', xs⟩⟩⟩⟩ <;> rfl

end Fe.Sem
