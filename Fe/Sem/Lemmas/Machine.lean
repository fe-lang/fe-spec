import Fe.Sem.Lemmas.Layout
import Fe.Sem.Machine

/-!
# Equations for `simp` at a numeral fuel

`peelScalar`, `ofWord` and `castValue` recurse on a fuel through a one-field product.  Their own
equations, at a numeral fuel, make `simp` unroll that recursion level by level in the branch not
taken; these are their equations for the scalar types the recursion stops at, with side
conditions `simp` decides from the program's type table.  `castValue` is `peelScalar` then
`castWrap`; Lean gets no equation lemma for `castWrap` (generating it exceeds the heartbeat
limit, which `maxHeartbeats` does not raise), so `castValue_int'` unfolds it through
`Nat.brecOn`.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- Whether a type is a scalar the word codecs stop at: an integer, `bool`, pointer or string. -/
@[fe_sem] def scalarTy? (prog : Program) (ty : TypeId) : Bool :=
  (prog.types[ty]?).any fun info => match info.kind with
    | .int .. | .bool | .ptr .. | .string _ => true
    | _ => false

/-- `peelScalar` of a scalar type: the type and the value themselves. -/
@[fe_sem] theorem peelScalar_scalar (prog : Program) (n : Nat) (ty : TypeId) (v : Value)
    (h : scalarTy? prog ty = true) :
    (peelScalar prog n ty v : InterpM ρ σ (TypeId × Value)) = pure (ty, v) := by
  rw [peelScalar]
  rcases hty : prog.types[ty]? with _ | info
  · simp [scalarTy?, hty] at h
  · simp only [scalarTy?, hty, Option.any_some] at h
    have : oneField info = none := by
      unfold oneField fieldTys; split at h <;> simp_all
    simp only [typeInfo, hty, expectSome_some, pure_bind, this]

/-- `ofWord` of a scalar type (an integer, `bool`, pointer or string), without its recursion. -/
@[fe_sem] theorem ofWord_scalar (prog : Program) (n : Nat) (ty : TypeId) (w : Nat)
    (h : scalarTy? prog ty = true) :
    (ofWord prog n ty w : InterpM ρ σ Value) =
      (do
        let info ← typeInfo prog ty
        match info.kind with
        | .int bits signed => pure (.int ((⟨bits, signed⟩ : IntTy).ofPattern w))
        | .bool => pure (.bool (w != 0))
        | .ptr .. => pure (.ptr (w % wordMod))
        | .string _ => pure (.word (w % wordMod))
        | _ => malformed s!"word as {info.name}") := by
  rw [ofWord]
  rcases hty : prog.types[ty]? with _ | info
  · simp [scalarTy?, hty] at h
  · simp only [scalarTy?, hty, Option.any_some] at h
    simp only [typeInfo, hty, expectSome_some, pure_bind]
    split <;> simp_all

theorem intTy?_isSome {prog : Program} {ty : TypeId} (h : (intTy? prog ty).isSome = true) :
    ∃ info b sg, prog.types[ty]? = some info ∧ info.kind = .int b sg ∧
      intTy? prog ty = some ⟨b, sg⟩ := by
  revert h
  unfold intTy?
  split
  · next heq => intro _; exact ⟨_, _, _, heq, rfl, rfl⟩
  · intro h; simp at h

/-- A cast between integer types, at any fuel: the value wrapped into the target. -/
@[fe_sem] theorem castValue_int' (prog : Program) (n : Nat) (from_ to : TypeId) (k : Int)
    (hf : (intTy? prog from_).isSome = true) (ht : (intTy? prog to).isSome = true) :
    (castValue prog n from_ to (.int k) : InterpM ρ σ Value) =
      pure (.int (((intTy? prog to).getD ⟨0, false⟩).wrap k)) := by
  obtain ⟨fi, b1, s1, h1, k1, -⟩ := intTy?_isSome hf
  obtain ⟨ti, b2, s2, h2, k2, i2⟩ := intTy?_isSome ht
  rw [i2, castValue, peelScalar_scalar _ _ _ _ (by simp [scalarTy?, h1, k1]), pure_bind]
  cases n <;>
  · delta castWrap
    dsimp only [Nat.brecOn, Nat.brecOn.go]
    show castWrap._f prog _ _ from_ to (Value.int k) = _
    delta castWrap._f
    dsimp only
    simp only [typeInfo, h1, h2, expectSome_some, pure_bind, k1, k2, Option.getD_some]

-- `frameCopies` is structural on the frame and its sessions: `simp` unfolds it.
attribute [fe_sem] frameCopies sessionsCopies

/-- A frame that holds no lane copies has nothing to store back.  (`simp` does not rewrite
    inside `Array.qsort`'s array, so `heldCopies` is not unfolded.) -/
@[fe_sem] theorem heldCopies_empty (fr : Frame) (h : frameCopies fr = #[]) :
    (heldCopies fr : InterpM ρ σ (List LaneCopy)) = pure [] := by
  rw [heldCopies, h]
  rfl

end Fe.Sem
