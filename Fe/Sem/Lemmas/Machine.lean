import Fe.Sem.Lemmas.Layout
import Fe.Sem.Machine

/-!
# Equations for `simp` at a numeral fuel

`peelScalar`, `ofWord` and `castValue` recurse on a fuel through a one-field product.  Their own
equations, at a numeral fuel, make `simp` unroll that recursion level by level in the branch not
taken; these are their equations for the scalar types the recursion stops at, with side
conditions `simp` decides from the program's type table.  `castValue` gets no equation lemma
from Lean at all (generating it exceeds the heartbeat limit, whatever `maxHeartbeats` says), so
`castValue_int'` unfolds it through `Nat.brecOn`.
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
  rw [i2]
  cases n <;>
  · delta castValue
    dsimp only [Nat.brecOn, Nat.brecOn.go]
    show castValue._f prog _ _ from_ to (Value.int k) = _
    delta castValue._f
    dsimp only
    simp only [typeInfo, h1, h2, expectSome_some, pure_bind, k1, k2, Option.getD_some]

/-- The lane copies of a frame without sessions.  (`frameCopies`'s own equation, applied under
    the binder of its fold over sessions, would make `simp` unroll the fuel, `frames.length +
    1024`, level by level.) -/
theorem frameCopies_flat (n : Nat) (fr : Frame) (hs : fr.sessions = #[]) :
    (frameCopies (n + 1) fr : InterpM ρ σ (Array LaneCopy)) =
      pure (workCopies fr.work ++ ((fr.pending.map (·.copies)).getD #[]) ++ #[] ++
        fr.borrows.map (·.2)) := by
  rw [frameCopies, hs]
  simp only [Array.foldlM_empty, pure_bind]

/-- The lane copies of a frame whose sessions' frames have no sessions of their own. -/
theorem frameCopies_one (n : Nat) (fr : Frame)
    (hs : fr.sessions.all (fun x => x.2.1.sessions.isEmpty) = true) :
    (frameCopies (n + 2) fr : InterpM ρ σ (Array LaneCopy)) =
      pure (workCopies fr.work ++ ((fr.pending.map (·.copies)).getD #[]) ++
        fr.sessions.foldl (fun acc x => acc ++ (workCopies x.2.1.work ++
          ((x.2.1.pending.map (·.copies)).getD #[]) ++ #[] ++ x.2.1.borrows.map (·.2)) ++ x.2.2)
          #[] ++
        fr.borrows.map (·.2)) := by
  rw [frameCopies]
  rcases fr with ⟨func, body, block, stmt, env, roots, borrows, pending, ⟨sessions⟩, work, flags⟩
  simp only [List.all_toArray] at hs
  simp only [List.foldlM_toArray', List.foldl_toArray']
  suffices h : ∀ (acc : Array LaneCopy), (sessions.foldlM (m := InterpM ρ σ) (init := acc)
      fun acc (x : ValueId × Frame × Array LaneCopy) => do
        pure (acc ++ (← frameCopies (n + 1) x.2.1) ++ x.2.2)) =
      pure (sessions.foldl (fun acc x => acc ++ (workCopies x.2.1.work ++
        ((x.2.1.pending.map (·.copies)).getD #[]) ++ #[] ++ x.2.1.borrows.map (·.2)) ++ x.2.2) acc) by
    rw [h]
    simp only [bind_pure_comp, map_pure]
  induction sessions with
  | nil => intro acc; rfl
  | cons x xs ih =>
    intro acc
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp only [List.foldlM_cons, List.foldl_cons]
    rw [frameCopies_flat n x.2.1 (by simpa using hs.1)]
    simp only [pure_bind]
    exact ih hs.2 _

/-- `frameCopies_flat` at a fuel `simp` sees as a numeral. -/
@[fe_sem] theorem frameCopies_flat' (k : Nat) (fr : Frame) (hk : 0 < k) (hs : fr.sessions = #[]) :
    (frameCopies k fr : InterpM ρ σ (Array LaneCopy)) =
      pure (workCopies fr.work ++ ((fr.pending.map (·.copies)).getD #[]) ++ #[] ++
        fr.borrows.map (·.2)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact frameCopies_flat n fr hs

/-- `frameCopies_one` at a fuel `simp` sees as a numeral. -/
@[fe_sem] theorem frameCopies_one' (k : Nat) (fr : Frame) (hk : 1 < k)
    (hs : fr.sessions.all (fun x => x.2.1.sessions.isEmpty) = true) :
    (frameCopies k fr : InterpM ρ σ (Array LaneCopy)) =
      pure (workCopies fr.work ++ ((fr.pending.map (·.copies)).getD #[]) ++
        fr.sessions.foldl (fun acc x => acc ++ (workCopies x.2.1.work ++
          ((x.2.1.pending.map (·.copies)).getD #[]) ++ #[] ++ x.2.1.borrows.map (·.2)) ++ x.2.2)
          #[] ++
        fr.borrows.map (·.2)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  exact frameCopies_one n fr hs

end Fe.Sem
