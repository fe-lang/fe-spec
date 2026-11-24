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
theorem peelScalar_succ (prog : Program) (n : Nat) (ty : TypeId) (v : Value) :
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

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- `peelScalar` of a type that is no product: the type and the value themselves.  (Unfolding
    `peelScalar_succ` instead makes `simp` unroll the recursion through every level of fuel in
    the branch not taken.) -/
@[fe_sem] theorem peelScalar_scalar (prog : Program) (n : Nat) (ty : TypeId) (v : Value)
    (h : (prog.types[ty]?).map fieldTys = some none) :
    (peelScalar prog (n + 1) ty v : InterpM ρ σ (TypeId × Value)) = pure (ty, v) := by
  rw [peelScalar_succ]
  rcases hty : prog.types[ty]? with _ | info
  · simp [hty] at h
  · simp only [hty, Option.map_some, Option.some.injEq] at h
    simp only [typeInfo, hty, expectSome_some, pure_bind, h]

/-- `ofWord` one level down, for a type that is no product: the scalar of the word. -/
@[fe_sem] theorem ofWord_scalar (prog : Program) (n : Nat) (ty : TypeId) (w : Nat) :
    (ofWord prog (n + 1) ty w : InterpM ρ σ Value) =
      (do
        let info ← typeInfo prog ty
        match info.kind with
        | .int bits signed => pure (.int ((⟨bits, signed⟩ : IntTy).ofPattern w))
        | .bool => pure (.bool (w != 0))
        | .ptr .. => pure (.ptr (w % wordMod))
        | .string _ => pure (.word (w % wordMod))
        | _ =>
          match fieldTys info with
          | some fs =>
            if h : fs.size = 1 then do pure (.agg #[← ofWord prog n (fs[0]'(by omega)) w])
            else malformed s!"word as {info.name}"
          | _ => malformed s!"word as {info.name}") := by
  delta ofWord
  dsimp only [Nat.brecOn, Nat.rec]
  delta ofWord._f
  dsimp only
  apply bind_congr
  intro info
  rcases info with ⟨name, kind, _⟩
  cases kind <;> try rfl
  all_goals (rename_i fs; rcases fs with ⟨_ | ⟨f, _ | ⟨f', fs⟩⟩⟩)
  all_goals first
    | with_unfolding_all rfl
    | (dsimp only [fieldTys]
       rw [show ∀ (l : List FieldInfo), ({ toList := l } : Array FieldInfo).map (·.ty) =
           (l.map (·.ty)).toArray from fun l => by simp]
       rw [dite_of_neg (by simp)]
       with_unfolding_all rfl)

end Fe.Sem

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- A cast between integer types, at any fuel: the value wrapped into the target.  `castValue`
    has no equations (`docs/design.md`), so a proof states the two types' lookups, e.g.
    `castValue_int p 36 0 30 p.ty_0 p.ty_30 256 false 64 false p.types_get_0 rfl p.types_get_30
    rfl`. -/
theorem castValue_int (prog : Program) (n : Nat) (from_ to : TypeId) (fi ti : TypeInfo)
    (b1 : Nat) (s1 : Bool) (b2 : Nat) (s2 : Bool) (hf : prog.types[from_]? = some fi)
    (hfk : fi.kind = .int b1 s1) (ht : prog.types[to]? = some ti) (htk : ti.kind = .int b2 s2)
    (k : Int) :
    (castValue prog (n + 1) from_ to (.int k) : InterpM ρ σ Value) =
      pure (.int ((⟨b2, s2⟩ : IntTy).wrap k)) := by
  delta castValue
  dsimp only [Nat.brecOn, Nat.rec]
  delta castValue._f
  dsimp only
  rw [typeInfo, hf, expectSome_some, pure_bind, typeInfo, ht, expectSome_some, pure_bind, hfk, htk]

end Fe.Sem

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- `castValue_int` in a form `simp` applies by itself: its side conditions are computed from
    the program's type lookups. -/
@[fe_sem] theorem castValue_int' (prog : Program) (n : Nat) (from_ to : TypeId) (k : Int)
    (hf : (intTy? prog from_).isSome = true) (ht : (intTy? prog to).isSome = true) :
    (castValue prog (n + 1) from_ to (.int k) : InterpM ρ σ Value) =
      pure (.int (((intTy? prog to).getD ⟨0, false⟩).wrap k)) := by
  unfold intTy? at hf ht ⊢
  split at hf
  · rename_i h1
    split at ht
    · rename_i h2
      exact castValue_int prog n from_ to _ _ _ _ _ _ h1 rfl h2 rfl k
    · simp at ht
  · simp at hf

end Fe.Sem

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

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
