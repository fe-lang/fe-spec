import Fe.Sem.Theory.StmtPreservation.Calls
import Fe.Sem.Theory.Run

/-!
# The arguments of a call

The values a call passes are of the types `argTypes` gives them when the checker accepts the call
(`BodyCtx.expr`'s `.call` case: each argument `callArgCompatible` with its parameter).  With it,
`Define` of a call of a body that takes no effect arguments, which leaves the `invoke` of the call
as the statement's work.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

theorem hasType_ref {prog : Program} {cells : Array (Option Value)} {k : Nat} {t : TypeId} {r : Ref}
    (h : hasType prog cells (k + 1) t (.ref r) = true) :
    ∃ info kd target, prog.types[t]? = some info ∧ info.kind = .capability kd target ∧
      refHasType prog cells k target r = true := by
  unfold hasType at h
  split at h <;> simp_all
  exact ⟨_, _, ⟨rfl, rfl⟩, h⟩

theorem hasType_cap_nonref {prog : Program} {cells : Array (Option Value)} {k : Nat} {t : TypeId}
    {info : TypeInfo} {kd : CapabilityKind} {target : TypeId} {x : Value}
    (hinfo : prog.types[t]? = some info) (hkind : info.kind = .capability kd target)
    (hx : ∀ r, x ≠ .ref r) : hasType prog cells (k + 1) t x = false := by
  unfold hasType
  obtain ⟨name, kind, memory, storage, pinned, dynString, dropGlue, needsDrop, dropImpl⟩ := info
  simp only at hkind
  subst hkind
  rw [hinfo]
  cases x <;> simp_all

theorem hasType_of_cap {prog : Program} {cells : Array (Option Value)} {k : Nat} {t : TypeId}
    {info : TypeInfo} {kd : CapabilityKind} {target : TypeId} {r : Ref}
    (hinfo : prog.types[t]? = some info) (hkind : info.kind = .capability kd target)
    (h : refHasType prog cells k target r = true) : hasType prog cells (k + 1) t (.ref r) = true := by
  unfold hasType
  obtain ⟨name, kind, memory, storage, pinned, dynString, dropGlue, needsDrop, dropImpl⟩ := info
  simp only at hkind
  subst hkind
  rw [hinfo]
  exact h

/-- An argument of type `actual`, passed for a parameter of type `expected` the checker finds it
    compatible with, is of the type `argTypes` gives it. -/
theorem arg_typed (prog : Program) (name : String) (func : Func) (body : Body)
    (cells : Array (Option Value)) (k : Nat) (actual expected : TypeId) (x : Value)
    (hx : hasType prog cells (k + 1) actual x = true)
    (hc : (BodyCtx.mk prog name func body).callArgCompatible actual expected = true) :
    hasType prog cells (k + 1)
      (match x, prog.types[expected]?.map (fun i : TypeInfo => i.kind) with
        | .ref _, _ => (expected, x)
        | _, some (TyKind.capability _ target) => (target, x)
        | _, _ => (expected, x)).1
      (match x, prog.types[expected]?.map (fun i : TypeInfo => i.kind) with
        | .ref _, _ => (expected, x)
        | _, some (TyKind.capability _ target) => (target, x)
        | _, _ => (expected, x)).2 = true := by
  unfold BodyCtx.callArgCompatible at hc
  simp only [kind?] at hc
  by_cases hxr : ∃ r, x = .ref r
  · obtain ⟨r, rfl⟩ := hxr
    simp only
    obtain ⟨ia, kda, ta, hia, hka, hr⟩ := hasType_ref hx
    rw [hia] at hc
    simp only [Option.map_some, hka] at hc
    cases hie : prog.types[expected]? with
    | none => simp [hie] at hc; subst hc; exact hx
    | some ie =>
      rw [hie] at hc
      simp only [Option.map_some] at hc
      split at hc
      · rename_i _ _ ak at_ ek et h1 h2
        simp only [Option.some.injEq] at h1 h2
        obtain ⟨rfl, rfl⟩ := TyKind.capability.inj h1
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨-, rfl⟩ := hc
        exact hasType_of_cap hie h2 hr
      · simp_all
      · simp only [beq_iff_eq] at hc; subst hc; exact hx
  · have hxr' : ∀ r, x ≠ .ref r := fun r h => hxr ⟨r, h⟩
    have hsplit : ∀ o : Option TyKind, (match x, o with
        | .ref _, _ => (expected, x)
        | _, some (TyKind.capability _ target) => (target, x)
        | _, _ => (expected, x)) = (match o with
        | some (TyKind.capability _ target) => (target, x)
        | _ => (expected, x)) := by
      intro o
      cases x <;> first
        | exact absurd rfl (hxr' _)
        | (cases o <;> try (rename_i kk; cases kk)) <;> rfl
    rw [hsplit]
    cases hia : prog.types[actual]? with
    | none => simp [hasType, hia] at hx
    | some ia =>
      have hacap : ∀ kd ta, ia.kind ≠ .capability kd ta := by
        intro kd ta hk
        rw [hasType_cap_nonref hia hk hxr'] at hx
        cases hx
      rw [hia] at hc
      simp only [Option.map_some] at hc
      split at hc
      · rename_i _ _ ak at_ ek et h1 h2
        simp only [Option.some.injEq] at h1
        exact absurd h1 (hacap _ _)
      · rename_i kd et heq _
        simp only [heq, beq_iff_eq] at hc ⊢
        subst hc
        exact hx
      · rename_i hn2 _
        split
        · rename_i _ target h4
          exact absurd h4 (hn2 _ _)
        · simp only [beq_iff_eq] at hc; subst hc; exact hx

end Fe.Sem
