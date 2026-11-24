import Fe.Sem.Theory.StmtPreservation.Mono
import Fe.Sem.Theory.ExprPreservation

/-!
# Typing at the invariant's fuel

`Machine.violation` checks every value at the one fuel `typeFuel prog`, but the expression layer
(`evalExpr_typed`) and a write into a part of a value give a value of its type at *some* fuel.
The two agree on a table whose types have depths below its size (each type deeper than the
types it contains), which is what `checkTypeTable`'s frontier check establishes (no type
contains itself): `TypeDepth`.  Under it a value of a type at any fuel is one at `typeFuel`.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

/-- A depth of every type of the table, below the table's size, greater than the depth of every
    type it contains. -/
def TypeDepth (prog : Program) : Prop :=
  ∃ d : TypeId → Nat, (∀ ty, ty < prog.types.size → d ty < prog.types.size) ∧
    ∀ ty, ∀ t ∈ containedTys prog ty, d t < d ty

theorem all_zip_mono_mem {α β : Type} (xs : Array α) (ys : Array β) (p q : α → β → Bool)
    (h : ∀ a ∈ xs, ∀ b, p a b = true → q a b = true)
    (hp : ((xs.zip ys).all fun (a, b) => p a b) = true) :
    ((xs.zip ys).all fun (a, b) => q a b) = true := by
  rw [Array.all_eq_true] at hp ⊢
  intro i hi
  have := hp i hi
  simp only [Array.getElem_zip] at this ⊢
  exact h _ (Array.getElem_mem _) _ this

theorem all_mono_mem {α : Type} (xs : Array α) (p q : α → Bool)
    (h : ∀ a ∈ xs, p a = true → q a = true) (hp : xs.all p = true) : xs.all q = true := by
  rw [Array.all_eq_true] at hp ⊢
  intro i hi
  exact h _ (Array.getElem_mem _) (hp i hi)

/-- A value of a type at some fuel is one at one more than the type's depth. -/
theorem hasType_depth (prog : Program) (tys : Array TypeId) (d : TypeId → Nat)
    (hd : ∀ ty, ∀ t ∈ containedTys prog ty, d t < d ty) :
    ∀ (f : Nat) (ty : TypeId) (v : Value), hasType prog tys f ty v = true →
      hasType prog tys (d ty + 1) ty v = true
  | 0, _, _, h => by simp [hasType] at h
  | f + 1, ty, v, h => by
    have ih := hasType_depth prog tys d hd f
    -- A part of type `t`, contained in `ty`, is typed at `d ty`.
    have hpart : ∀ t ∈ containedTys prog ty, ∀ x, hasType prog tys f t x = true →
        hasType prog tys (d ty) t x = true := fun t ht x hx =>
      hasType_mono prog tys _ _ (hd ty t ht) _ _ (ih t x hx)
    cases hty : prog.types[ty]? with
    | none => simp [hasType, hty] at h
    | some info =>
    obtain ⟨name, kind, memory, storage, pinned, dynString, dropGlue, needsDrop, dropImpl⟩ := info
    have hc : containedTys prog ty = match kind with
        | .array elem _ => #[elem]
        | .tuple fs | .closure fs => fs
        | .struct fs => fs.map (·.ty)
        | .enum vs => vs.flatMap (·.fields)
        | _ => #[] := by
      simp only [containedTys, kind?, hty, Option.map_some]
      cases kind <;> rfl
    cases kind <;> cases v <;> simp only [hasType, hty, Bool.and_eq_true] at h ⊢ <;>
      first | exact h | skip
    case tuple.agg fs xs | closure.agg fs xs =>
      exact ⟨h.1, all_zip_mono_mem _ _ _ _ (fun t ht x hx => hpart t (by rw [hc]; exact ht) x hx)
        h.2⟩
    case struct.agg fs xs =>
      exact ⟨h.1, all_zip_mono_mem _ _ _ _ (fun (fi : FieldInfo) hfi x hx =>
        hpart fi.ty (by rw [hc]; exact Array.mem_map_of_mem hfi) x hx) h.2⟩
    case array.agg elem len xs =>
      exact ⟨h.1, all_mono_mem _ _ _ (fun x _ hx => hpart elem (by rw [hc]; simp) x hx) h.2⟩
    case enum.variant vs i xs =>
      revert h
      split
      · rename_i variant hv
        simp only [Bool.and_eq_true]
        intro h
        refine ⟨h.1, all_zip_mono_mem _ _ _ _ (fun t ht x hx => hpart t ?_ x hx) h.2⟩
        rw [hc, Array.mem_flatMap]
        exact ⟨variant, Array.mem_of_getElem? hv, ht⟩
      · simp

/-- On a table with depths, a value of a type at some fuel is one at `typeFuel`. -/
theorem hasType_typeFuel_of_depth {prog : Program} (hdepth : TypeDepth prog) {tys : Array TypeId}
    {f : Nat} {ty : TypeId} {v : Value} (h : hasType prog tys f ty v = true) :
    hasType prog tys (typeFuel prog) ty v = true := by
  obtain ⟨d, hlt, hd⟩ := hdepth
  have hty : ty < prog.types.size := by
    cases f with
    | zero => simp [hasType] at h
    | succ f =>
      cases hi : prog.types[ty]? with
      | none => simp [hasType, hi] at h
      | some _ => exact (Array.getElem?_eq_some_iff.mp hi).1
  exact hasType_mono prog tys _ _ (by have := hlt ty hty; unfold typeFuel; omega) _ _
    (hasType_depth prog tys d hd f ty v h)

theorem typed_typeFuel {prog : Program} (hdepth : TypeDepth prog) {tys : Array TypeId}
    {ty : TypeId} {v : Value} (h : Typed prog tys ty v) :
    hasType prog tys (typeFuel prog) ty v = true :=
  let ⟨_, hf⟩ := h
  hasType_typeFuel_of_depth hdepth hf

end Fe.Sem
