import Fe.Sem.Theory.StmtPreservation.Depth

/-!
# A write into a part of a value keeps its type

`Value.set` of a part of the type the path reaches (`cellPathTy`) in a value of a type gives a
value of that type (at some fuel; at `typeFuel` under `TypeDepth`).  This is what a store into a
cell needs for `cellViolation` to stay `none`.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

/-- An `all` over a zip survives replacing one right element by one that satisfies the
    predicate with its left partner. -/
theorem zip_all_set {α β : Type} (as : Array α) (bs : Array β) (q : α × β → Bool) (i : Nat)
    (y : β) (h : (as.zip bs).all q = true) (hy : ∀ a, as[i]? = some a → q (a, y) = true) :
    (as.zip (bs.set! i y)).all q = true := by
  rw [Array.all_eq_true] at h ⊢
  intro j hj
  simp only [Array.set!_eq_setIfInBounds, Array.size_zip, Array.size_setIfInBounds] at hj
  have hj' : j < (as.zip bs).size := by simp only [Array.size_zip]; omega
  have := h j hj'
  simp only [Array.getElem_zip, Array.set!_eq_setIfInBounds] at this ⊢
  rw [Array.getElem_setIfInBounds]
  split
  · rename_i hij
    subst hij
    exact hy _ (Array.getElem?_eq_getElem (by omega))
  · exact this

theorem all_set {α : Type} (as : Array α) (q : α → Bool) (i : Nat) (y : α) (h : as.all q = true)
    (hy : q y = true) : (as.set! i y).all q = true := by
  rw [Array.all_eq_true] at h ⊢
  intro j hj
  simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hj ⊢
  rw [Array.getElem_setIfInBounds]
  split
  · exact hy
  · exact h j hj

theorem zip_all_lift (prog : Program) (tys : Array TypeId) {f F : Nat} (hf : f ≤ F)
    {α : Type} (g : α → TypeId) (as : Array α) (bs : Array Value)
    (h : ((as.zip bs).all fun (a, x) => hasType prog tys f (g a) x) = true) :
    ((as.zip bs).all fun (a, x) => hasType prog tys F (g a) x) = true := by
  rw [Array.all_eq_true] at h ⊢
  intro j hj
  exact hasType_mono prog tys _ _ hf _ _ (h j hj)

/-- A write of a part of the path's type into a value of a type gives a value of the type. -/
theorem set_typed (prog : Program) (tys : Array TypeId) :
    ∀ (path : List CellStep) (ty t : TypeId) (w x w' : Value) (f g : Nat),
      hasType prog tys f ty w = true → cellPathTy prog ty path = some t →
      hasType prog tys g t x = true → w.set path x = .ok w' →
      ∃ f', hasType prog tys f' ty w' = true
  | [], ty, t, w, x, w', f, g, _, hp, hx, hs => by
    simp only [Value.set, pure, Except.pure, Except.ok.injEq] at hs
    simp only [cellPathTy, Option.some.injEq] at hp
    subst hs; subst hp; exact ⟨g, hx⟩
  | step :: rest, ty, t, w, x, w', f, g, hw, hp, hx, hs => by
    cases f with
    | zero => simp [hasType] at hw
    | succ f =>
    cases hty : prog.types[ty]? with
    | none => simp [hasType, hty] at hw
    | some info =>
    obtain ⟨iname, kind, _⟩ := info
    simp only [cellPathTy, hty, bind, Option.bind] at hp
    cases kind <;> cases step <;> cases w <;>
      simp only [hasType, hty, Bool.false_eq_true, Value.set, throw, throwThe, MonadExceptOf.throw,
        reduceCtorEq] at hw hs hp
    all_goals first
      | (simp at hs; done)
      | (simp at hp; done)
      | skip
    case array.index.agg elem len i xs =>
      have hp : cellPathTy prog elem rest = some t := by
        split at hp
        · exact hp
        · simp at hp
      revert hs; split
      · rename_i p hpart; intro hs
        cases hsub : p.set rest x with
        | error => simp [hsub, bind, Except.bind] at hs
        | ok p' =>
          simp only [hsub, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hs
          subst hs
          simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at hw
          obtain ⟨g', hg'⟩ := set_typed prog tys rest elem t p x p' f g
            (hw.2 p (Array.mem_of_getElem? hpart)) hp hx hsub
          refine ⟨max f g' + 1, ?_⟩
          have hall := all_set xs (hasType prog tys (max f g') elem) i p'
            (by
              rw [Array.all_eq_true_iff_forall_mem]
              exact fun y hy => hasType_mono prog tys _ _ (Nat.le_max_left _ _) _ _ (hw.2 y hy))
            (hasType_mono prog tys _ _ (Nat.le_max_right _ _) _ _ hg')
          simp only [hasType, hty, Bool.and_eq_true, beq_iff_eq]
          exact ⟨by simp [hw.1], hall⟩
      · simp
    case tuple.field.agg fs i xs | closure.field.agg fs i xs =>
      revert hs; split
      · rename_i p hpart; intro hs
        cases hfs : fs[i]? with
        | none => simp [hfs] at hp
        | some nt =>
        simp only [hfs] at hp
        cases hsub : p.set rest x with
        | error => simp [hsub, bind, Except.bind] at hs
        | ok p' =>
          simp only [hsub, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hs
          subst hs
          simp only [Bool.and_eq_true, beq_iff_eq] at hw
          obtain ⟨g', hg'⟩ := set_typed prog tys rest nt t p x p' f g
            (zip_all_get hw.2 hfs hpart) hp hx hsub
          refine ⟨max f g' + 1, ?_⟩
          simp only [hasType, hty, Bool.and_eq_true, beq_iff_eq, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
          refine ⟨hw.1, zip_all_set _ _ _ _ _ (zip_all_lift prog tys (Nat.le_max_left _ _) id _ _ hw.2)
            fun a ha => ?_⟩
          rw [hfs, Option.some.injEq] at ha
          subst ha
          exact hasType_mono prog tys _ _ (Nat.le_max_right _ _) _ _ hg'
      · simp
    case struct.field.agg fs i xs =>
      revert hs; split
      · rename_i p hpart; intro hs
        cases hfs : fs[i]? with
        | none => simp [hfs] at hp
        | some fi =>
        simp only [hfs, Functor.map, Option.map] at hp
        cases hsub : p.set rest x with
        | error => simp [hsub, bind, Except.bind] at hs
        | ok p' =>
          simp only [hsub, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hs
          subst hs
          simp only [Bool.and_eq_true, beq_iff_eq] at hw
          obtain ⟨g', hg'⟩ := set_typed prog tys rest fi.ty t p x p' f g
            (zip_all_get hw.2 hfs hpart) hp hx hsub
          refine ⟨max f g' + 1, ?_⟩
          simp only [hasType, hty, Bool.and_eq_true, beq_iff_eq, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
          refine ⟨hw.1, zip_all_set _ _ _ _ _
            (zip_all_lift prog tys (Nat.le_max_left _ _) FieldInfo.ty _ _ hw.2) fun a ha => ?_⟩
          rw [hfs, Option.some.injEq] at ha
          subst ha
          exact hasType_mono prog tys _ _ (Nat.le_max_right _ _) _ _ hg'
      · simp
    case enum.variant.variant variants vr fi idx xs =>
      revert hs; split
      · rename_i hidx
        simp only [beq_iff_eq] at hidx
        subst hidx
        split
        · rename_i p hpart; intro hs
          cases hv : variants[idx]? with
          | none => simp [hv] at hp
          | some variant =>
          cases hfi : variant.fields[fi]? with
          | none => simp [hv, hfi] at hp
          | some nt =>
          simp only [hv, hfi] at hp
          cases hsub : p.set rest x with
          | error => simp [hsub, bind, Except.bind] at hs
          | ok p' =>
            simp only [hsub, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hs
            subst hs
            simp only [hv, Bool.and_eq_true, beq_iff_eq] at hw
            obtain ⟨g', hg'⟩ := set_typed prog tys rest nt t p x p' f g
              (zip_all_get hw.2 hfi hpart) hp hx hsub
            refine ⟨max f g' + 1, ?_⟩
            simp only [hasType, hty, hv, Bool.and_eq_true, beq_iff_eq, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
            refine ⟨hw.1, zip_all_set _ _ _ _ _ (zip_all_lift prog tys (Nat.le_max_left _ _) id _ _ hw.2)
              fun a ha => ?_⟩
            rw [hfi, Option.some.injEq] at ha
            subst ha
            exact hasType_mono prog tys _ _ (Nat.le_max_right _ _) _ _ hg'
        · simp
      · simp

end Fe.Sem
