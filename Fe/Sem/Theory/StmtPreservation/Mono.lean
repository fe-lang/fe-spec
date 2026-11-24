import Fe.Sem.Theory.StmtPreservation.Basic

/-!
# Typing under more fuel and more cells

A value of a type stays one with more fuel, and in a cell store that extends the one it was typed
in (one that has every cell it had, holding the same); so the invariant survives the cells a step
makes (`newCell`) and the fuel `typeFuel` gives for them.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

/-- `c'` has every cell of `c`, holding what it holds in `c`. -/
def Extends (c c' : Array (Option Value)) : Prop :=
  ∀ (id : Nat) (x : Option Value), c[id]? = some x → c'[id]? = some x

theorem Extends.refl (c : Array (Option Value)) : Extends c c := fun _ _ h => h

theorem Extends.push (c : Array (Option Value)) (x : Option Value) : Extends c (c.push x) := by
  intro id y h
  rw [Array.getElem?_push]
  have : id < c.size := by
    rcases Nat.lt_or_ge id c.size with h' | h'
    · exact h'
    · rw [Array.getElem?_eq_none h'] at h; cases h
  simp only [show id ≠ c.size from Nat.ne_of_lt this, ↓reduceIte]
  exact h

theorem Extends.size_le {c c' : Array (Option Value)} (h : Extends c c') : c.size ≤ c'.size := by
  rcases Nat.lt_or_ge 0 c.size with h0 | h0
  · have := h (c.size - 1) c[c.size - 1] (Array.getElem?_eq_getElem (by omega))
    have hlt : c.size - 1 < c'.size := by
      rcases Nat.lt_or_ge (c.size - 1) c'.size with h' | h'
      · exact h'
      · rw [Array.getElem?_eq_none h'] at this; cases this
    omega
  · omega

theorem typeFuel_mono (prog : Program) {c c' : Array (Option Value)} (h : Extends c c') :
    typeFuel prog c ≤ typeFuel prog c' := by
  unfold typeFuel
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ h.size_le)

theorem all_zip_mono {α β : Type} (xs : Array α) (ys : Array β) (p q : α → β → Bool)
    (h : ∀ a b, p a b = true → q a b = true)
    (hp : ((xs.zip ys).all fun (a, b) => p a b) = true) :
    ((xs.zip ys).all fun (a, b) => q a b) = true := by
  rw [Array.all_eq_true] at hp ⊢
  intro i hi
  exact h _ _ (hp i hi)

theorem all_mono {α : Type} (xs : Array α) (p q : α → Bool) (h : ∀ a, p a = true → q a = true)
    (hp : xs.all p = true) : xs.all q = true := by
  rw [Array.all_eq_true] at hp ⊢
  intro i hi
  exact h _ (hp i hi)

/-- Typing under more fuel and in an extension of the cells. -/
theorem hasType_mono_both (prog : Program) {c c' : Array (Option Value)} (hc : Extends c c') :
    ∀ fuel fuel', fuel ≤ fuel' →
      (∀ ty v, hasType prog c fuel ty v = true → hasType prog c' fuel' ty v = true) ∧
      (∀ ty r, refHasType prog c fuel ty r = true → refHasType prog c' fuel' ty r = true)
  | 0, _, _ => ⟨fun _ _ h => by simp [hasType] at h, fun _ _ h => by simp [refHasType] at h⟩
  | fuel + 1, 0, hf => absurd hf (by omega)
  | fuel + 1, k + 1, hf => by
    obtain ⟨ih, ihr⟩ := hasType_mono_both prog hc fuel k (by omega)
    refine ⟨fun ty v h => ?_, fun ty r h => ?_⟩
    · unfold hasType at h ⊢
      split at h
      all_goals first
        | exact h
        | exact ihr _ _ h
        | (simp only [Bool.and_eq_true] at h ⊢
           exact ⟨h.1, all_zip_mono _ _ _ _ (fun _ _ => ih _ _) h.2⟩)
        | (simp only [Bool.and_eq_true] at h ⊢
           exact ⟨h.1, all_mono _ _ _ (fun _ => ih _ _) h.2⟩)
        | (split at h
           · simp only [Bool.and_eq_true] at h ⊢
             exact ⟨h.1, all_zip_mono _ _ _ _ (fun _ _ => ih _ _) h.2⟩
           · simp at h)
        | simp at h
    · unfold refHasType at h ⊢
      split at h
      · split at h
        · rename_i x hx
          rw [hc _ _ hx]
          simp only
          split at h
          · exact ih _ _ h
          · rfl
          · simp at h
        · rename_i hx
          rw [hc _ _ hx]
        · simp at h
      · exact h
      · exact h

theorem hasType_extends (prog : Program) {c c' : Array (Option Value)} (hc : Extends c c')
    {fuel fuel' : Nat} (hf : fuel ≤ fuel') {ty : TypeId} {v : Value}
    (h : hasType prog c fuel ty v = true) : hasType prog c' fuel' ty v = true :=
  (hasType_mono_both prog hc fuel fuel' hf).1 ty v h

theorem refHasType_extends (prog : Program) {c c' : Array (Option Value)} (hc : Extends c c')
    {fuel fuel' : Nat} (hf : fuel ≤ fuel') {ty : TypeId} {r : Ref}
    (h : refHasType prog c fuel ty r = true) : refHasType prog c' fuel' ty r = true :=
  (hasType_mono_both prog hc fuel fuel' hf).2 ty r h

/-- Typing at `typeFuel`, in an extension of the cells. -/
theorem hasType_typeFuel (prog : Program) {c c' : Array (Option Value)} (hc : Extends c c')
    {ty : TypeId} {v : Value} (h : hasType prog c (typeFuel prog c) ty v = true) :
    hasType prog c' (typeFuel prog c') ty v = true :=
  hasType_extends prog hc (typeFuel_mono prog hc) h

theorem refHasType_typeFuel (prog : Program) {c c' : Array (Option Value)} (hc : Extends c c')
    {ty : TypeId} {r : Ref} (h : refHasType prog c (typeFuel prog c) ty r = true) :
    refHasType prog c' (typeFuel prog c') ty r = true :=
  refHasType_extends prog hc (typeFuel_mono prog hc) h

theorem frameViolation_extends (prog : Program) {c c' : Array (Option Value)} (hc : Extends c c') :
    ∀ fuel fr, frameViolation prog c fuel fr = none → frameViolation prog c' fuel fr = none
  | 0, _, h => by simp [frameViolation] at h
  | fuel + 1, fr, h => by
    rw [frameViolation_eq_none] at h ⊢
    refine ⟨fun i x info hx hinfo => hasType_typeFuel prog hc (h.env i x info hx hinfo),
      fun i id info hr hinfo => ?_, fun copy hcopy => ?_, fun item hitem => ?_,
      fun e he => frameViolation_extends prog hc fuel _ (h.sessions e he)⟩
    · have := h.roots i id info hr hinfo
      unfold CellOk at this ⊢
      split at this
      · rename_i x hx
        rw [hc _ _ hx]
        exact hasType_typeFuel prog hc this
      · rename_i hx
        rw [hc _ _ hx]
        trivial
      · exact this.elim
    · obtain ⟨⟨x, hx, hty⟩, href⟩ := h.copies copy hcopy
      exact ⟨⟨x, hc _ _ hx, hasType_typeFuel prog hc hty⟩, refHasType_typeFuel prog hc href⟩
    · obtain ⟨hv, hr⟩ := h.work item hitem
      exact ⟨fun p hp => hasType_typeFuel prog hc (hv p hp),
        fun p hp => refHasType_typeFuel prog hc (hr p hp)⟩

theorem FrameOk.extends {prog : Program} {c c' : Array (Option Value)} (hc : Extends c c')
    {fuel : Nat} {fr : Frame} (h : FrameOk prog c fuel fr) : FrameOk prog c' fuel fr :=
  (frameViolation_eq_none _ _ _ _).1
    (frameViolation_extends prog hc _ _ ((frameViolation_eq_none _ _ _ _).2 h))

/-- A typed machine stays typed in an extension of its cells. -/
theorem violation_extends (prog : Program) {c c' : Array (Option Value)} (hc : Extends c c')
    {m : Machine} (h : Machine.violation prog c m = none) : Machine.violation prog c' m = none := by
  rw [violation_eq_none] at h ⊢
  exact fun fr hfr => (h fr hfr).extends hc

end Fe.Sem
