import Fe.Sem.Theory.StmtPreservation.Basic

/-!
# Typing in a larger store typing

Typing reads the store typing only through the type of a cell a reference names, so a value of a
type stays one when cells are added (`newCell`), and a frame stays typed when, moreover, every
cell holding a value still holds one (a lane copy's cell).
-/

namespace Fe.Sem

open Fe.IR Fe.Host

/-- `tys'` gives every cell of `tys` the same type. -/
def TysExt (tys tys' : Array TypeId) : Prop :=
  ∀ (id : Nat) (ty : TypeId), tys[id]? = some ty → tys'[id]? = some ty

theorem TysExt.refl (tys : Array TypeId) : TysExt tys tys := fun _ _ h => h

theorem TysExt.trans {a b c : Array TypeId} (h₁ : TysExt a b) (h₂ : TysExt b c) : TysExt a c :=
  fun id ty h => h₂ id ty (h₁ id ty h)

theorem TysExt.push (tys : Array TypeId) (ty : TypeId) : TysExt tys (tys.push ty) := by
  intro id t h
  rw [Array.getElem?_push]
  have : id < tys.size := (Array.getElem?_eq_some_iff.mp h).1
  simp only [show id ≠ tys.size from Nat.ne_of_lt this, ↓reduceIte]
  exact h

/-- `st'` gives every cell of `st` the same type, and every cell of `st` that holds a value
    holds one in `st'`. -/
def StoreExt (st st' : InterpState) : Prop :=
  TysExt st.tys st'.tys ∧
    ∀ (id : Nat) x, st.cells[id]? = some (some x) → ∃ y, st'.cells[id]? = some (some y)

theorem StoreExt.refl (st : InterpState) : StoreExt st st :=
  ⟨TysExt.refl _, fun _ x h => ⟨x, h⟩⟩

theorem StoreExt.trans {a b c : InterpState} (h₁ : StoreExt a b) (h₂ : StoreExt b c) :
    StoreExt a c :=
  ⟨h₁.1.trans h₂.1, fun id x h => by
    obtain ⟨y, hy⟩ := h₁.2 id x h
    exact h₂.2 id y hy⟩

theorem refHasType_ext (prog : Program) {tys tys' : Array TypeId} (h : TysExt tys tys')
    {ty : TypeId} {r : Ref} (hr : refHasType prog tys ty r = true) :
    refHasType prog tys' ty r = true := by
  cases r with
  | cell id path =>
    simp only [refHasType] at hr ⊢
    cases ht : tys[id]? with
    | none => simp [ht] at hr
    | some t => rw [ht] at hr; rw [h id t ht]; exact hr
  | host => exact hr
  | entryLane => exact hr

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

theorem hasType_ext (prog : Program) {tys tys' : Array TypeId} (h : TysExt tys tys') :
    ∀ (fuel : Nat) (ty : TypeId) (v : Value), hasType prog tys fuel ty v = true →
      hasType prog tys' fuel ty v = true
  | 0, _, _, hv => by simp [hasType] at hv
  | fuel + 1, ty, v, hv => by
    have ih := hasType_ext prog h fuel
    unfold hasType at hv ⊢
    split at hv
    all_goals first
      | exact hv
      | exact refHasType_ext prog h hv
      | (simp only [Bool.and_eq_true] at hv ⊢
         exact ⟨hv.1, all_zip_mono _ _ _ _ (fun _ _ => ih _ _) hv.2⟩)
      | (simp only [Bool.and_eq_true] at hv ⊢
         exact ⟨hv.1, all_mono _ _ _ (fun _ => ih _ _) hv.2⟩)
      | (split at hv
         · simp only [Bool.and_eq_true] at hv ⊢
           exact ⟨hv.1, all_zip_mono _ _ _ _ (fun _ _ => ih _ _) hv.2⟩
         · simp at hv)
      | simp at hv

theorem frameViolation_ext (prog : Program) {st st' : InterpState} (hc : StoreExt st st') :
    ∀ fuel fr, frameViolation prog st fuel fr = none → frameViolation prog st' fuel fr = none
  | 0, _, h => by simp [frameViolation] at h
  | fuel + 1, fr, h => by
    rw [frameViolation_eq_none] at h ⊢
    refine ⟨fun i x info hx hinfo => hasType_ext prog hc.1 _ _ _ (h.env i x info hx hinfo),
      fun i r info hr hinfo => refHasType_ext prog hc.1 (h.roots i r info hr hinfo),
      fun copy hcopy => ?_, fun item hitem => ?_,
      fun e he => frameViolation_ext prog hc fuel _ (h.sessions e he)⟩
    · obtain ⟨hty, ⟨x, hx⟩, href⟩ := h.copies copy hcopy
      exact ⟨hc.1 _ _ hty, hc.2 _ _ hx, refHasType_ext prog hc.1 href⟩
    · obtain ⟨hv, hr⟩ := h.work item hitem
      exact ⟨fun p hp => hasType_ext prog hc.1 _ _ _ (hv p hp),
        fun p hp => refHasType_ext prog hc.1 (hr p hp)⟩

theorem FrameOk.ext {prog : Program} {st st' : InterpState} (hc : StoreExt st st')
    {fuel : Nat} {fr : Frame} (h : FrameOk prog st fuel fr) : FrameOk prog st' fuel fr :=
  (frameViolation_eq_none _ _ _ _).1
    (frameViolation_ext prog hc _ _ ((frameViolation_eq_none _ _ _ _).2 h))

/-- The state after `newCell ty v`. -/
def InterpState.withCell (st : InterpState) (ty : TypeId) (v : Option Value) : InterpState :=
  { st with cells := st.cells.push v, tys := st.tys.push ty }

theorem storeExt_withCell (st : InterpState) (ty : TypeId) (v : Option Value)
    (hs : st.tys.size = st.cells.size) : StoreExt st (st.withCell ty v) := by
  refine ⟨TysExt.push _ _, fun id x h => ⟨x, ?_⟩⟩
  simp only [InterpState.withCell, Array.getElem?_push]
  have : id < st.cells.size := (Array.getElem?_eq_some_iff.mp h).1
  simp only [show id ≠ st.cells.size from Nat.ne_of_lt this, ↓reduceIte]
  exact h

/-- A new cell of `ty` holding nothing or a value of `ty` keeps the cells typed. -/
theorem cellsOk_withCell {prog : Program} {st : InterpState} (h : CellsOk prog st) (ty : TypeId)
    (v : Option Value)
    (hv : ∀ x, v = some x → hasType prog st.tys (typeFuel prog) ty x = true) :
    CellsOk prog (st.withCell ty v) := by
  refine ⟨by simp [InterpState.withCell, h.1], fun id x t hx ht => ?_⟩
  simp only [InterpState.withCell, Array.getElem?_push] at hx ht ⊢
  rw [h.1] at ht
  split at hx
  · rename_i hid
    simp only [hid, ↓reduceIte, Option.some.injEq] at hx ht
    subst ht
    exact hasType_ext prog (TysExt.push _ _) _ _ _ (hv x hx)
  · rename_i hid
    simp only [hid, ↓reduceIte] at ht
    exact hasType_ext prog (TysExt.push _ _) _ _ _ (h.2 id x t hx ht)

/-- A typed machine stays typed in an extension of its store whose cells are typed. -/
theorem violation_ext (prog : Program) {st st' : InterpState} (hc : StoreExt st st')
    (hcells : CellsOk prog st') {m : Machine} (h : Machine.violation prog st m = none) :
    Machine.violation prog st' m = none := by
  rw [violation_eq_none] at h ⊢
  exact ⟨hcells, fun fr hfr => (h.2 fr hfr).ext hc⟩

end Fe.Sem
