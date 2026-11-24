import Fe.Sem.Theory.StmtPreservation.Basic
import Fe.Sem.Theory.Store

/-!
# Typing in a larger store typing

Typing reads the store typing only through the type of a cell a reference names, so a value of a
type stays one when cells are added (`newCell`), and a frame stays typed when, moreover, every
cell holding a value still holds one (a lane copy's cell).
-/

namespace Fe.Sem

open Fe.IR Fe.Host

mutual

theorem frameViolation_ext (prog : Program) {st st' : InterpState} (hc : StoreExt st st') :
    ∀ fr, frameViolation prog st fr = none → frameViolation prog st' fr = none
  | fr@{ sessions := ⟨sessions⟩, .. }, h => by
    rw [frameViolation_eq_none] at h ⊢
    refine ⟨fun i x info hx hinfo => hasType_ext prog hc.1 _ _ _ (h.env i x info hx hinfo),
      fun i r info hr hinfo => refHasType_ext prog hc.1 (h.roots i r info hr hinfo),
      fun copy hcopy => ?_, fun item hitem => ?_,
      sessionsViolation_ext prog hc sessions h.sessions⟩
    · obtain ⟨hty, ⟨x, hx⟩, href⟩ := h.copies copy hcopy
      exact ⟨hc.1 _ _ hty, hc.2 _ _ hx, refHasType_ext prog hc.1 href⟩
    · obtain ⟨hv, hr⟩ := h.work item hitem
      exact ⟨fun p hp => hasType_ext prog hc.1 _ _ _ (hv p hp),
        fun p hp => refHasType_ext prog hc.1 (hr p hp)⟩

theorem sessionsViolation_ext (prog : Program) {st st' : InterpState} (hc : StoreExt st st') :
    ∀ l, sessionsViolation prog st l = none → sessionsViolation prog st' l = none
  | [], _ => rfl
  | (_, suspended, _) :: rest, h => by
    simp only [sessionsViolation, orElse_eq_none] at h ⊢
    exact ⟨h.1, frameViolation_ext prog hc suspended h.2.1, sessionsViolation_ext prog hc rest h.2.2⟩

end

theorem FrameOk.ext {prog : Program} {st st' : InterpState} (hc : StoreExt st st')
    {fr : Frame} (h : FrameOk prog st fr) : FrameOk prog st' fr :=
  (frameViolation_eq_none _ _ _).1
    (frameViolation_ext prog hc _ ((frameViolation_eq_none _ _ _).2 h))

/-- The state after `newCell ty v`. -/
def InterpState.withCell (st : InterpState) (ty : TypeId) (v : Option Value) : InterpState :=
  { st with cells := st.cells.push v, tys := st.tys.push ty }

theorem storeExt_withCell (st : InterpState) (ty : TypeId) (v : Option Value) : StoreExt st (st.withCell ty v) := by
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

end Fe.Sem
