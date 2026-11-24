import Fe.Sem.Typing
import Fe.Sem.Theory.Preservation

/-!
# Typing under a growing cell store

`CellsExtend cells cells'`: every cell of `cells` is in `cells'` with the same content.  New
cells (`newCell`) and writes into cells made since (the fresh cells `enter` and `materialize`
fill) extend the store.  Typing is monotone under extension and under more fuel: whatever is of
its type in `cells` is of it in `cells'` (`hasType_extend`), so a frame and a machine without a
violation keep none (`frameViolation_extend`, `violation_extend`).

Writes into cells that exist before do not extend the store, and typing is not monotone under
them in general, even when the value written is of the cell's type: a reference is typed by what
it reaches, at the type the reference claims, which the invariant does not tie to the type of the
place (see the report of `preserve-frames`).
-/

set_option linter.unusedSimpArgs false

namespace Fe.Sem.Frames

open Fe.IR

/-- Every cell of `cells` is in `cells'`, with the same content. -/
def CellsExtend (cells cells' : Array (Option Value)) : Prop :=
  ∀ (i : Nat) (c : Option Value), cells[i]? = some c → cells'[i]? = some c

namespace CellsExtend

theorem refl (cells : Array (Option Value)) : CellsExtend cells cells := fun _ _ h => h

theorem trans {a b c : Array (Option Value)} (h₁ : CellsExtend a b) (h₂ : CellsExtend b c) :
    CellsExtend a c := fun i x h => h₂ i x (h₁ i x h)

theorem push (cells : Array (Option Value)) (c : Option Value) :
    CellsExtend cells (cells.push c) := by
  intro i x h
  have hi : i < cells.size := by
    rcases Nat.lt_or_ge i cells.size with hi | hi
    · exact hi
    · simp [Array.getElem?_eq_none hi] at h
  rw [Array.getElem?_push_lt hi]; simpa [Array.getElem?_eq_getElem hi] using h

/-- Setting a cell past `cells`. -/
theorem set_ge {cells cells' : Array (Option Value)} (h : CellsExtend cells cells') (id : Nat)
    (hid : cells.size ≤ id) (x : Option Value) (hlt : id < cells'.size) :
    CellsExtend cells (cells'.set id x hlt) := by
  intro i c hc
  have hi : i < cells.size := by
    rcases Nat.lt_or_ge i cells.size with hi | hi
    · exact hi
    · simp [Array.getElem?_eq_none hi] at hc
  rw [Array.getElem?_set_ne hlt (by omega : id ≠ i)]
  exact h i c hc

theorem size_le {cells cells' : Array (Option Value)} (h : CellsExtend cells cells') :
    cells.size ≤ cells'.size := by
  rcases Nat.eq_zero_or_pos cells.size with h0 | hpos
  · omega
  · have := h (cells.size - 1) cells[cells.size - 1] (Array.getElem?_eq_getElem (by omega))
    have := (Array.getElem?_eq_some_iff.mp this).1
    omega

end CellsExtend

theorem typeFuel_mono (prog : Program) {cells cells' : Array (Option Value)}
    (h : CellsExtend cells cells') : typeFuel prog cells ≤ typeFuel prog cells' := by
  unfold typeFuel
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ h.size_le)

/-- `Array.all` of a weaker predicate. -/
theorem array_all_mono {α : Type} {xs : Array α} {p q : α → Bool} (h : ∀ x, p x = true → q x = true)
    (hp : xs.all p = true) : xs.all q = true := by
  rw [Array.all_eq_true] at hp ⊢
  intro i hi
  exact h _ (hp i hi)

mutual

theorem hasType_extend (prog : Program) {cells cells' : Array (Option Value)}
    (hc : CellsExtend cells cells') :
    ∀ (fuel fuel' : Nat) (ty : TypeId) (v : Value), fuel ≤ fuel' →
      hasType prog cells fuel ty v = true → hasType prog cells' fuel' ty v = true
  | 0, _, _, _, _, h => by simp [hasType] at h
  | fuel + 1, 0, _, _, hle, _ => by omega
  | fuel + 1, fuel' + 1, ty, v, hle, h => by
    have hle' : fuel ≤ fuel' := by omega
    have ih := hasType_extend prog hc fuel fuel'
    have ihr := refHasType_extend prog hc fuel fuel'
    unfold hasType at h ⊢
    cases hT : prog.types[ty]? with
    | none => simp [hT] at h
    | some info =>
      obtain ⟨_, kind, _⟩ := info
      cases kind <;> cases v <;> simp only [hT] at h ⊢ <;>
        (try simp only [Bool.and_eq_true] at h ⊢) <;> first
        | exact h
        | exact ihr _ _ hle' h
        | exact ⟨h.1, array_all_mono (fun _ hx => ih _ _ hle' hx) h.2⟩
        | (simp at h; done)
        | (split at h
           · simp only [Bool.and_eq_true] at h ⊢
             exact ⟨h.1, array_all_mono (fun _ hx => ih _ _ hle' hx) h.2⟩
           · simp at h)

theorem refHasType_extend (prog : Program) {cells cells' : Array (Option Value)}
    (hc : CellsExtend cells cells') :
    ∀ (fuel fuel' : Nat) (ty : TypeId) (r : Ref), fuel ≤ fuel' →
      refHasType prog cells fuel ty r = true → refHasType prog cells' fuel' ty r = true
  | 0, _, _, _, _, h => by simp [refHasType] at h
  | fuel + 1, 0, _, _, hle, _ => by omega
  | fuel + 1, fuel' + 1, ty, r, hle, h => by
    have hle' : fuel ≤ fuel' := by omega
    unfold refHasType at h ⊢
    cases r with
    | cell id path =>
      simp only at h ⊢
      cases hid : cells[id]? with
      | none => simp [hid] at h
      | some c =>
        rw [hc id c hid]
        rw [hid] at h
        cases c with
        | none => simp
        | some x =>
          simp only at h ⊢
          split at h <;> simp_all
          exact hasType_extend prog hc fuel fuel' _ _ hle' h
    | host => exact h
    | entryLane => exact h

end

/-! ## The violation of a frame, as propositions -/

/-- `v` is of type `ty` at the fuel of the store. -/
abbrev Typed (prog : Program) (cells : Array (Option Value)) (ty : TypeId) (v : Value) : Prop :=
  hasType prog cells (typeFuel prog cells) ty v = true

/-- `r` is a reference of type `ty` at the fuel of the store. -/
abbrev RefTyped (prog : Program) (cells : Array (Option Value)) (ty : TypeId) (r : Ref) : Prop :=
  refHasType prog cells (typeFuel prog cells) ty r = true

/-- Every value the frame defines is of its type (`EnvTyped` of `Preservation.lean`, restated
    here so that this file imports only `Typing`). -/
def EnvOk (prog : Program) (cells : Array (Option Value)) (fr : Frame) : Prop :=
  ∀ (i : Nat) x (info : ValueInfo), fr.env[i]? = some (some x) → fr.body.values[i]? = some info →
    Typed prog cells info.ty x

/-- Cell `id` exists and, if it holds a value, one of type `ty`. -/
def CellOk (prog : Program) (cells : Array (Option Value)) (id : Nat) (ty : TypeId) : Prop :=
  ∃ c, cells[id]? = some c ∧ ∀ x, c = some x → Typed prog cells ty x

/-- Every root of the frame that is a whole cell is a cell of the root's type. -/
def RootsOk (prog : Program) (cells : Array (Option Value)) (fr : Frame) : Prop :=
  ∀ (i id : Nat) (info : RootInfo), fr.roots[i]? = some (some (.cell id [])) →
    fr.body.roots[i]? = some info → CellOk prog cells id info.ty

/-- The lane copies `frameViolation` checks of a frame. -/
def checkedCopies (fr : Frame) : Array LaneCopy :=
  fr.borrows.map (·.2) ++ ((fr.pending.map (·.copies)).getD #[]) ++
    fr.sessions.flatMap (·.2.2) ++ workCopies fr.work

/-- A lane copy: its cell holds a value of its type, and its location is a reference of it. -/
def CopyOk (prog : Program) (cells : Array (Option Value)) (copy : LaneCopy) : Prop :=
  ∃ x, cells[copy.cell]? = some (some x) ∧ Typed prog cells copy.ty x ∧
    RefTyped prog cells copy.ty copy.loc

/-- The values and references a work item holds are of their types. -/
def ItemOk (prog : Program) (cells : Array (Option Value)) (fr : Frame) (item : Item) : Prop :=
  (∀ p ∈ itemValues prog fr item, Typed prog cells p.1 p.2) ∧
    ∀ p ∈ itemRefs item, RefTyped prog cells p.1 p.2

/-- The parts of `frameViolation` for one frame, its sessions' frames at `fuel`. -/
structure FrameOk (prog : Program) (cells : Array (Option Value)) (fuel : Nat) (fr : Frame) :
    Prop where
  env : EnvOk prog cells fr
  roots : RootsOk prog cells fr
  copies : ∀ copy ∈ checkedCopies fr, CopyOk prog cells copy
  work : ∀ item ∈ fr.work, ItemOk prog cells fr item
  sessions : ∀ e ∈ fr.sessions, frameViolation prog cells fuel e.2.1 = none

theorem zipIdx_forall {α β : Type} (xs : Array α) (p : α × Nat → Option β) :
    (∀ x ∈ xs.zipIdx, p x = none) ↔ ∀ (i : Nat) a, xs[i]? = some a → p (a, i) = none := by
  constructor
  · intro h i a hi
    exact h (a, i) (Array.mem_zipIdx_iff_getElem?.mpr hi)
  · intro h x hx
    exact h x.2 x.1 (Array.mem_zipIdx_iff_getElem?.mp hx)

theorem cell_none_iff (prog : Program) (cells : Array (Option Value)) (fr : Frame) (what : String)
    (id : Nat) (ty : TypeId) :
    (match cells[id]? with
      | some (some x) =>
        if hasType prog cells (typeFuel prog cells) ty x = true then none
        else some s!"f{fr.func}: {what} holds {repr x}, no {ty}"
      | some none => none
      | none => some s!"f{fr.func}: {what} is no cell") = none ↔ CellOk prog cells id ty := by
  unfold CellOk
  cases h : cells[id]? with
  | none => simp
  | some c =>
    cases c with
    | none => simp
    | some x => by_cases hx : hasType prog cells (typeFuel prog cells) ty x = true <;> simp [hx, Typed]

theorem frameViolation_succ_none_iff (prog : Program) (cells : Array (Option Value)) (fuel : Nat)
    (fr : Frame) : frameViolation prog cells (fuel + 1) fr = none ↔ FrameOk prog cells fuel fr := by
  unfold frameViolation
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff,
    Array.findSome?_eq_none_iff, List.findSome?_eq_none_iff, zipIdx_forall]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, h5⟩
    · intro i x info he hv
      have := h1 i (some x, info) (Array.getElem?_zip_eq_some.mpr ⟨he, hv⟩)
      simpa using this
    · intro i id info hr hi
      have := h2 i (some (.cell id []), info) (Array.getElem?_zip_eq_some.mpr ⟨hr, hi⟩)
      cases hc : cells[id]? with
      | none => simp [hc] at this
      | some c =>
        refine ⟨c, hc, ?_⟩
        rintro x rfl
        simpa [hc] using this
    · intro copy hm
      have := h3 copy hm
      cases hc : cells[copy.cell]? with
      | none => simp [hc] at this
      | some c =>
        cases c with
        | none => simp [hc] at this
        | some x =>
          simp [hc] at this
          exact ⟨x, hc, this.1, this.2⟩
    · intro item hm
      have := h4 item hm
      exact ⟨fun p hp => by simpa using this.1 p hp, fun p hp => by simpa using this.2 p hp⟩
  · intro hok
    refine ⟨?_, ?_, ?_, ?_, hok.sessions⟩
    · rintro i ⟨o, info⟩ ha
      obtain ⟨he, hv⟩ := Array.getElem?_zip_eq_some.mp ha
      rcases o with _ | x
      · simp
      · simp [hok.env i x info he hv]
    · rintro i ⟨o, info⟩ ha
      obtain ⟨hr, hi⟩ := Array.getElem?_zip_eq_some.mp ha
      rcases o with _ | r
      · simp
      · cases r with
        | cell id path =>
          cases path with
          | nil =>
            obtain ⟨c, hc, hx⟩ := hok.roots i id info hr hi
            cases c with
            | none => simp [hc]
            | some x => simp [hc, hx x rfl]
          | cons => simp
        | host => simp
        | entryLane => simp
    · intro copy hm
      obtain ⟨x, hc, h1, h2⟩ := hok.copies copy hm
      simp [hc, h1, h2]
    · intro item hm
      have := hok.work item hm
      exact ⟨fun p hp => by simp [this.1 p hp], fun p hp => by simp [this.2 p hp]⟩

theorem frameViolation_zero (prog : Program) (cells : Array (Option Value)) (fr : Frame) :
    frameViolation prog cells 0 fr ≠ none := by
  simp [frameViolation]

/-! ## Monotonicity under extension -/

section
variable {prog : Program} {cells cells' : Array (Option Value)}

theorem Typed.extend (hc : CellsExtend cells cells') {ty : TypeId} {v : Value}
    (h : Typed prog cells ty v) : Typed prog cells' ty v :=
  hasType_extend prog hc _ _ _ _ (typeFuel_mono prog hc) h

theorem RefTyped.extend (hc : CellsExtend cells cells') {ty : TypeId} {r : Ref}
    (h : RefTyped prog cells ty r) : RefTyped prog cells' ty r :=
  refHasType_extend prog hc _ _ _ _ (typeFuel_mono prog hc) h

theorem EnvOk.extend (hc : CellsExtend cells cells') {fr : Frame} (h : EnvOk prog cells fr) :
    EnvOk prog cells' fr := fun i x info he hv => (h i x info he hv).extend hc

theorem CellOk.extend (hc : CellsExtend cells cells') {id : Nat} {ty : TypeId}
    (h : CellOk prog cells id ty) : CellOk prog cells' id ty := by
  obtain ⟨c, hcell, hx⟩ := h
  exact ⟨c, hc _ _ hcell, fun x hx' => (hx x hx').extend hc⟩

theorem RootsOk.extend (hc : CellsExtend cells cells') {fr : Frame} (h : RootsOk prog cells fr) :
    RootsOk prog cells' fr := fun i id info hr hi => (h i id info hr hi).extend hc

theorem CopyOk.extend (hc : CellsExtend cells cells') {copy : LaneCopy}
    (h : CopyOk prog cells copy) : CopyOk prog cells' copy := by
  obtain ⟨x, hcell, h1, h2⟩ := h
  exact ⟨x, hc _ _ hcell, h1.extend hc, h2.extend hc⟩

theorem ItemOk.extend (hc : CellsExtend cells cells') {fr : Frame} {item : Item}
    (h : ItemOk prog cells fr item) : ItemOk prog cells' fr item :=
  ⟨fun p hp => (h.1 p hp).extend hc, fun p hp => (h.2 p hp).extend hc⟩

end

/-- A frame without a violation keeps none when the store is extended. -/
theorem frameViolation_extend (prog : Program) {cells cells' : Array (Option Value)}
    (hc : CellsExtend cells cells') :
    ∀ (fuel : Nat) (fr : Frame), frameViolation prog cells fuel fr = none →
      frameViolation prog cells' fuel fr = none
  | 0, fr, h => absurd h (frameViolation_zero _ _ _)
  | fuel + 1, fr, h => by
    rw [frameViolation_succ_none_iff] at h ⊢
    exact ⟨h.env.extend hc, h.roots.extend hc, fun c hm => (h.copies c hm).extend hc,
      fun i hm => (h.work i hm).extend hc,
      fun e hm => frameViolation_extend prog hc fuel e.2.1 (h.sessions e hm)⟩

theorem violation_none_iff (prog : Program) (cells : Array (Option Value)) (m : Machine) :
    Machine.violation prog cells m = none ↔
      ∀ fr ∈ m.frames, frameViolation prog cells 1024 fr = none := by
  simp [Machine.violation, List.findSome?_eq_none_iff]

/-- A machine without a violation keeps none when the store is extended. -/
theorem violation_extend (prog : Program) {cells cells' : Array (Option Value)}
    (hc : CellsExtend cells cells') (m : Machine) (h : Machine.violation prog cells m = none) :
    Machine.violation prog cells' m = none := by
  rw [violation_none_iff] at h ⊢
  exact fun fr hm => frameViolation_extend prog hc _ fr (h fr hm)

/-- `Machine.violation` of a stack. -/
theorem violation_cons (prog : Program) (cells : Array (Option Value)) (fr : Frame)
    (rest : List Frame) :
    Machine.violation prog cells { frames := fr :: rest } = none ↔
      frameViolation prog cells 1024 fr = none ∧ Machine.violation prog cells { frames := rest } = none := by
  simp [violation_none_iff]

/-! ## The cell operations -/

section
variable {ρ σ : Type}

/-- `newCell` pushes its content and returns the new cell's number. -/
theorem newCell_run (c : Option Value) (st : InterpState) (r : ρ) (s : σ) (id : Nat)
    (st' : InterpState) (s' : σ) (h : runI (newCell c) st r s = some (.ok (.ok (id, st'), s'))) :
    id = st.cells.size ∧ st'.cells = st.cells.push c ∧ s' = s := by
  simp [runI, newCell, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set,
    bind, StateT.bind, pure, StateT.pure, ExceptT.pure, ExceptT.mk, StateT.run, ExceptT.run,
    ReaderT.run, ExceptT.bind, ExceptT.bindCont, ReaderT.bind, ReaderT.pure, Option.bind,
    liftM, monadLift, MonadLift.monadLift, StateT.lift, ExceptT.lift] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

/-- A write of a whole value sets the cell, which exists. -/
theorem writeCell_whole_run (id : Nat) (x : Value) (st : InterpState) (r : ρ) (s : σ)
    (st' : InterpState) (s' : σ) (u : Unit)
    (h : runI (writeCell id [] x) st r s = some (.ok (.ok (u, st'), s'))) :
    ∃ hid : id < st.cells.size, st'.cells = st.cells.set id (some x) hid ∧ s' = s := by
  unfold writeCell at h
  by_cases hid : id < st.cells.size
  · refine ⟨hid, ?_⟩
    cases hc : st.cells[id] with
    | none =>
      simp [runI, hid, hc, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set,
        bind, StateT.bind, pure, StateT.pure, ExceptT.pure, ExceptT.mk, StateT.run, ExceptT.run,
        ReaderT.run, ExceptT.bind, ExceptT.bindCont, ReaderT.bind, ReaderT.pure, Option.bind] at h
      obtain ⟨⟨-, rfl⟩, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    | some v =>
      simp [runI, hid, hc, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set,
        bind, StateT.bind, pure, StateT.pure, ExceptT.pure, ExceptT.mk, StateT.run, ExceptT.run,
        ReaderT.run, ExceptT.bind, ExceptT.bindCont, ReaderT.bind, ReaderT.pure, Option.bind,
        Value.set, expect] at h
      obtain ⟨⟨-, rfl⟩, rfl⟩ := h
      exact ⟨rfl, rfl⟩
  · simp [runI, hid, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set,
      bind, StateT.bind, pure, StateT.pure, ExceptT.pure, ExceptT.mk, StateT.run, ExceptT.run,
      ReaderT.run, ExceptT.bind, ExceptT.bindCont, ReaderT.bind, ReaderT.pure, Option.bind,
      malformed, throwThe, MonadExceptOf.throw, throw, StateT.lift, ExceptT.lift] at h

theorem newCell_extend (c : Option Value) (st : InterpState) (r : ρ) (s : σ) (id : Nat)
    (st' : InterpState) (s' : σ) (h : runI (newCell c) st r s = some (.ok (.ok (id, st'), s'))) :
    CellsExtend st.cells st'.cells := by
  obtain ⟨-, h, -⟩ := newCell_run c st r s id st' s' h
  rw [h]; exact CellsExtend.push _ _

end

/-- More fuel keeps a frame without a violation: the fuel bounds only how deep sessions nest. -/
theorem frameViolation_fuel_succ (prog : Program) (cells : Array (Option Value)) :
    ∀ (fuel : Nat) (fr : Frame), frameViolation prog cells fuel fr = none →
      frameViolation prog cells (fuel + 1) fr = none
  | 0, fr, h => absurd h (frameViolation_zero _ _ _)
  | fuel + 1, fr, h => by
    rw [frameViolation_succ_none_iff] at h ⊢
    exact { h with sessions := fun e he => frameViolation_fuel_succ prog cells fuel e.2.1 (h.sessions e he) }

theorem frameViolation_fuel_mono (prog : Program) (cells : Array (Option Value)) {fuel fuel' : Nat}
    (hle : fuel ≤ fuel') (fr : Frame) (h : frameViolation prog cells fuel fr = none) :
    frameViolation prog cells fuel' fr = none := by
  induction hle with
  | refl => exact h
  | step _ ih => exact frameViolation_fuel_succ prog cells _ fr ih
