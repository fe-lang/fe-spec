import Fe.Sem.Typing
import Fe.Sem.Theory.Preservation

/-!
# Typing under a growing store

With the store typing, a value's typing reads only the cells' types (`InterpState.tys`), and a
frame's reads besides only whether a lane copy's cell holds a value.  `StoreExtend st st'`: every
cell's type stays, and every cell that holds a value still holds one.  New cells (`newCell`) and
writes into cells extend the store; typing is monotone under extension (`hasType_extend`,
`frameViolation_extend`).  What a write must keep besides is the store's own check,
`cellViolation`: every cell holds nothing or a value of its type (`CellsOk`).
-/

set_option linter.unusedSimpArgs false

namespace Fe.Sem.Frames

open Fe.IR

/-- Every cell type of `tys` is in `tys'`. -/
def TysExtend (tys tys' : Array TypeId) : Prop :=
  ∀ (i : Nat) (ty : TypeId), tys[i]? = some ty → tys'[i]? = some ty

/-- Cell types stay, and cells holding a value still hold one. -/
def StoreExtend (st st' : InterpState) : Prop :=
  TysExtend st.tys st'.tys ∧
    ∀ (i : Nat) (x : Value), st.cells[i]? = some (some x) → ∃ y, st'.cells[i]? = some (some y)

theorem TysExtend.refl (tys : Array TypeId) : TysExtend tys tys := fun _ _ h => h

theorem TysExtend.trans {a b c : Array TypeId} (h₁ : TysExtend a b) (h₂ : TysExtend b c) :
    TysExtend a c := fun i x h => h₂ i x (h₁ i x h)

theorem TysExtend.push (tys : Array TypeId) (ty : TypeId) : TysExtend tys (tys.push ty) := by
  intro i x h
  have hi : i < tys.size := (Array.getElem?_eq_some_iff.mp h).1
  rw [Array.getElem?_push_lt hi]; simpa [Array.getElem?_eq_getElem hi] using h

theorem StoreExtend.refl (st : InterpState) : StoreExtend st st :=
  ⟨TysExtend.refl _, fun _ x h => ⟨x, h⟩⟩

theorem StoreExtend.trans {a b c : InterpState} (h₁ : StoreExtend a b) (h₂ : StoreExtend b c) :
    StoreExtend a c :=
  ⟨h₁.1.trans h₂.1, fun i x h => by
    obtain ⟨y, hy⟩ := h₁.2 i x h
    exact h₂.2 i y hy⟩

/-! ## Monotonicity of typing -/

theorem refHasType_extend (prog : Program) {tys tys' : Array TypeId} (h : TysExtend tys tys')
    (ty : TypeId) (r : Ref) (hr : refHasType prog tys ty r = true) :
    refHasType prog tys' ty r = true := by
  cases r with
  | cell id path =>
    simp only [refHasType] at hr ⊢
    cases ht : tys[id]? with
    | none => simp [ht] at hr
    | some t => simp only [ht] at hr; rw [h id t ht]; exact hr
  | host => exact hr
  | entryLane => exact hr

/-- `Array.all` of a weaker predicate. -/
theorem array_all_mono {α : Type} {xs : Array α} {p q : α → Bool} (h : ∀ x, p x = true → q x = true)
    (hp : xs.all p = true) : xs.all q = true := by
  rw [Array.all_eq_true] at hp ⊢
  intro i hi
  exact h _ (hp i hi)

theorem hasType_extend (prog : Program) {tys tys' : Array TypeId} (htys : TysExtend tys tys') :
    ∀ (fuel : Nat) (ty : TypeId) (v : Value),
      hasType prog tys fuel ty v = true → hasType prog tys' fuel ty v = true
  | 0, _, _, h => by simp [hasType] at h
  | fuel + 1, ty, v, h => by
    have ih := hasType_extend prog htys fuel
    unfold hasType at h ⊢
    cases hT : prog.types[ty]? with
    | none => simp [hT] at h
    | some info =>
      obtain ⟨_, kind, _⟩ := info
      cases kind <;> cases v <;> simp only [hT] at h ⊢ <;>
        (try simp only [Bool.and_eq_true] at h ⊢) <;> first
        | exact h
        | exact refHasType_extend prog htys _ _ h
        | exact ⟨h.1, array_all_mono (fun _ hx => ih _ _ hx) h.2⟩
        | (simp at h; done)
        | (split at h
           · simp only [Bool.and_eq_true] at h ⊢
             exact ⟨h.1, array_all_mono (fun _ hx => ih _ _ hx) h.2⟩
           · simp at h)

/-! ## The violation of a frame, as propositions -/

/-- `v` is of type `ty` in the store typing `tys`. -/
abbrev Typed (prog : Program) (tys : Array TypeId) (ty : TypeId) (v : Value) : Prop :=
  hasType prog tys (typeFuel prog) ty v = true

/-- `r` is a reference of type `ty` in the store typing `tys`. -/
abbrev RefTyped (prog : Program) (tys : Array TypeId) (ty : TypeId) (r : Ref) : Prop :=
  refHasType prog tys ty r = true

theorem Typed.extend {prog : Program} {tys tys' : Array TypeId} (h : TysExtend tys tys')
    {ty : TypeId} {v : Value} (hv : Typed prog tys ty v) : Typed prog tys' ty v :=
  hasType_extend prog h _ _ _ hv

theorem RefTyped.extend {prog : Program} {tys tys' : Array TypeId} (h : TysExtend tys tys')
    {ty : TypeId} {r : Ref} (hr : RefTyped prog tys ty r) : RefTyped prog tys' ty r :=
  refHasType_extend prog h _ _ hr

/-- Every value the frame defines is of its type. -/
def EnvOk (prog : Program) (tys : Array TypeId) (fr : Frame) : Prop :=
  ∀ (i : Nat) x (info : ValueInfo), fr.env[i]? = some (some x) → fr.body.values[i]? = some info →
    Typed prog tys info.ty x

/-- Every root of the frame is a reference of the root's type. -/
def RootsOk (prog : Program) (tys : Array TypeId) (fr : Frame) : Prop :=
  ∀ (i : Nat) (r : Ref) (info : RootInfo), fr.roots[i]? = some (some r) →
    fr.body.roots[i]? = some info → RefTyped prog tys info.ty r

/-- The lane copies `frameViolation` checks of a frame. -/
def checkedCopies (fr : Frame) : Array LaneCopy :=
  fr.borrows.map (·.2) ++ ((fr.pending.map (·.copies)).getD #[]) ++
    fr.sessions.flatMap (·.2.2) ++ workCopies fr.work

/-- A lane copy: its cell is of its type and holds a value, and its location is a reference of
    its type. -/
def CopyOk (prog : Program) (st : InterpState) (copy : LaneCopy) : Prop :=
  st.tys[copy.cell]? = some copy.ty ∧ (∃ x, st.cells[copy.cell]? = some (some x)) ∧
    RefTyped prog st.tys copy.ty copy.loc

/-- The values and references a work item holds are of their types. -/
def ItemOk (prog : Program) (tys : Array TypeId) (fr : Frame) (item : Item) : Prop :=
  (∀ p ∈ itemValues prog fr item, Typed prog tys p.1 p.2) ∧
    ∀ p ∈ itemRefs prog item, RefTyped prog tys p.1 p.2

/-- The parts of `frameViolation` for one frame; its sessions' frames are of their shape and
    have no violation. -/
structure FrameOk (prog : Program) (st : InterpState) (fr : Frame) : Prop where
  env : EnvOk prog st.tys fr
  roots : RootsOk prog st.tys fr
  copies : ∀ copy ∈ checkedCopies fr, CopyOk prog st copy
  work : ∀ item ∈ fr.work, ItemOk prog st.tys fr item
  sessions : ∀ e ∈ fr.sessions,
    frameShapeViolation false e.2.1 = none ∧ frameViolation prog st e.2.1 = none

theorem zipIdx_forall {α β : Type} (xs : Array α) (p : α × Nat → Option β) :
    (∀ x ∈ xs.zipIdx, p x = none) ↔ ∀ (i : Nat) a, xs[i]? = some a → p (a, i) = none := by
  constructor
  · intro h i a hi
    exact h (a, i) (Array.mem_zipIdx_iff_getElem?.mpr hi)
  · intro h x hx
    exact h x.2 x.1 (Array.mem_zipIdx_iff_getElem?.mp hx)

theorem sessionsViolation_none_iff (prog : Program) (st : InterpState) :
    ∀ l : List (ValueId × Frame × Array LaneCopy), sessionsViolation prog st l = none ↔
      ∀ e ∈ l, frameShapeViolation false e.2.1 = none ∧ frameViolation prog st e.2.1 = none
  | [] => by simp [sessionsViolation]
  | e :: l => by
    rw [sessionsViolation.eq_2, List.forall_mem_cons, ← sessionsViolation_none_iff prog st l]
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff, and_assoc]

theorem frameViolation_none_iff (prog : Program) (st : InterpState)
    (fr : Frame) : frameViolation prog st fr = none ↔ FrameOk prog st fr := by
  obtain ⟨func, body, block, stmt, env, roots, borrows, pending, ⟨sessions⟩, work, flags⟩ := fr
  rw [frameViolation.eq_1]
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff,
    Array.findSome?_eq_none_iff, List.findSome?_eq_none_iff, zipIdx_forall,
    sessionsViolation_none_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, fun e he => h5 e (Array.mem_def.mp he)⟩
    · intro i x info he hv
      have := h1 i (some x, info) (Array.getElem?_zip_eq_some.mpr ⟨he, hv⟩)
      simpa using this
    · intro i r info hr hi
      have := h2 i (some r, info) (Array.getElem?_zip_eq_some.mpr ⟨hr, hi⟩)
      simpa using this
    · intro copy hm
      have := h3 copy hm
      cases ht : st.tys[copy.cell]? with
      | none => simp [ht] at this
      | some ty =>
        cases hc : st.cells[copy.cell]? with
        | none => simp [ht, hc] at this
        | some c =>
          cases c with
          | none => simp [ht, hc] at this
          | some x =>
            simp only [ht, hc] at this
            by_cases hty : ty = copy.ty
            · subst hty
              refine ⟨ht, ⟨x, hc⟩, ?_⟩
              simpa using this
            · simp [hty] at this
    · intro item hm
      have := h4 item hm
      exact ⟨fun p hp => by simpa using this.1 p hp, fun p hp => by simpa using this.2 p hp⟩
  · intro hok
    refine ⟨?_, ?_, ?_, ?_, fun e he => hok.sessions e (Array.mem_def.mpr he)⟩
    · rintro i ⟨o, info⟩ ha
      obtain ⟨he, hv⟩ := Array.getElem?_zip_eq_some.mp ha
      rcases o with _ | x
      · simp
      · simp [hok.env i x info he hv]
    · rintro i ⟨o, info⟩ ha
      obtain ⟨hr, hi⟩ := Array.getElem?_zip_eq_some.mp ha
      rcases o with _ | r
      · simp
      · simp [hok.roots i r info hr hi]
    · intro copy hm
      obtain ⟨ht, ⟨x, hc⟩, hr⟩ := hok.copies copy hm
      simp [ht, hc, hr]
    · intro item hm
      have := hok.work item hm
      exact ⟨fun p hp => by simp [this.1 p hp], fun p hp => by simp [this.2 p hp]⟩

theorem sessionsOfProgram_iff (prog : Program) :
    ∀ l : List (ValueId × Frame × Array LaneCopy),
      Frame.sessionsOfProgram prog l ↔ ∀ e ∈ l, Frame.ofProgram prog e.2.1
  | [] => by simp [Frame.sessionsOfProgram]
  | e :: l => by
    rw [Frame.sessionsOfProgram.eq_2, List.forall_mem_cons, sessionsOfProgram_iff prog l]

/-- `Frame.ofProgram`, unfolded: the frame runs its function's body, and so does every frame
    suspended in its sessions. -/
theorem ofProgram_iff (prog : Program) (fr : Frame) : Frame.ofProgram prog fr ↔
    (∃ f owner projection dropImpl result, prog.funcs[fr.func]? = some f ∧
      f.kind = .body owner projection dropImpl result fr.body) ∧
      ∀ e ∈ fr.sessions, Frame.ofProgram prog e.2.1 := by
  obtain ⟨func, body, block, stmt, env, roots, borrows, pending, ⟨sessions⟩, work, flags⟩ := fr
  rw [Frame.ofProgram.eq_1, sessionsOfProgram_iff]
  simp only [Array.mem_def]

/-! ## Monotonicity under extension -/

section
variable {prog : Program} {st st' : InterpState}

theorem EnvOk.extend (hc : TysExtend st.tys st'.tys) {fr : Frame} (h : EnvOk prog st.tys fr) :
    EnvOk prog st'.tys fr := fun i x info he hv => (h i x info he hv).extend hc

theorem RootsOk.extend (hc : TysExtend st.tys st'.tys) {fr : Frame} (h : RootsOk prog st.tys fr) :
    RootsOk prog st'.tys fr := fun i r info hr hi => (h i r info hr hi).extend hc

theorem CopyOk.extend (hc : StoreExtend st st') {copy : LaneCopy}
    (h : CopyOk prog st copy) : CopyOk prog st' copy := by
  obtain ⟨h1, ⟨x, h2⟩, h3⟩ := h
  exact ⟨hc.1 _ _ h1, hc.2 _ _ h2, h3.extend hc.1⟩

theorem ItemOk.extend (hc : TysExtend st.tys st'.tys) {fr : Frame} {item : Item}
    (h : ItemOk prog st.tys fr item) : ItemOk prog st'.tys fr item :=
  ⟨fun p hp => (h.1 p hp).extend hc, fun p hp => (h.2 p hp).extend hc⟩

end

/-- A frame without a violation keeps none when the store is extended. -/
theorem frameViolation_extend (prog : Program) {st st' : InterpState} (hc : StoreExtend st st')
    (fr : Frame) (h : frameViolation prog st fr = none) : frameViolation prog st' fr = none := by
  rw [frameViolation_none_iff] at h ⊢
  exact ⟨h.env.extend hc.1, h.roots.extend hc.1, fun c hm => (h.copies c hm).extend hc,
    fun i hm => (h.work i hm).extend hc.1,
    fun e hm => ⟨(h.sessions e hm).1, frameViolation_extend prog hc e.2.1 (h.sessions e hm).2⟩⟩
termination_by sizeOf fr
decreasing_by
  obtain ⟨func, body, block, stmt, env, roots, borrows, pending, ⟨sessions⟩, work, flags⟩ := fr
  obtain ⟨id, sub, cs⟩ := e
  have : sizeOf (id, sub, cs) < sizeOf sessions := List.sizeOf_lt_of_mem (Array.mem_def.mp hm)
  simp_wf
  simp only [Prod.mk.sizeOf_spec] at this
  omega

/-! ## The store's own check -/

/-- The cells and their types are in step, and every cell holding a value holds one of its
    type: `cellViolation`'s check. -/
def CellsOk (prog : Program) (st : InterpState) : Prop :=
  st.tys.size = st.cells.size ∧
    ∀ (i : Nat) (x : Value) (ty : TypeId), st.cells[i]? = some (some x) → st.tys[i]? = some ty →
      Typed prog st.tys ty x

theorem cellViolation_none_iff (prog : Program) (st : InterpState) :
    cellViolation prog st = none ↔ CellsOk prog st := by
  unfold cellViolation CellsOk
  by_cases hs : st.tys.size = st.cells.size
  · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and,
      Array.findSome?_eq_none_iff, zipIdx_forall]
    constructor
    · intro h i x ty hx ht
      have := h i (some x, ty) (Array.getElem?_zip_eq_some.mpr ⟨hx, ht⟩)
      simpa using this
    · rintro h i ⟨o, ty⟩ ha
      obtain ⟨hx, ht⟩ := Array.getElem?_zip_eq_some.mp ha
      rcases o with _ | x
      · simp
      · simp [h i x ty hx ht]
  · have : (st.tys.size != st.cells.size) = true := by simpa using hs
    simp [this, hs]

/-- The typing part of `Machine.violation`: the store's check, and every frame without a
    violation (the machine's shape, `frameShapeViolation` and the waiting callers, is apart). -/
def Typing (prog : Program) (st : InterpState) (m : Machine) : Prop :=
  CellsOk prog st ∧ ∀ fr ∈ m.frames, frameViolation prog st fr = none

/-- A machine without a violation has its typing part. -/
theorem typing_of_violation (prog : Program) (st : InterpState) (m : Machine)
    (h : Machine.violation prog st m = none) : Typing prog st m := by
  unfold Machine.violation at h
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff,
    List.findSome?_eq_none_iff] at h
  obtain ⟨-, hc, -, -, hf⟩ := h
  exact ⟨(cellViolation_none_iff _ _).mp hc, hf.2⟩

theorem typing_cons (prog : Program) (st : InterpState) (fr : Frame) (rest : List Frame) :
    Typing prog st { frames := fr :: rest } ↔
      frameViolation prog st fr = none ∧ Typing prog st { frames := rest } := by
  simp only [Typing, List.mem_cons, forall_eq_or_imp]
  exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨a, b, c⟩⟩

/-- A machine's frames stay typed when the store is extended; the store's own check is the
    caller's. -/
theorem typing_extend (prog : Program) {st st' : InterpState} (hc : StoreExtend st st')
    (hcells : CellsOk prog st') (m : Machine) (h : Typing prog st m) : Typing prog st' m :=
  ⟨hcells, fun fr hm => frameViolation_extend prog hc fr (h.2 fr hm)⟩

/-! ## The cell operations -/

section
variable {ρ σ : Type}

/-- `newCell` pushes its content and type and returns the new cell's number. -/
theorem newCell_run (ty : TypeId) (c : Option Value) (st : InterpState) (r : ρ) (s : σ) (id : Nat)
    (st' : InterpState) (s' : σ) (h : runI (newCell ty c) st r s = some (.ok (.ok (id, st'), s'))) :
    id = st.cells.size ∧ st'.cells = st.cells.push c ∧ st'.tys = st.tys.push ty ∧ s' = s := by
  simp [runI, newCell, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set,
    bind, StateT.bind, pure, StateT.pure, ExceptT.pure, ExceptT.mk, StateT.run, ExceptT.run,
    ReaderT.run, ExceptT.bind, ExceptT.bindCont, ReaderT.bind, ReaderT.pure, Option.bind] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem newCell_extend (ty : TypeId) (c : Option Value) (st : InterpState) (r : ρ) (s : σ)
    (id : Nat) (st' : InterpState) (s' : σ)
    (h : runI (newCell ty c) st r s = some (.ok (.ok (id, st'), s'))) : StoreExtend st st' := by
  obtain ⟨-, hc, ht, -⟩ := newCell_run ty c st r s id st' s' h
  refine ⟨by rw [ht]; exact TysExtend.push _ _, fun i x hx => ⟨x, ?_⟩⟩
  have hi : i < st.cells.size := (Array.getElem?_eq_some_iff.mp hx).1
  rw [hc, Array.getElem?_push_lt hi]; simpa [Array.getElem?_eq_getElem hi] using hx

/-- A new cell of a value of its type (or of nothing) keeps the store's check. -/
theorem newCell_cellsOk (prog : Program) (ty : TypeId) (c : Option Value) (st : InterpState)
    (r : ρ) (s : σ) (id : Nat) (st' : InterpState) (s' : σ) (hok : CellsOk prog st)
    (hc : ∀ x, c = some x → Typed prog st.tys ty x)
    (h : runI (newCell ty c) st r s = some (.ok (.ok (id, st'), s'))) : CellsOk prog st' := by
  obtain ⟨-, hcells, htys, -⟩ := newCell_run ty c st r s id st' s' h
  have hext : TysExtend st.tys st'.tys := by rw [htys]; exact TysExtend.push _ _
  refine ⟨by rw [hcells, htys]; simp [hok.1], fun i x t hx ht => ?_⟩
  rw [hcells] at hx
  rw [htys] at ht
  by_cases hi : i < st.cells.size
  · rw [Array.getElem?_push_lt hi] at hx
    rw [Array.getElem?_push_lt (by rw [hok.1]; exact hi)] at ht
    exact (hok.2 i x t (by simpa [Array.getElem?_eq_getElem hi] using hx)
      (by simpa [Array.getElem?_eq_getElem (by rw [hok.1]; exact hi : i < st.tys.size)] using ht)).extend
      hext
  · have hie : i = st.cells.size := by
      have := (Array.getElem?_eq_some_iff.mp hx).1; simp at this; omega
    subst hie
    simp at hx
    rw [← hok.1] at ht
    simp at ht
    subst hx; subst ht
    exact (hc x rfl).extend hext

/-- A write of a whole value sets the cell, which exists; the types stay. -/
theorem writeCell_whole_run (id : Nat) (x : Value) (st : InterpState) (r : ρ) (s : σ)
    (st' : InterpState) (s' : σ) (u : Unit)
    (h : runI (writeCell id [] x) st r s = some (.ok (.ok (u, st'), s'))) :
    ∃ hid : id < st.cells.size, st'.cells = st.cells.set id (some x) hid ∧ st'.tys = st.tys ∧
      s' = s := by
  unfold writeCell at h
  by_cases hid : id < st.cells.size
  · refine ⟨hid, ?_⟩
    cases hc : st.cells[id] with
    | none =>
      simp [runI, hid, hc, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set,
        bind, StateT.bind, pure, StateT.pure, ExceptT.pure, ExceptT.mk, StateT.run, ExceptT.run,
        ReaderT.run, ExceptT.bind, ExceptT.bindCont, ReaderT.bind, ReaderT.pure, Option.bind] at h
      obtain ⟨⟨-, rfl⟩, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩
    | some v =>
      simp [runI, hid, hc, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set,
        bind, StateT.bind, pure, StateT.pure, ExceptT.pure, ExceptT.mk, StateT.run, ExceptT.run,
        ReaderT.run, ExceptT.bind, ExceptT.bindCont, ReaderT.bind, ReaderT.pure, Option.bind,
        Value.set, expect] at h
      obtain ⟨⟨-, rfl⟩, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩
  · simp [runI, hid, getThe, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set,
      bind, StateT.bind, pure, StateT.pure, ExceptT.pure, ExceptT.mk, StateT.run, ExceptT.run,
      ReaderT.run, ExceptT.bind, ExceptT.bindCont, ReaderT.bind, ReaderT.pure, Option.bind,
      malformed, throwThe, MonadExceptOf.throw, throw, StateT.lift, ExceptT.lift] at h

/-- A whole write of a value of the cell's type extends the store and keeps its check. -/
theorem writeCell_whole_ok (prog : Program) (id : Nat) (x : Value) (st : InterpState) (r : ρ)
    (s : σ) (st' : InterpState) (s' : σ) (u : Unit) (hok : CellsOk prog st)
    (hx : ∀ ty, st.tys[id]? = some ty → Typed prog st.tys ty x)
    (h : runI (writeCell id [] x) st r s = some (.ok (.ok (u, st'), s'))) :
    StoreExtend st st' ∧ CellsOk prog st' := by
  obtain ⟨hid, hcells, htys, -⟩ := writeCell_whole_run id x st r s st' s' u h
  refine ⟨⟨by rw [htys]; exact TysExtend.refl _, fun i y hy => ?_⟩, ?_, ?_⟩
  · rw [hcells, Array.getElem?_set]
    split
    · exact ⟨x, rfl⟩
    · exact ⟨y, hy⟩
  · rw [hcells, htys, Array.size_set]; exact hok.1
  · intro i y ty hy ht
    rw [htys] at ht ⊢
    rw [hcells, Array.getElem?_set] at hy
    split at hy
    · rename_i hi; subst hi
      simp only [Option.some.injEq] at hy
      subst hy
      exact hx ty ht
    · exact hok.2 i y ty hy ht

end

end Fe.Sem.Frames
