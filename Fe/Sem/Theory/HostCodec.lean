import Fe.Sem.Theory.Codec
import Fe.Sem.Theory.Preservation
import Fe.Host.Reference

/-!
# Codecs through the host

The round-trips of `Codec.lean`, through a host whose storage reads give back what was written.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- A run of a host operation. -/
def runM {α : Type} (m : Fe.M ρ σ α) (r : ρ) (s : σ) := ((m.run r).run s).run

/-- What the storage codecs need of a host: a slot read gives back the word last stored there,
    and changes nothing. -/
structure StorageLaws (host : Host ρ σ) : Prop where
  sload_sstore : ∀ slot w r s s', runM (host.sstore slot w) r s = some (.ok ((), s')) →
    runM (host.sload slot) r s' = some (.ok (w, s'))
  /-- A store leaves every other slot as it was. -/
  sload_sstore_ne : ∀ slot slot' w r s s' x, slot' ≠ slot →
    runM (host.sstore slot w) r s = some (.ok ((), s')) →
    runM (host.sload slot') r s = some (.ok (x, s)) → runM (host.sload slot') r s' = some (.ok (x, s'))

theorem runI_liftHost {α : Type} (m : Fe.M ρ σ α) (st : InterpState) (r : ρ) (s : σ) :
    runI (liftHost m : InterpM ρ σ α) st r s =
      (runM m r s).map (fun | .ok (a, s') => .ok (.ok (a, st), s') | .error e => .error e) := by
  simp only [runI, runM, liftHost, MonadHost.liftHost, StateT.run, ExceptT.run, ReaderT.run,
    ExceptT.mk]
  cases h : m r s with
  | none => simp [Functor.map, StateT.map, h, bind, ExceptT.bind, ExceptT.mk, ExceptT.run,
      Option.bind]
  | some val =>
    cases val with
    | error e => simp [Functor.map, StateT.map, h, bind, ExceptT.bind, ExceptT.mk, ExceptT.run,
        Option.bind, ExceptT.bindCont, pure, ExceptT.pure]
    | ok p => simp [Functor.map, StateT.map, h, bind, ExceptT.bind, ExceptT.mk, ExceptT.run,
        Option.bind, ExceptT.bindCont, pure, ExceptT.pure]

/-- What the memory codecs need of a host: a read gives back the bytes last written there. -/
structure MemoryLaws (host : Host ρ σ) : Prop where
  memRead_memWrite : ∀ addr data r s s', runM (host.memWrite addr data) r s = some (.ok ((), s')) →
    runM (host.memRead addr data.size) r s' = some (.ok (data, s'))
  /-- A write leaves every read of a range disjoint from the written one as it was. -/
  memRead_memWrite_disjoint : ∀ addr data addr' len r s s' x,
    addr' + len ≤ addr ∨ addr + data.size ≤ addr' →
    runM (host.memWrite addr data) r s = some (.ok ((), s')) →
    runM (host.memRead addr' len) r s = some (.ok (x, s)) →
    runM (host.memRead addr' len) r s' = some (.ok (x, s'))

theorem natBytes_size (n len : Nat) : (natBytes n len).size = len := by
  simp [natBytes, ByteArray.size]

theorem Reference.lookup_insert (map : List (Nat × Nat)) (k v : Nat) :
    Reference.lookup (Reference.insert map k v) k = v := by
  simp [Reference.lookup, Reference.insert]

theorem Reference.lookup_insert_ne (map : List (Nat × Nat)) (k k' v : Nat) (h : k' ≠ k) :
    Reference.lookup (Reference.insert map k v) k' = Reference.lookup map k' := by
  simp only [Reference.lookup, Reference.insert, List.find?_cons]
  have : (k == k') = false := by simp; omega
  simp only [this]
  congr 2
  induction map with
  | nil => rfl
  | cons p rest ih =>
    by_cases hp : p.1 = k
    · simp [List.filter_cons, hp, List.find?_cons, ih]
      have : (k == k') = false := by simp; omega
      simp [this]
    · simp [List.filter_cons, hp, List.find?_cons, ih]

/-- The reference host's storage reads give back what was written. -/
theorem Reference.storageLaws : StorageLaws Reference.host where
  sload_sstore slot w r s s' h := by
    simp only [runM, Reference.host, Reference.changing] at h ⊢
    by_cases hs : r.static <;>
      simp [hs, bind, ReaderT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure,
        ReaderT.pure, ReaderT.run, StateT.run, ExceptT.run, StateT.bind, ExceptT.bind, ExceptT.mk,
        ExceptT.bindCont, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        MonadState.modifyGet, get, getThe, MonadStateOf.get, StateT.get, MonadState.get, liftM,
        monadLift, MonadLift.monadLift, StateT.lift, ExceptT.lift, ExceptT.pure, StateT.pure,
        Option.bind, Fe.M.fail, throw, throwThe, MonadExceptOf.throw] at h ⊢
    subst h
    exact Reference.lookup_insert _ _ _
  sload_sstore_ne slot slot' w r s s' x hne h hx := by
    by_cases hs : r.static <;>
      simp [hs, bind, ReaderT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure,
        ReaderT.pure, ReaderT.run, StateT.run, ExceptT.run, StateT.bind, ExceptT.bind, ExceptT.mk,
        ExceptT.bindCont, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        MonadState.modifyGet, get, getThe, MonadStateOf.get, StateT.get, MonadState.get, liftM,
        monadLift, MonadLift.monadLift, StateT.lift, ExceptT.lift, ExceptT.pure, StateT.pure,
        Option.bind, Fe.M.fail, throw, throwThe, MonadExceptOf.throw, runM, Reference.host,
        Reference.changing] at h hx ⊢
    subst h
    rw [Reference.lookup_insert_ne _ _ _ _ hne]
    exact hx

/-- Memory read back where it was written is the bytes written. -/
theorem Reference.readPadded_write (bytes : ByteArray) (arr : Array UInt8) (offset : Nat) :
    Reference.readPadded (Reference.write bytes offset ⟨arr⟩) offset arr.size = ⟨arr⟩ := by
  unfold Reference.readPadded
  congr 1
  by_cases he : arr.size = 0
  · have := Array.eq_empty_of_size_eq_zero he
    subst this
    show Array.map _ (List.range 0).toArray = #[]
    rw [List.range_zero]; exact Array.map_empty
  · have hne : (ByteArray.mk arr).isEmpty = false := by
      simp only [ByteArray.isEmpty, ByteArray.size]; exact decide_eq_false he
    apply Array.ext
    · simp only [Array.size_map, List.size_toArray, List.length_range]
    · intro i h1 h2
      simp only [Array.size_map, List.size_toArray, List.length_range] at h1
      rw [Array.getElem_map]
      simp only [List.getElem_toArray, List.getElem_range]
      unfold Reference.write
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      split
      · show (Array.ofFn _)[offset + i] = _
        rw [Array.getElem_ofFn]
        simp only [Nat.le_add_right, true_and, Nat.add_lt_add_iff_left,
          Nat.add_sub_cancel_left]
        exact dite_eq_left_of_eq_true (eq_true (show i < (ByteArray.mk arr).size from h1))
      · rename_i hn
        exfalso; apply hn
        show offset + i < (Array.ofFn _).size
        rw [Array.size_ofFn]
        have := Nat.le_max_right bytes.size (offset + arr.size)
        have : (ByteArray.mk arr).size = arr.size := rfl
        omega

/-- A write leaves a read of a disjoint range as it was. -/
theorem Reference.readPadded_write_disjoint (bytes data : ByteArray) (offset addr len : Nat)
    (hd : addr + len ≤ offset ∨ offset + data.size ≤ addr) :
    Reference.readPadded (Reference.write bytes offset data) addr len =
      Reference.readPadded bytes addr len := by
  unfold Reference.readPadded
  congr 1
  apply Array.ext
  · simp
  · intro i h1 _
    simp only [Array.size_map, List.size_toArray, List.length_range] at h1
    simp only [Array.getElem_map, List.getElem_toArray, List.getElem_range]
    unfold Reference.write
    split
    · rfl
    · have hout : ¬ (offset ≤ addr + i ∧ addr + i < offset + data.data.size) := by
        simp only [ByteArray.size] at hd; omega
      simp only [ByteArray.size, ByteArray.getElem_eq_getElem_data, Array.size_ofFn,
        Array.getElem_ofFn, hout, ↓reduceDIte]
      by_cases hb : addr + i < bytes.data.size
      · rw [dif_pos (by omega), dif_pos hb]
      · rw [dif_neg hb]; split <;> rfl

/-- The reference host's memory reads give back what was written, and leave disjoint ranges. -/
theorem Reference.memoryLaws : MemoryLaws Reference.host where
  memRead_memWrite addr data r s s' h := by
    simp [runM, Reference.host, bind, ReaderT.bind, pure, ReaderT.pure, ReaderT.run, StateT.run,
      ExceptT.run, StateT.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, get, getThe,
      MonadStateOf.get, StateT.get, MonadState.get, liftM, monadLift, MonadLift.monadLift,
      StateT.lift, ExceptT.lift, ExceptT.pure, StateT.pure, Option.bind] at h ⊢
    subst h
    cases data
    exact Reference.readPadded_write _ _ _
  memRead_memWrite_disjoint addr data addr' len r s s' x hd h hx := by
    simp [runM, Reference.host, bind, ReaderT.bind, pure, ReaderT.pure, ReaderT.run, StateT.run,
      ExceptT.run, StateT.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, get, getThe,
      MonadStateOf.get, StateT.get, MonadState.get, liftM, monadLift, MonadLift.monadLift,
      StateT.lift, ExceptT.lift, ExceptT.pure, StateT.pure, Option.bind] at h hx ⊢
    subst h
    rw [Reference.readPadded_write_disjoint _ _ _ _ _ hd]
    exact hx

/-- A run of `x >>= f` whose `x` succeeds is a run of `f` from where `x` left. -/
theorem runI_bind_ok {α β : Type} (x : InterpM ρ σ α) (f : α → InterpM ρ σ β) (st : InterpState)
    (r : ρ) (s : σ) (a : α) (st₁ : InterpState) (s₁ : σ)
    (hx : runI x st r s = some (.ok (.ok (a, st₁), s₁))) :
    runI (x >>= f) st r s = runI (f a) st₁ r s₁ := by
  unfold runI at hx ⊢
  simp only [StateT.run, ExceptT.run, ReaderT.run, bind, StateT.bind, ExceptT.bind, ExceptT.mk,
    ExceptT.bindCont, ReaderT.bind, Option.bind] at hx ⊢
  rw [hx]; rfl

/-- An integer stored at an unpacked storage slot is read back. -/
theorem storeState_loadState_int (prog : Program) (host : Host ρ σ) (laws : StorageLaws host)
    (fuel slot : Nat) (ty : TypeId) (info : TypeInfo) (bits : Nat) (signed : Bool)
    (hty : prog.types[ty]? = some info) (hk : info.kind = .int bits signed) (hb : 0 < bits)
    (n : Int) (hn : (⟨bits, signed⟩ : IntTy).fits n = true)
    (st st' : InterpState) (r : ρ) (s s' : σ)
    (h : runI (storeState prog host (fuel + 1) .storage slot none ty (.int n)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    runI (loadState prog host (fuel + 1) .storage slot none ty) st' r s' =
      some (.ok (.ok (.int n, st'), s')) := by
  unfold storeState at h
  simp only [typeInfo, expectSome, hty, pure_bind, hk, stateWrite] at h
  rw [runI_liftHost] at h
  cases hw : runM (host.sstore slot ((⟨bits, signed⟩ : IntTy).pattern n)) r s with
  | none => simp [hw] at h
  | some res =>
    cases res with
    | error e => simp [hw] at h
    | ok p =>
      obtain ⟨u, s₁⟩ := p
      simp [hw] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold loadState
      simp only [typeInfo, expectSome, hty, pure_bind, hk, stateRead]
      rw [runI_bind_ok _ _ _ _ _ ((⟨bits, signed⟩ : IntTy).pattern n) st s₁
        (by rw [runI_liftHost, laws.sload_sstore _ _ _ _ _ hw]; rfl)]
      have hlt := IntTy.pattern_lt ⟨bits, signed⟩ n
      simp only [Nat.mod_eq_of_lt hlt, IntTy.ofPattern_pattern _ hb n hn]
      rfl

/-- A `bool` stored at an unpacked storage slot is read back. -/
theorem storeState_loadState_bool (prog : Program) (host : Host ρ σ) (laws : StorageLaws host)
    (fuel slot : Nat) (ty : TypeId) (info : TypeInfo) (b : Bool)
    (hty : prog.types[ty]? = some info) (hk : info.kind = .bool)
    (st st' : InterpState) (r : ρ) (s s' : σ)
    (h : runI (storeState prog host (fuel + 1) .storage slot none ty (.bool b)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    runI (loadState prog host (fuel + 1) .storage slot none ty) st' r s' =
      some (.ok (.ok ((.bool b), st'), s')) := by
  unfold storeState at h
  simp only [typeInfo, expectSome, hty, pure_bind, hk, stateWrite] at h
  rw [runI_liftHost] at h
  cases hw : runM (host.sstore slot (if b then 1 else 0)) r s with
  | none => simp [hw] at h
  | some res =>
    cases res with
    | error e => simp [hw] at h
    | ok p =>
      obtain ⟨u, s₁⟩ := p
      simp [hw] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold loadState
      simp only [typeInfo, expectSome, hty, pure_bind, hk, stateRead]
      rw [runI_bind_ok _ _ _ _ _ (if b then 1 else 0) st s₁
        (by rw [runI_liftHost, laws.sload_sstore _ _ _ _ _ hw]; rfl)]
      cases b <;> rfl

/-- A pointer stored at an unpacked storage slot is read back. -/
theorem storeState_loadState_ptr (prog : Program) (host : Host ρ σ) (laws : StorageLaws host)
    (fuel slot : Nat) (ty : TypeId) (info : TypeInfo) (pointee : TypeId) (space : AddressSpace) (a : Nat)
    (hty : prog.types[ty]? = some info) (hk : info.kind = .ptr pointee space)
    (st st' : InterpState) (r : ρ) (s s' : σ)
    (h : runI (storeState prog host (fuel + 1) .storage slot none ty (.ptr a)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    runI (loadState prog host (fuel + 1) .storage slot none ty) st' r s' =
      some (.ok (.ok ((.ptr a), st'), s')) := by
  unfold storeState at h
  simp only [typeInfo, expectSome, hty, pure_bind, hk, stateWrite] at h
  rw [runI_liftHost] at h
  cases hw : runM (host.sstore slot a) r s with
  | none => simp [hw] at h
  | some res =>
    cases res with
    | error e => simp [hw] at h
    | ok p =>
      obtain ⟨u, s₁⟩ := p
      simp [hw] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold loadState
      simp only [typeInfo, expectSome, hty, pure_bind, hk, stateRead]
      rw [runI_bind_ok _ _ _ _ _ a st s₁
        (by rw [runI_liftHost, laws.sload_sstore _ _ _ _ _ hw]; rfl)]
      rfl

/-- A fixed string's word stored at an unpacked storage slot is read back. -/
theorem storeState_loadState_string (prog : Program) (host : Host ρ σ) (laws : StorageLaws host)
    (fuel slot : Nat) (ty : TypeId) (info : TypeInfo) (capacity : Option Nat) (w : Nat)
    (hty : prog.types[ty]? = some info) (hk : info.kind = .string capacity)
    (st st' : InterpState) (r : ρ) (s s' : σ)
    (h : runI (storeState prog host (fuel + 1) .storage slot none ty (.word w)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    runI (loadState prog host (fuel + 1) .storage slot none ty) st' r s' =
      some (.ok (.ok ((.word w), st'), s')) := by
  unfold storeState at h
  simp only [typeInfo, expectSome, hty, pure_bind, hk, stateWrite] at h
  rw [runI_liftHost] at h
  cases hw : runM (host.sstore slot w) r s with
  | none => simp [hw] at h
  | some res =>
    cases res with
    | error e => simp [hw] at h
    | ok p =>
      obtain ⟨u, s₁⟩ := p
      simp [hw] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold loadState
      simp only [typeInfo, expectSome, hty, pure_bind, hk, stateRead]
      rw [runI_bind_ok _ _ _ _ _ w st s₁
        (by rw [runI_liftHost, laws.sload_sstore _ _ _ _ _ hw]; rfl)]
      rfl

/-- An integer stored in a lane of a storage slot is read back: through the whole slot word
    for an unshared lane, through the slot's word as it was for a shared one. -/
theorem storeState_loadState_lane (prog : Program) (host : Host ρ σ) (laws : StorageLaws host)
    (fuel slot : Nat) (l : Lane) (hw : 0 < l.width) (ty : TypeId) (info : TypeInfo) (bits : Nat)
    (signed : Bool) (hty : prog.types[ty]? = some info) (hk : info.kind = .int bits signed)
    (hb : 0 < bits) (n : Int) (hn : (⟨bits, signed⟩ : IntTy).fits n = true)
    (st st' : InterpState) (r : ρ) (s s' : σ)
    (h : runI (storeState prog host (fuel + 1) .storage slot (some l) ty (.int n)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    runI (loadState prog host (fuel + 1) .storage slot (some l) ty) st' r s' =
      some (.ok (.ok (.int n, st'), s')) := by
  let t : IntTy := ⟨bits, signed⟩
  cases hp : l.pack t n with
  | error e =>
    unfold storeState at h
    simp only [typeInfo, expectSome, hty, pure_bind, hk] at h
    obtain ⟨_, _, _, hx, _⟩ := runI_bind _ _ _ _ _ _ _ _ h
    rw [show (⟨bits, signed⟩ : IntTy) = t from rfl, hp] at hx
    cases e <;> simp [liftOp, runI_liftHost, runM, Fe.M.panic, Fe.M.revert, Fe.M.fail, throw,
      throwThe, MonadExceptOf.throw, ReaderT.run, StateT.run, ExceptT.run, ReaderT.bind,
      StateT.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.lift, ExceptT.lift, bind,
      Option.bind, pure, ReaderT.pure, StateT.pure, ExceptT.pure, monadLift, MonadLift.monadLift,
      liftM] at hx
  | ok packed =>
    obtain ⟨hpat, hlt⟩ := Lane.ofPattern_pack l t hw hb n hn packed hp
    unfold storeState at h
    simp only [typeInfo, expectSome, hty, pure_bind, hk] at h
    rw [show (⟨bits, signed⟩ : IntTy) = t from rfl, hp] at h
    simp only [liftOp, pure_bind, stateRead, stateWrite] at h
    -- The word the slot holds after the store.
    obtain ⟨word, s₁, hstore, rfl, hget⟩ : ∃ word s₁, runM (host.sstore slot word) r s₁ =
        some (.ok ((), s')) ∧ st' = st ∧ l.get word = packed := by
      -- A host operation that succeeds, as a run of `InterpM`.
      have lift := fun {α : Type} (m : Fe.M ρ σ α) (st₀ st₁ : InterpState) (s₀ s₁ : σ) (a : α)
          (hm : runI (liftHost m : InterpM ρ σ α) st₀ r s₀ = some (.ok (.ok (a, st₁), s₁))) =>
        show runM m r s₀ = some (.ok (a, s₁)) ∧ st₁ = st₀ by
          rw [runI_liftHost] at hm
          cases hr : runM m r s₀ with
          | none => simp [hr] at hm
          | some res => cases res with
            | error => simp [hr] at hm
            | ok p => obtain ⟨a', s'⟩ := p; simp [hr] at hm; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm; simp
      by_cases hsh : l.shared
      · simp only [hsh, ↓reduceIte] at h
        obtain ⟨w₀, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
        obtain ⟨_, rfl⟩ := lift _ _ _ _ _ _ h₁
        obtain ⟨hs, rfl⟩ := lift _ _ _ _ _ _ h₂
        exact ⟨_, _, hs, rfl, Lane.get_put l w₀ packed hlt⟩
      · simp only [hsh, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hs, rfl⟩ := lift _ _ _ _ _ _ h
        exact ⟨_, _, hs, rfl, Lane.get_shift l packed hlt⟩
    unfold loadState
    simp only [typeInfo, expectSome, hty, pure_bind, hk, stateRead]
    rw [runI_bind_ok _ _ _ _ _ word st' s'
      (by rw [runI_liftHost, laws.sload_sstore _ _ _ _ _ hstore]; rfl)]
    simp only [hget, show (⟨bits, signed⟩ : IntTy) = t from rfl, hpat]
    rfl

/-- An integer stored in memory is read back. -/
theorem storeBytes_loadBytes_int (prog : Program) (host : Host ρ σ) (laws : MemoryLaws host)
    (fuel addr : Nat) (ty : TypeId) (info : TypeInfo) (bits : Nat) (signed : Bool) (layout : MemLayout)
    (hty : prog.types[ty]? = some info) (hk : info.kind = .int bits signed) (hb : 0 < bits)
    (hmem : info.memory = some layout) (hsize : bits ≤ 8 * layout.size)
    (n : Int) (hn : (⟨bits, signed⟩ : IntTy).fits n = true)
    (st st' : InterpState) (r : ρ) (s s' : σ)
    (h : runI (storeBytes prog host (fuel + 1) addr ty (.int n)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    runI (loadBytes prog host (fuel + 1) .memory addr ty) st' r s' =
      some (.ok (.ok (.int n, st'), s')) := by
  unfold storeBytes at h
  simp only [typeInfo, memLayout, expectSome, hty, hmem, pure_bind, hk] at h
  rw [runI_liftHost] at h
  cases hw : runM (host.memWrite addr (natBytes ((⟨bits, signed⟩ : IntTy).pattern n) layout.size)) r s with
  | none => simp [hw] at h
  | some res =>
    cases res with
    | error e => simp [hw] at h
    | ok p =>
      obtain ⟨u, s₁⟩ := p
      simp [hw] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold loadBytes
      simp only [typeInfo, memLayout, expectSome, hty, hmem, pure_bind, hk, bytesRead]
      have hread := laws.memRead_memWrite _ _ _ _ _ hw
      rw [natBytes_size] at hread
      have hscalar : runI (do pure (bytesNat (← liftHost (host.memRead addr layout.size))) :
          InterpM ρ σ Nat) st r s₁ = some (.ok (.ok (bytesNat (natBytes
            ((⟨bits, signed⟩ : IntTy).pattern n) layout.size), st), s₁)) := by
        rw [runI_bind_ok _ _ _ _ _ _ st s₁ (by rw [runI_liftHost, hread]; rfl)]; rfl
      rw [runI_bind_ok _ _ _ _ _ _ st s₁ hscalar]
      simp only [ofPattern_bytes _ hb _ hsize n hn]
      rfl

/-- A `bool` stored in memory is read back. -/
theorem storeBytes_loadBytes_bool (prog : Program) (host : Host ρ σ) (laws : MemoryLaws host)
    (fuel addr : Nat) (ty : TypeId) (info : TypeInfo) (layout : MemLayout) (hsize : 0 < layout.size) (b : Bool)
    (hty : prog.types[ty]? = some info) (hk : info.kind = .bool) (hmem : info.memory = some layout)
    (st st' : InterpState) (r : ρ) (s s' : σ)
    (h : runI (storeBytes prog host (fuel + 1) addr ty (.bool b)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    runI (loadBytes prog host (fuel + 1) .memory addr ty) st' r s' =
      some (.ok (.ok ((.bool b), st'), s')) := by
  unfold storeBytes at h
  simp only [typeInfo, memLayout, expectSome, hty, hmem, pure_bind, hk] at h
  rw [runI_liftHost] at h
  cases hw : runM (host.memWrite addr (natBytes (if b then 1 else 0) layout.size)) r s with
  | none => simp [hw] at h
  | some res =>
    cases res with
    | error e => simp [hw] at h
    | ok p =>
      obtain ⟨u, s₁⟩ := p
      simp [hw] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold loadBytes
      simp only [typeInfo, memLayout, expectSome, hty, hmem, pure_bind, hk, bytesRead]
      have hread := laws.memRead_memWrite _ _ _ _ _ hw
      rw [natBytes_size] at hread
      have hscalar : runI (do pure (bytesNat (← liftHost (host.memRead addr layout.size))) :
          InterpM ρ σ Nat) st r s₁ = some (.ok (.ok (bytesNat (natBytes (if b then 1 else 0) layout.size), st), s₁)) := by
        rw [runI_bind_ok _ _ _ _ _ _ st s₁ (by rw [runI_liftHost, hread]; rfl)]; rfl
      rw [runI_bind_ok _ _ _ _ _ _ st s₁ hscalar, bytesNat_natBytes]
      have : 1 < 256 ^ layout.size := Nat.one_lt_pow (by omega) (by decide)
      cases b <;> simp [Nat.mod_eq_of_lt this] <;> rfl

/-- A pointer that fits its bytes stored in memory is read back. -/
theorem storeBytes_loadBytes_ptr (prog : Program) (host : Host ρ σ) (laws : MemoryLaws host)
    (fuel addr : Nat) (ty : TypeId) (info : TypeInfo) (layout : MemLayout) (pointee : TypeId) (space : AddressSpace) (a : Nat) (ha : a < 256 ^ layout.size)
    (hty : prog.types[ty]? = some info) (hk : info.kind = .ptr pointee space) (hmem : info.memory = some layout)
    (st st' : InterpState) (r : ρ) (s s' : σ)
    (h : runI (storeBytes prog host (fuel + 1) addr ty (.ptr a)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    runI (loadBytes prog host (fuel + 1) .memory addr ty) st' r s' =
      some (.ok (.ok ((.ptr a), st'), s')) := by
  unfold storeBytes at h
  simp only [typeInfo, memLayout, expectSome, hty, hmem, pure_bind, hk] at h
  rw [runI_liftHost] at h
  cases hw : runM (host.memWrite addr (natBytes a layout.size)) r s with
  | none => simp [hw] at h
  | some res =>
    cases res with
    | error e => simp [hw] at h
    | ok p =>
      obtain ⟨u, s₁⟩ := p
      simp [hw] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold loadBytes
      simp only [typeInfo, memLayout, expectSome, hty, hmem, pure_bind, hk, bytesRead]
      have hread := laws.memRead_memWrite _ _ _ _ _ hw
      rw [natBytes_size] at hread
      have hscalar : runI (do pure (bytesNat (← liftHost (host.memRead addr layout.size))) :
          InterpM ρ σ Nat) st r s₁ = some (.ok (.ok (bytesNat (natBytes a layout.size), st), s₁)) := by
        rw [runI_bind_ok _ _ _ _ _ _ st s₁ (by rw [runI_liftHost, hread]; rfl)]; rfl
      rw [runI_bind_ok _ _ _ _ _ _ st s₁ hscalar, bytesNat_natBytes]
      rw [Nat.mod_eq_of_lt ha]; rfl

/-- A fixed string's word that fits its bytes stored in memory is read back. -/
theorem storeBytes_loadBytes_string (prog : Program) (host : Host ρ σ) (laws : MemoryLaws host)
    (fuel addr : Nat) (ty : TypeId) (info : TypeInfo) (layout : MemLayout) (capacity : Option Nat) (w : Nat) (hw' : w < 256 ^ layout.size)
    (hty : prog.types[ty]? = some info) (hk : info.kind = .string capacity) (hmem : info.memory = some layout)
    (st st' : InterpState) (r : ρ) (s s' : σ)
    (h : runI (storeBytes prog host (fuel + 1) addr ty (.word w)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    runI (loadBytes prog host (fuel + 1) .memory addr ty) st' r s' =
      some (.ok (.ok ((.word w), st'), s')) := by
  unfold storeBytes at h
  simp only [typeInfo, memLayout, expectSome, hty, hmem, pure_bind, hk] at h
  rw [runI_liftHost] at h
  cases hw : runM (host.memWrite addr (natBytes w layout.size)) r s with
  | none => simp [hw] at h
  | some res =>
    cases res with
    | error e => simp [hw] at h
    | ok p =>
      obtain ⟨u, s₁⟩ := p
      simp [hw] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold loadBytes
      simp only [typeInfo, memLayout, expectSome, hty, hmem, pure_bind, hk, bytesRead]
      have hread := laws.memRead_memWrite _ _ _ _ _ hw
      rw [natBytes_size] at hread
      have hscalar : runI (do pure (bytesNat (← liftHost (host.memRead addr layout.size))) :
          InterpM ρ σ Nat) st r s₁ = some (.ok (.ok (bytesNat (natBytes w layout.size), st), s₁)) := by
        rw [runI_bind_ok _ _ _ _ _ _ st s₁ (by rw [runI_liftHost, hread]; rfl)]; rfl
      rw [runI_bind_ok _ _ _ _ _ _ st s₁ hscalar, bytesNat_natBytes]
      rw [Nat.mod_eq_of_lt hw']; rfl

/-- The frame rule of an unpacked storage scalar: storing an integer at `slot` leaves what every
    other slot reads as it was. -/
theorem storeState_int_frame (prog : Program) (host : Host ρ σ) (laws : StorageLaws host)
    (fuel slot slot' : Nat) (hne : slot' ≠ slot) (ty : TypeId) (info : TypeInfo) (bits : Nat)
    (signed : Bool) (hty : prog.types[ty]? = some info) (hk : info.kind = .int bits signed)
    (n : Int) (st st' : InterpState) (r : ρ) (s s' : σ) (x : Nat)
    (h : runI (storeState prog host (fuel + 1) .storage slot none ty (.int n)) st r s =
      some (.ok (.ok ((), st'), s')))
    (hx : runM (host.sload slot') r s = some (.ok (x, s))) :
    runM (host.sload slot') r s' = some (.ok (x, s')) := by
  unfold storeState at h
  simp only [typeInfo, expectSome, hty, pure_bind, hk, stateWrite] at h
  rw [runI_liftHost] at h
  cases hw : runM (host.sstore slot ((⟨bits, signed⟩ : IntTy).pattern n)) r s with
  | none => simp [hw] at h
  | some res =>
    cases res with
    | error e => simp [hw] at h
    | ok p =>
      obtain ⟨u, s₁⟩ := p
      simp [hw] at h
      obtain ⟨rfl, rfl⟩ := h
      exact laws.sload_sstore_ne _ _ _ _ _ _ _ hne hw hx

end Fe.Sem
