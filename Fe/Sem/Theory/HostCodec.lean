import Fe.Sem.Theory.Codec
import Fe.Sem.Theory.Preservation
import Fe.Host.Reference

/-!
# Codecs through the host

The round-trips of `Codec.lean`, through a host whose storage reads give back what was written.
-/

-- The runs of host operations are unfolded with one `simp` set for every operation.
set_option linter.unusedSimpArgs false

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- A run of a host operation. -/
def runM {α : Type} (m : Fe.M ρ σ α) (r : ρ) (s : σ) := ((m.run r).run s).run

/-- What the state codecs need of a host, in the host states `valid` holds of (for an EVM host,
    for example, those where the executing account exists: a store to an absent account is
    dropped).  Words are below `2 ^ 256`, and slots are the same slot modulo `2 ^ 256`.  Storage
    and transient storage are apart. -/
structure StorageLaws (host : Host ρ σ) (valid : ρ → σ → Prop) : Prop where
  sstore_valid : ∀ slot w r s s', valid r s → runM (host.sstore slot w) r s = some (.ok ((), s')) →
    valid r s'
  tstore_valid : ∀ slot w r s s', valid r s → runM (host.tstore slot w) r s = some (.ok ((), s')) →
    valid r s'
  /-- A read gives a word. -/
  sload_lt : ∀ slot r s x s', valid r s → runM (host.sload slot) r s = some (.ok (x, s')) → x < 2 ^ 256
  tload_lt : ∀ slot r s x s', valid r s → runM (host.tload slot) r s = some (.ok (x, s')) → x < 2 ^ 256
  /-- A read changes nothing. -/
  sload_pure : ∀ slot r s x s', valid r s → runM (host.sload slot) r s = some (.ok (x, s')) → s' = s
  tload_pure : ∀ slot r s x s', valid r s → runM (host.tload slot) r s = some (.ok (x, s')) → s' = s
  /-- A slot reads back the word last stored there, modulo `2 ^ 256`. -/
  sload_sstore : ∀ slot w r s s', valid r s →
    runM (host.sstore slot w) r s = some (.ok ((), s')) →
    runM (host.sload slot) r s' = some (.ok (w % 2 ^ 256, s'))
  tload_tstore : ∀ slot w r s s', valid r s →
    runM (host.tstore slot w) r s = some (.ok ((), s')) →
    runM (host.tload slot) r s' = some (.ok (w % 2 ^ 256, s'))
  /-- A store leaves every other slot (modulo `2 ^ 256`) as it was. -/
  sload_sstore_ne : ∀ slot slot' w r s s' x, valid r s → slot' % 2 ^ 256 ≠ slot % 2 ^ 256 →
    runM (host.sstore slot w) r s = some (.ok ((), s')) →
    runM (host.sload slot') r s = some (.ok (x, s)) → runM (host.sload slot') r s' = some (.ok (x, s'))
  tload_tstore_ne : ∀ slot slot' w r s s' x, valid r s → slot' % 2 ^ 256 ≠ slot % 2 ^ 256 →
    runM (host.tstore slot w) r s = some (.ok ((), s')) →
    runM (host.tload slot') r s = some (.ok (x, s)) → runM (host.tload slot') r s' = some (.ok (x, s'))
  /-- A store to one of storage and transient storage leaves the other as it was. -/
  tload_sstore : ∀ slot slot' w r s s' x, valid r s →
    runM (host.sstore slot w) r s = some (.ok ((), s')) →
    runM (host.tload slot') r s = some (.ok (x, s)) → runM (host.tload slot') r s' = some (.ok (x, s'))
  sload_tstore : ∀ slot slot' w r s s' x, valid r s →
    runM (host.tstore slot w) r s = some (.ok ((), s')) →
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

/-- What the memory codecs need of a host, in the host states `valid` holds of, for ranges
    below `2 ^ 256`: a read of a range written gives the bytes written and changes nothing; a
    write leaves a read of a disjoint range as it was. -/
structure MemoryLaws (host : Host ρ σ) (valid : ρ → σ → Prop) : Prop where
  memWrite_valid : ∀ addr data r s s', valid r s →
    runM (host.memWrite addr data) r s = some (.ok ((), s')) → valid r s'
  memRead_memWrite : ∀ addr data r s s', valid r s → addr + data.size ≤ 2 ^ 256 →
    runM (host.memWrite addr data) r s = some (.ok ((), s')) →
    runM (host.memRead addr data.size) r s' = some (.ok (data, s'))
  memRead_memWrite_disjoint : ∀ addr data addr' len r s s' x, valid r s →
    addr + data.size ≤ 2 ^ 256 → addr' + len ≤ 2 ^ 256 →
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

theorem Reference.lookup_lt (map : List (Nat × Nat)) (k B : Nat) (hB : 0 < B)
    (h : ∀ p ∈ map, p.2 < B) : Reference.lookup map k < B := by
  unfold Reference.lookup
  cases hf : map.find? (·.1 == k) with
  | none => simpa using hB
  | some p => simpa using h p (List.mem_of_find?_eq_some hf)

theorem Reference.insert_lt (map : List (Nat × Nat)) (k v B : Nat) (hv : v < B)
    (h : ∀ p ∈ map, p.2 < B) : ∀ p ∈ Reference.insert map k v, p.2 < B := by
  intro p hp
  simp only [Reference.insert, List.mem_cons, List.mem_filter] at hp
  rcases hp with rfl | ⟨hp, _⟩
  · exact hv
  · exact h p hp

/-- The reference host's states the laws hold in: every word storage and transient storage hold
    is below `2 ^ 256`. -/
def Reference.valid (_ : Reference.Env) (w : Reference.World) : Prop :=
  (∀ p ∈ w.storage, p.2 < 2 ^ 256) ∧ ∀ p ∈ w.transient, p.2 < 2 ^ 256

/-- The reference host satisfies the state laws in its valid states. -/
theorem Reference.storageLaws : StorageLaws Reference.host Reference.valid where
  sstore_valid slot w r s s' hv h := by
    by_cases hs : r.static <;> simp [hs, bind, ReaderT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure,
        ReaderT.pure, ReaderT.run, StateT.run, ExceptT.run, StateT.bind, ExceptT.bind, ExceptT.mk,
        ExceptT.bindCont, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        MonadState.modifyGet, get, getThe, MonadStateOf.get, StateT.get, MonadState.get, liftM,
        monadLift, MonadLift.monadLift, StateT.lift, ExceptT.lift, ExceptT.pure, StateT.pure,
        Option.bind, Fe.M.fail, throw, throwThe, MonadExceptOf.throw, runM, Reference.host,
        Reference.changing] at h
    subst h
    exact ⟨Reference.insert_lt _ _ _ _ (Nat.mod_lt _ (by decide : 0 < 2 ^ 256)) hv.1, hv.2⟩
  tstore_valid slot w r s s' hv h := by
    by_cases hs : r.static <;> simp [hs, bind, ReaderT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure,
        ReaderT.pure, ReaderT.run, StateT.run, ExceptT.run, StateT.bind, ExceptT.bind, ExceptT.mk,
        ExceptT.bindCont, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        MonadState.modifyGet, get, getThe, MonadStateOf.get, StateT.get, MonadState.get, liftM,
        monadLift, MonadLift.monadLift, StateT.lift, ExceptT.lift, ExceptT.pure, StateT.pure,
        Option.bind, Fe.M.fail, throw, throwThe, MonadExceptOf.throw, runM, Reference.host,
        Reference.changing] at h
    subst h
    exact ⟨hv.1, Reference.insert_lt _ _ _ _ (Nat.mod_lt _ (by decide : 0 < 2 ^ 256)) hv.2⟩
  sload_lt slot r s x s' hv h := by
    simp [bind, ReaderT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure,
        ReaderT.pure, ReaderT.run, StateT.run, ExceptT.run, StateT.bind, ExceptT.bind, ExceptT.mk,
        ExceptT.bindCont, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        MonadState.modifyGet, get, getThe, MonadStateOf.get, StateT.get, MonadState.get, liftM,
        monadLift, MonadLift.monadLift, StateT.lift, ExceptT.lift, ExceptT.pure, StateT.pure,
        Option.bind, Fe.M.fail, throw, throwThe, MonadExceptOf.throw, runM, Reference.host,
        Reference.changing] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Reference.lookup_lt _ _ _ (by decide) hv.1
  tload_lt slot r s x s' hv h := by
    simp [bind, ReaderT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure,
        ReaderT.pure, ReaderT.run, StateT.run, ExceptT.run, StateT.bind, ExceptT.bind, ExceptT.mk,
        ExceptT.bindCont, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        MonadState.modifyGet, get, getThe, MonadStateOf.get, StateT.get, MonadState.get, liftM,
        monadLift, MonadLift.monadLift, StateT.lift, ExceptT.lift, ExceptT.pure, StateT.pure,
        Option.bind, Fe.M.fail, throw, throwThe, MonadExceptOf.throw, runM, Reference.host,
        Reference.changing] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Reference.lookup_lt _ _ _ (by decide) hv.2
  sload_pure slot r s x s' _ h := by
    simp [bind, ReaderT.bind, pure, ReaderT.pure, ReaderT.run, StateT.run, ExceptT.run,
      StateT.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, get, getThe, MonadStateOf.get,
      StateT.get, MonadState.get, liftM, monadLift, MonadLift.monadLift, StateT.lift,
      ExceptT.lift, ExceptT.pure, StateT.pure, Option.bind, runM, Reference.host] at h
    exact h.2.symm
  tload_pure slot r s x s' _ h := by
    simp [bind, ReaderT.bind, pure, ReaderT.pure, ReaderT.run, StateT.run, ExceptT.run,
      StateT.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, get, getThe, MonadStateOf.get,
      StateT.get, MonadState.get, liftM, monadLift, MonadLift.monadLift, StateT.lift,
      ExceptT.lift, ExceptT.pure, StateT.pure, Option.bind, runM, Reference.host] at h
    exact h.2.symm
  sload_sstore slot w r s s' _ h := by
    by_cases hs : r.static <;> simp [hs, bind, ReaderT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure,
        ReaderT.pure, ReaderT.run, StateT.run, ExceptT.run, StateT.bind, ExceptT.bind, ExceptT.mk,
        ExceptT.bindCont, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        MonadState.modifyGet, get, getThe, MonadStateOf.get, StateT.get, MonadState.get, liftM,
        monadLift, MonadLift.monadLift, StateT.lift, ExceptT.lift, ExceptT.pure, StateT.pure,
        Option.bind, Fe.M.fail, throw, throwThe, MonadExceptOf.throw, runM, Reference.host,
        Reference.changing] at h ⊢
    subst h
    first | rfl | simp [Reference.lookup_insert]
  tload_tstore slot w r s s' _ h := by
    by_cases hs : r.static <;> simp [hs, bind, ReaderT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure,
        ReaderT.pure, ReaderT.run, StateT.run, ExceptT.run, StateT.bind, ExceptT.bind, ExceptT.mk,
        ExceptT.bindCont, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        MonadState.modifyGet, get, getThe, MonadStateOf.get, StateT.get, MonadState.get, liftM,
        monadLift, MonadLift.monadLift, StateT.lift, ExceptT.lift, ExceptT.pure, StateT.pure,
        Option.bind, Fe.M.fail, throw, throwThe, MonadExceptOf.throw, runM, Reference.host,
        Reference.changing] at h ⊢
    subst h
    first | rfl | simp [Reference.lookup_insert]
  sload_sstore_ne slot slot' w r s s' x _ hne h hx := by
    by_cases hs : r.static <;> simp [hs, bind, ReaderT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure,
        ReaderT.pure, ReaderT.run, StateT.run, ExceptT.run, StateT.bind, ExceptT.bind, ExceptT.mk,
        ExceptT.bindCont, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        MonadState.modifyGet, get, getThe, MonadStateOf.get, StateT.get, MonadState.get, liftM,
        monadLift, MonadLift.monadLift, StateT.lift, ExceptT.lift, ExceptT.pure, StateT.pure,
        Option.bind, Fe.M.fail, throw, throwThe, MonadExceptOf.throw, runM, Reference.host,
        Reference.changing] at h hx ⊢
    subst h
    rw [Reference.lookup_insert_ne _ _ _ _ hne]
    exact hx
  tload_tstore_ne slot slot' w r s s' x _ hne h hx := by
    by_cases hs : r.static <;> simp [hs, bind, ReaderT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure,
        ReaderT.pure, ReaderT.run, StateT.run, ExceptT.run, StateT.bind, ExceptT.bind, ExceptT.mk,
        ExceptT.bindCont, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        MonadState.modifyGet, get, getThe, MonadStateOf.get, StateT.get, MonadState.get, liftM,
        monadLift, MonadLift.monadLift, StateT.lift, ExceptT.lift, ExceptT.pure, StateT.pure,
        Option.bind, Fe.M.fail, throw, throwThe, MonadExceptOf.throw, runM, Reference.host,
        Reference.changing] at h hx ⊢
    subst h
    rw [Reference.lookup_insert_ne _ _ _ _ hne]
    exact hx
  tload_sstore slot slot' w r s s' x _ h hx := by
    by_cases hs : r.static <;> simp [hs, bind, ReaderT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure,
        ReaderT.pure, ReaderT.run, StateT.run, ExceptT.run, StateT.bind, ExceptT.bind, ExceptT.mk,
        ExceptT.bindCont, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        MonadState.modifyGet, get, getThe, MonadStateOf.get, StateT.get, MonadState.get, liftM,
        monadLift, MonadLift.monadLift, StateT.lift, ExceptT.lift, ExceptT.pure, StateT.pure,
        Option.bind, Fe.M.fail, throw, throwThe, MonadExceptOf.throw, runM, Reference.host,
        Reference.changing] at h hx ⊢
    subst h
    exact hx
  sload_tstore slot slot' w r s s' x _ h hx := by
    by_cases hs : r.static <;> simp [hs, bind, ReaderT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure,
        ReaderT.pure, ReaderT.run, StateT.run, ExceptT.run, StateT.bind, ExceptT.bind, ExceptT.mk,
        ExceptT.bindCont, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        MonadState.modifyGet, get, getThe, MonadStateOf.get, StateT.get, MonadState.get, liftM,
        monadLift, MonadLift.monadLift, StateT.lift, ExceptT.lift, ExceptT.pure, StateT.pure,
        Option.bind, Fe.M.fail, throw, throwThe, MonadExceptOf.throw, runM, Reference.host,
        Reference.changing] at h hx ⊢
    subst h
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
      · simp only [show addr + i < max bytes.data.size (offset + data.data.size) by omega, hb,
          ↓reduceDIte]
      · simp only [hb, ↓reduceDIte]; split <;> rfl

/-- The reference host satisfies the memory laws in every state. -/
theorem Reference.memoryLaws : MemoryLaws Reference.host Reference.valid where
  memWrite_valid addr data r s s' hv h := by
    simp [bind, ReaderT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure,
        ReaderT.pure, ReaderT.run, StateT.run, ExceptT.run, StateT.bind, ExceptT.bind, ExceptT.mk,
        ExceptT.bindCont, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        MonadState.modifyGet, get, getThe, MonadStateOf.get, StateT.get, MonadState.get, liftM,
        monadLift, MonadLift.monadLift, StateT.lift, ExceptT.lift, ExceptT.pure, StateT.pure,
        Option.bind, Fe.M.fail, throw, throwThe, MonadExceptOf.throw, runM, Reference.host,
        Reference.changing] at h
    subst h
    exact hv
  memRead_memWrite addr data r s s' _ _ h := by
    simp [bind, ReaderT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure,
        ReaderT.pure, ReaderT.run, StateT.run, ExceptT.run, StateT.bind, ExceptT.bind, ExceptT.mk,
        ExceptT.bindCont, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        MonadState.modifyGet, get, getThe, MonadStateOf.get, StateT.get, MonadState.get, liftM,
        monadLift, MonadLift.monadLift, StateT.lift, ExceptT.lift, ExceptT.pure, StateT.pure,
        Option.bind, Fe.M.fail, throw, throwThe, MonadExceptOf.throw, runM, Reference.host,
        Reference.changing] at h ⊢
    subst h
    cases data
    exact Reference.readPadded_write _ _ _
  memRead_memWrite_disjoint addr data addr' len r s s' x _ _ _ hd h hx := by
    simp [bind, ReaderT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure,
        ReaderT.pure, ReaderT.run, StateT.run, ExceptT.run, StateT.bind, ExceptT.bind, ExceptT.mk,
        ExceptT.bindCont, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        MonadState.modifyGet, get, getThe, MonadStateOf.get, StateT.get, MonadState.get, liftM,
        monadLift, MonadLift.monadLift, StateT.lift, ExceptT.lift, ExceptT.pure, StateT.pure,
        Option.bind, Fe.M.fail, throw, throwThe, MonadExceptOf.throw, runM, Reference.host,
        Reference.changing] at h hx ⊢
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

end Fe.Sem
