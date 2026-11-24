import Fe.Sem.Theory.StateCodec

/-!
# Values in memory

What `storeRef` writes of a scalar at a memory address, `loadRef` reads back, on any host
satisfying `MemoryLaws`, for a value whose bytes lie below `2 ^ 256`: integers, `bool`s, and
pointers and fixed strings that fit their bytes.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

section Theorems

variable (prog : Program) (host : Host ρ σ) {valid : ρ → σ → Prop} (laws : MemoryLaws host valid)

/-- At memory, `storeBytes` of a scalar writes its word's bytes. -/
theorem storeBytes_scalar (fuel addr : Nat) (ty : TypeId) (info : TypeInfo) (layout : MemLayout)
    (hty : prog.types[ty]? = some info) (hmem : info.memory = some layout) (v : Value) (w : Nat)
    (hw : scalarWord info.kind v = some w) :
    storeBytes prog host (fuel + 1) addr ty v =
      liftHost (host.memWrite addr (natBytes w layout.size)) := by
  unfold storeBytes
  simp only [typeInfo, memLayout, expectSome, hty, hmem, pure_bind]
  cases hk : info.kind <;> rw [hk] at hw <;> cases v <;> simp [scalarWord] at hw <;> subst hw <;> rfl

include laws in
/-- A scalar's bytes written in memory read back, and the write keeps the laws' validity. -/
theorem memRead_after_store (fuel addr : Nat) (ty : TypeId) (info : TypeInfo) (layout : MemLayout)
    (hty : prog.types[ty]? = some info) (hmem : info.memory = some layout) (v : Value) (w : Nat)
    (hw : scalarWord info.kind v = some w) (hfit : addr + layout.size ≤ 2 ^ 256)
    (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (h : runI (storeBytes prog host (fuel + 1) addr ty v) st r s = some (.ok (.ok ((), st'), s'))) :
    st' = st ∧ valid r s' ∧
      runI (do pure (bytesNat (← bytesRead host .memory addr layout.size)) : InterpM ρ σ Nat) st r s' =
        some (.ok (.ok (w % 256 ^ layout.size, st), s')) := by
  rw [storeBytes_scalar prog host fuel addr ty info layout hty hmem v w hw] at h
  obtain ⟨hwr, rfl⟩ := runI_liftHost_inv _ _ _ _ _ _ _ h
  have hread := laws.memRead_memWrite _ _ _ _ _ hval (by rw [natBytes_size]; exact hfit) hwr
  rw [natBytes_size] at hread
  refine ⟨rfl, laws.memWrite_valid _ _ _ _ _ hval hwr, ?_⟩
  simp only [bytesRead]
  rw [runI_bind_ok _ _ _ _ _ _ _ _ (runI_liftHost_ok _ _ _ _ _ _ hread), bytesNat_natBytes]
  rfl

include laws in
/-- An integer of its type's range stored in memory, in bytes enough for its bits, is read
    back. -/
theorem storeBytes_loadBytes_int (fuel addr : Nat) (ty : TypeId) (info : TypeInfo) (bits : Nat)
    (signed : Bool) (layout : MemLayout) (hty : prog.types[ty]? = some info)
    (hk : info.kind = .int bits signed) (hb : 0 < bits) (hmem : info.memory = some layout)
    (hsize : bits ≤ 8 * layout.size) (hfit : addr + layout.size ≤ 2 ^ 256) (n : Int)
    (hn : (⟨bits, signed⟩ : IntTy).fits n = true)
    (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (h : runI (storeBytes prog host (fuel + 1) addr ty (.int n)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    valid r s' ∧ runI (loadBytes prog host (fuel + 1) .memory addr ty) st' r s' =
      some (.ok (.ok (.int n, st'), s')) := by
  obtain ⟨rfl, hval', hread⟩ := memRead_after_store prog host laws fuel addr ty info layout hty hmem
    _ ((⟨bits, signed⟩ : IntTy).pattern n) (by simp [scalarWord, hk]) hfit st st' r s s' hval h
  refine ⟨hval', ?_⟩
  unfold loadBytes
  simp only [typeInfo, memLayout, expectSome, hty, hmem, pure_bind, hk]
  have hpat := ofPattern_bytes _ hb _ hsize n hn
  rw [bytesNat_natBytes] at hpat
  rw [runI_bind_ok _ _ _ _ _ _ _ _ hread]
  simp only [hpat]
  rfl

include laws in
/-- A `bool` stored in memory is read back. -/
theorem storeBytes_loadBytes_bool (fuel addr : Nat) (ty : TypeId) (info : TypeInfo)
    (layout : MemLayout) (hty : prog.types[ty]? = some info) (hk : info.kind = .bool)
    (hmem : info.memory = some layout) (hsize : 0 < layout.size) (hfit : addr + layout.size ≤ 2 ^ 256)
    (b : Bool) (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (h : runI (storeBytes prog host (fuel + 1) addr ty (.bool b)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    valid r s' ∧ runI (loadBytes prog host (fuel + 1) .memory addr ty) st' r s' =
      some (.ok (.ok (.bool b, st'), s')) := by
  obtain ⟨rfl, hval', hread⟩ := memRead_after_store prog host laws fuel addr ty info layout hty hmem
    _ (if b then 1 else 0) (by simp [scalarWord, hk]) hfit st st' r s s' hval h
  refine ⟨hval', ?_⟩
  unfold loadBytes
  simp only [typeInfo, memLayout, expectSome, hty, hmem, pure_bind, hk]
  rw [runI_bind_ok _ _ _ _ _ _ _ _ hread]
  have : 1 < 256 ^ layout.size := Nat.one_lt_pow (by omega) (by decide)
  cases b <;> simp [Nat.mod_eq_of_lt this] <;> rfl

include laws in
/-- A pointer that fits its bytes stored in memory is read back. -/
theorem storeBytes_loadBytes_ptr (fuel addr : Nat) (ty : TypeId) (info : TypeInfo)
    (layout : MemLayout) (pointee : TypeId) (ps : AddressSpace) (hty : prog.types[ty]? = some info)
    (hk : info.kind = .ptr pointee ps) (hmem : info.memory = some layout)
    (hfit : addr + layout.size ≤ 2 ^ 256) (a : Nat) (ha : a < 256 ^ layout.size)
    (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (h : runI (storeBytes prog host (fuel + 1) addr ty (.ptr a)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    valid r s' ∧ runI (loadBytes prog host (fuel + 1) .memory addr ty) st' r s' =
      some (.ok (.ok (.ptr a, st'), s')) := by
  obtain ⟨rfl, hval', hread⟩ := memRead_after_store prog host laws fuel addr ty info layout hty hmem
    _ a (by simp [scalarWord, hk]) hfit st st' r s s' hval h
  refine ⟨hval', ?_⟩
  unfold loadBytes
  simp only [typeInfo, memLayout, expectSome, hty, hmem, pure_bind, hk]
  rw [runI_bind_ok _ _ _ _ _ _ _ _ hread, Nat.mod_eq_of_lt ha]
  rfl

include laws in
/-- A fixed string's word that fits its bytes stored in memory is read back. -/
theorem storeBytes_loadBytes_string (fuel addr : Nat) (ty : TypeId) (info : TypeInfo)
    (layout : MemLayout) (capacity : Option Nat) (hty : prog.types[ty]? = some info)
    (hk : info.kind = .string capacity) (hmem : info.memory = some layout)
    (hfit : addr + layout.size ≤ 2 ^ 256) (w : Nat) (hw : w < 256 ^ layout.size)
    (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (h : runI (storeBytes prog host (fuel + 1) addr ty (.word w)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    valid r s' ∧ runI (loadBytes prog host (fuel + 1) .memory addr ty) st' r s' =
      some (.ok (.ok (.word w, st'), s')) := by
  obtain ⟨rfl, hval', hread⟩ := memRead_after_store prog host laws fuel addr ty info layout hty hmem
    _ w (by simp [scalarWord, hk]) hfit st st' r s s' hval h
  refine ⟨hval', ?_⟩
  unfold loadBytes
  simp only [typeInfo, memLayout, expectSome, hty, hmem, pure_bind, hk]
  rw [runI_bind_ok _ _ _ _ _ _ _ _ hread, Nat.mod_eq_of_lt hw]
  rfl

/-- `storeRef` and `loadRef` at a memory address are the byte codecs at the fuel the
    interpreter gives them. -/
theorem storeRef_memory (addr : Nat) (lane : Option Lane) (ty : TypeId) (v : Value) :
    storeRef prog host (.host .memory addr lane) ty v =
      storeBytes prog host (prog.types.size + 1) addr ty v := rfl

theorem loadRef_memory (addr : Nat) (lane : Option Lane) (ty : TypeId) :
    loadRef prog host (.host .memory addr lane) ty =
      loadBytes prog host (prog.types.size + 1) .memory addr ty := rfl

include laws in
/-- Through the functions the machine calls: an integer of its type stored where a reference to
    memory reaches is read back there. -/
theorem storeRef_loadRef_memory_int (addr : Nat) (lane : Option Lane) (ty : TypeId)
    (info : TypeInfo) (bits : Nat) (signed : Bool) (layout : MemLayout)
    (hty : prog.types[ty]? = some info) (hk : info.kind = .int bits signed) (hb : 0 < bits)
    (hmem : info.memory = some layout) (hsize : bits ≤ 8 * layout.size)
    (hfit : addr + layout.size ≤ 2 ^ 256) (n : Int) (hn : (⟨bits, signed⟩ : IntTy).fits n = true)
    (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (h : runI (storeRef prog host (.host .memory addr lane) ty (.int n)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    valid r s' ∧ runI (loadRef prog host (.host .memory addr lane) ty) st' r s' =
      some (.ok (.ok (.int n, st'), s')) :=
  storeBytes_loadBytes_int prog host laws _ addr ty info bits signed layout hty hk hb hmem hsize hfit
    n hn st st' r s s' hval h

end Theorems

end Fe.Sem
