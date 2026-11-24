import Fe.Sem.Theory.HostCodec

/-!
# Scalars in storage and transient storage

What `storeRef` writes of a scalar at a host location of storage or transient storage, `loadRef`
reads back, on any host satisfying `StorageLaws`, from any state the laws' validity predicate
holds of (and the store keeps it): integers, `bool`s, pointers and fixed strings at a whole slot;
integers and `bool`s in a lane, shared with other lanes or alone in its slot; a newtype in its
field's lane (a narrowed one included).  A store changes no other slot of either space, and a
store in a shared lane changes no other lane of its slot.
-/

set_option linter.unusedSimpArgs false

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- Storage or transient storage. -/
def StateSpace (space : AddressSpace) : Prop := space = .storage ∨ space = .transient

/-- The host's read of a slot of a state space. -/
def hostRead (host : Host ρ σ) : AddressSpace → Nat → Fe.M ρ σ Nat
  | .transient => host.tload
  | _ => host.sload

/-- The host's write of a slot of a state space. -/
def hostWrite (host : Host ρ σ) : AddressSpace → Nat → Nat → Fe.M ρ σ Unit
  | .transient => host.tstore
  | _ => host.sstore

theorem stateRead_eq {host : Host ρ σ} {space : AddressSpace} (hsp : StateSpace space) (slot : Nat) :
    stateRead host space slot = liftHost (hostRead host space slot) := by
  rcases hsp with rfl | rfl <;> rfl

theorem stateWrite_eq {host : Host ρ σ} {space : AddressSpace} (hsp : StateSpace space) (slot w : Nat) :
    stateWrite host space slot w = liftHost (hostWrite host space slot w) := by
  rcases hsp with rfl | rfl <;> rfl

theorem runI_liftHost_ok {α : Type} (m : Fe.M ρ σ α) (st : InterpState) (r : ρ) (s s' : σ) (a : α)
    (h : runM m r s = some (.ok (a, s'))) :
    runI (liftHost m : InterpM ρ σ α) st r s = some (.ok (.ok (a, st), s')) := by
  rw [runI_liftHost, h]; rfl

/-- A run of a host operation that succeeds, as a run of `InterpM`. -/
theorem runI_liftHost_inv {α : Type} (m : Fe.M ρ σ α) (st st' : InterpState) (r : ρ) (s s' : σ)
    (a : α) (h : runI (liftHost m : InterpM ρ σ α) st r s = some (.ok (.ok (a, st'), s'))) :
    runM m r s = some (.ok (a, s')) ∧ st' = st := by
  rw [runI_liftHost] at h
  cases hr : runM m r s with
  | none => simp [hr] at h
  | some res => cases res with
    | error => simp [hr] at h
    | ok p => obtain ⟨a', s'⟩ := p; simp [hr] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; simp

section Laws

variable {host : Host ρ σ} {valid : ρ → σ → Prop} (laws : StorageLaws host valid)
include laws

theorem StorageLaws.write_valid {space : AddressSpace} (hsp : StateSpace space) {slot w : Nat}
    {r : ρ} {s s' : σ} (hv : valid r s)
    (h : runM (hostWrite host space slot w) r s = some (.ok ((), s'))) : valid r s' := by
  rcases hsp with rfl | rfl
  · exact laws.sstore_valid _ _ _ _ _ hv h
  · exact laws.tstore_valid _ _ _ _ _ hv h

theorem StorageLaws.read_lt {space : AddressSpace} (hsp : StateSpace space) {slot x : Nat} {r : ρ}
    {s s' : σ} (hv : valid r s) (h : runM (hostRead host space slot) r s = some (.ok (x, s'))) :
    x < 2 ^ 256 := by
  rcases hsp with rfl | rfl
  · exact laws.sload_lt _ _ _ _ _ hv h
  · exact laws.tload_lt _ _ _ _ _ hv h

theorem StorageLaws.read_write {space : AddressSpace} (hsp : StateSpace space) {slot w : Nat}
    {r : ρ} {s s' : σ} (hv : valid r s)
    (h : runM (hostWrite host space slot w) r s = some (.ok ((), s'))) :
    runM (hostRead host space slot) r s' = some (.ok (w % 2 ^ 256, s')) := by
  rcases hsp with rfl | rfl
  · exact laws.sload_sstore _ _ _ _ _ hv h
  · exact laws.tload_tstore _ _ _ _ _ hv h

/-- A write leaves every read of another slot, or of the other state space, as it was. -/
theorem StorageLaws.read_write_ne {space space' : AddressSpace} (hsp : StateSpace space)
    (hsp' : StateSpace space') {slot slot' w x : Nat} {r : ρ} {s s' : σ} (hv : valid r s)
    (hne : space' ≠ space ∨ slot' % 2 ^ 256 ≠ slot % 2 ^ 256)
    (h : runM (hostWrite host space slot w) r s = some (.ok ((), s')))
    (hx : runM (hostRead host space' slot') r s = some (.ok (x, s))) :
    runM (hostRead host space' slot') r s' = some (.ok (x, s')) := by
  rcases hsp with rfl | rfl <;> rcases hsp' with rfl | rfl
  · exact laws.sload_sstore_ne _ _ _ _ _ _ _ hv (by simpa using hne) h hx
  · exact laws.tload_sstore _ _ _ _ _ _ _ hv h hx
  · exact laws.sload_tstore _ _ _ _ _ _ _ hv h hx
  · exact laws.tload_tstore_ne _ _ _ _ _ _ _ hv (by simpa using hne) h hx

theorem StorageLaws.read_pure {space : AddressSpace} (hsp : StateSpace space) {slot x : Nat}
    {r : ρ} {s s' : σ} (hv : valid r s) (h : runM (hostRead host space slot) r s = some (.ok (x, s'))) :
    s' = s := by
  rcases hsp with rfl | rfl
  · exact laws.sload_pure _ _ _ _ _ hv h
  · exact laws.tload_pure _ _ _ _ _ hv h

end Laws

/-- What a run of a host operation gives is determined by where it starts. -/
theorem runM_det {α : Type} {m : Fe.M ρ σ α} {r : ρ} {s : σ} {a b : α} {s₁ s₂ : σ}
    (h₁ : runM m r s = some (.ok (a, s₁))) (h₂ : runM m r s = some (.ok (b, s₂))) :
    a = b ∧ s₁ = s₂ := by
  rw [h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩

namespace Lane

theorem get_mod (l : Lane) (h : l.offset + l.width ≤ 32) (w : Nat) :
    l.get (w % 2 ^ 256) = l.get w := by
  unfold get
  have e : 2 ^ 256 = 2 ^ (8 * l.offset) * (2 ^ (8 * l.width) * 2 ^ (256 - 8 * l.offset - 8 * l.width)) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

/-- A lane store leaves every lane apart from it as it was. -/
theorem get_put_apart (l l' : Lane) (w bits : Nat) (hb : bits < 2 ^ (8 * l.width))
    (hd : l'.offset + l'.width ≤ l.offset ∨ l.offset + l.width ≤ l'.offset) :
    l'.get (l.put w bits) = l'.get w := by
  rcases hd with hd | hd
  · -- Below: the lane's bits are those of the word modulo `2 ^ (8 * l.offset)`.
    have key : ∀ x, l'.get x = l'.get (x % 2 ^ (8 * l.offset)) := by
      intro x
      unfold get
      have e : 2 ^ (8 * l.offset) =
          2 ^ (8 * l'.offset) * (2 ^ (8 * l'.width) * 2 ^ (8 * l.offset - 8 * l'.offset - 8 * l'.width)) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [e, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
    rw [key, put_low, ← key]
  · -- Above: the lane's bits are those of the word divided by the lane's bits and below.
    have key : ∀ x, l'.get x = (x / 2 ^ (8 * l.offset) / 2 ^ (8 * l.width)) /
        2 ^ (8 * l'.offset - 8 * l.offset - 8 * l.width) % 2 ^ (8 * l'.width) := by
      intro x
      unfold get
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.pow_add]
      congr 3; omega
    rw [key, put_high _ _ _ hb, ← key]

/-- An unshared lane's word is below `2 ^ 256`. -/
theorem shift_lt (l : Lane) (h : l.offset + l.width ≤ 32) (bits : Nat) (hb : bits < 2 ^ (8 * l.width)) :
    bits * 2 ^ (8 * l.offset) < 2 ^ 256 := by
  have : 2 ^ (8 * l.width) * 2 ^ (8 * l.offset) ≤ 2 ^ 256 := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)) this

end Lane

theorem pattern_mod (t : IntTy) (hb : t.bits ≤ 256) (n : Int) :
    t.pattern n % 2 ^ 256 = t.pattern n :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (IntTy.pattern_lt t n) (Nat.pow_le_pow_right (by decide) hb))

section Theorems

variable (prog : Program) (host : Host ρ σ) {valid : ρ → σ → Prop} (laws : StorageLaws host valid)

/-- A store of one word: the interpreter's state unchanged, the slot written. -/
theorem stateWrite_inv {space : AddressSpace} (hsp : StateSpace space) {slot w : Nat}
    {st st' : InterpState} {r : ρ} {s s' : σ}
    (h : runI (stateWrite host space slot w) st r s = some (.ok (.ok ((), st'), s'))) :
    runM (hostWrite host space slot w) r s = some (.ok ((), s')) ∧ st' = st := by
  rw [stateWrite_eq hsp] at h
  exact runI_liftHost_inv _ _ _ _ _ _ _ h

include laws in
/-- A word stored at a slot is read back, modulo `2 ^ 256`. -/
theorem stateRead_stateWrite {space : AddressSpace} (hsp : StateSpace space) {slot w : Nat}
    {st : InterpState} {r : ρ} {s s' : σ} (hv : valid r s)
    (h : runM (hostWrite host space slot w) r s = some (.ok ((), s'))) :
    runI (stateRead host space slot) st r s' = some (.ok (.ok (w % 2 ^ 256, st), s')) := by
  rw [stateRead_eq hsp]
  exact runI_liftHost_ok _ _ _ _ _ _ (laws.read_write hsp hv h)

/-- The word a scalar of a type of kind `k` lies in at a whole slot, and the value a word gives
    back. -/
def scalarWord : TyKind → Value → Option Nat
  | .int bits signed, .int n => some ((⟨bits, signed⟩ : IntTy).pattern n)
  | .bool, .bool b => some (if b then 1 else 0)
  | .ptr .., .ptr a => some a
  | .string _, .word w => some w
  | _, _ => none

/-- At a whole slot, `storeState` of a scalar writes its word. -/
theorem storeState_scalar (fuel : Nat) (space : AddressSpace) (slot : Nat) (ty : TypeId)
    (info : TypeInfo) (hty : prog.types[ty]? = some info) (v : Value) (w : Nat)
    (hw : scalarWord info.kind v = some w) :
    storeState prog host (fuel + 1) space slot none ty v = stateWrite host space slot w := by
  unfold storeState
  simp only [typeInfo, expectSome, hty, pure_bind]
  cases hk : info.kind <;> rw [hk] at hw <;> cases v <;> simp [scalarWord] at hw <;> subst hw <;> rfl

include laws in
/-- An integer of its type's range stored at a whole slot is read back. -/
theorem storeState_loadState_int (fuel : Nat) {space : AddressSpace} (hsp : StateSpace space)
    (slot : Nat) (ty : TypeId) (info : TypeInfo) (bits : Nat) (signed : Bool)
    (hty : prog.types[ty]? = some info) (hk : info.kind = .int bits signed) (hb : 0 < bits)
    (hb' : bits ≤ 256) (n : Int) (hn : (⟨bits, signed⟩ : IntTy).fits n = true)
    (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (h : runI (storeState prog host (fuel + 1) space slot none ty (.int n)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    valid r s' ∧ runI (loadState prog host (fuel + 1) space slot none ty) st' r s' =
      some (.ok (.ok (.int n, st'), s')) := by
  rw [storeState_scalar prog host fuel space slot ty info hty _ ((⟨bits, signed⟩ : IntTy).pattern n) (by simp [scalarWord, hk])] at h
  obtain ⟨hw, rfl⟩ := stateWrite_inv host hsp h
  refine ⟨laws.write_valid hsp hval hw, ?_⟩
  unfold loadState
  simp only [typeInfo, expectSome, hty, pure_bind, hk]
  rw [runI_bind_ok _ _ _ _ _ _ _ _ (stateRead_stateWrite host laws hsp hval hw)]
  have hlt := IntTy.pattern_lt ⟨bits, signed⟩ n
  simp only [pattern_mod ⟨bits, signed⟩ hb', Nat.mod_eq_of_lt hlt, IntTy.ofPattern_pattern _ hb n hn]
  rfl

include laws in
/-- A `bool` stored at a whole slot is read back. -/
theorem storeState_loadState_bool (fuel : Nat) {space : AddressSpace} (hsp : StateSpace space)
    (slot : Nat) (ty : TypeId) (info : TypeInfo) (hty : prog.types[ty]? = some info)
    (hk : info.kind = .bool) (b : Bool) (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (h : runI (storeState prog host (fuel + 1) space slot none ty (.bool b)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    valid r s' ∧ runI (loadState prog host (fuel + 1) space slot none ty) st' r s' =
      some (.ok (.ok (.bool b, st'), s')) := by
  rw [storeState_scalar prog host fuel space slot ty info hty _ (if b then 1 else 0) (by simp [scalarWord, hk])] at h
  obtain ⟨hw, rfl⟩ := stateWrite_inv host hsp h
  refine ⟨laws.write_valid hsp hval hw, ?_⟩
  unfold loadState
  simp only [typeInfo, expectSome, hty, pure_bind, hk]
  rw [runI_bind_ok _ _ _ _ _ _ _ _ (stateRead_stateWrite host laws hsp hval hw)]
  cases b <;> rfl

include laws in
/-- A pointer below `2 ^ 256` stored at a whole slot is read back. -/
theorem storeState_loadState_ptr (fuel : Nat) {space : AddressSpace} (hsp : StateSpace space)
    (slot : Nat) (ty : TypeId) (info : TypeInfo) (pointee : TypeId) (ps : AddressSpace)
    (hty : prog.types[ty]? = some info) (hk : info.kind = .ptr pointee ps) (a : Nat)
    (ha : a < 2 ^ 256) (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (h : runI (storeState prog host (fuel + 1) space slot none ty (.ptr a)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    valid r s' ∧ runI (loadState prog host (fuel + 1) space slot none ty) st' r s' =
      some (.ok (.ok (.ptr a, st'), s')) := by
  rw [storeState_scalar prog host fuel space slot ty info hty _ a (by simp [scalarWord, hk])] at h
  obtain ⟨hw, rfl⟩ := stateWrite_inv host hsp h
  refine ⟨laws.write_valid hsp hval hw, ?_⟩
  unfold loadState
  simp only [typeInfo, expectSome, hty, pure_bind, hk]
  rw [runI_bind_ok _ _ _ _ _ _ _ _ (stateRead_stateWrite host laws hsp hval hw), Nat.mod_eq_of_lt ha]
  rfl

include laws in
/-- A fixed string's word below `2 ^ 256` stored at a whole slot is read back. -/
theorem storeState_loadState_string (fuel : Nat) {space : AddressSpace} (hsp : StateSpace space)
    (slot : Nat) (ty : TypeId) (info : TypeInfo) (capacity : Option Nat)
    (hty : prog.types[ty]? = some info) (hk : info.kind = .string capacity) (w : Nat)
    (hw' : w < 2 ^ 256) (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (h : runI (storeState prog host (fuel + 1) space slot none ty (.word w)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    valid r s' ∧ runI (loadState prog host (fuel + 1) space slot none ty) st' r s' =
      some (.ok (.ok (.word w, st'), s')) := by
  rw [storeState_scalar prog host fuel space slot ty info hty _ w (by simp [scalarWord, hk])] at h
  obtain ⟨hw, rfl⟩ := stateWrite_inv host hsp h
  refine ⟨laws.write_valid hsp hval hw, ?_⟩
  unfold loadState
  simp only [typeInfo, expectSome, hty, pure_bind, hk]
  rw [runI_bind_ok _ _ _ _ _ _ _ _ (stateRead_stateWrite host laws hsp hval hw), Nat.mod_eq_of_lt hw']
  rfl

/-- `liftOp` of an arithmetic failure is no success. -/
theorem liftOp_error {α : Type} (e : OpFail) (st st' : InterpState) (r : ρ) (s s' : σ) (a : α) :
    runI (liftOp (.error e : OpResult α) : InterpM ρ σ α) st r s ≠ some (.ok (.ok (a, st'), s')) := by
  cases e <;> simp [liftOp, runI_liftHost, runM, Fe.M.panic, Fe.M.revert, Fe.M.fail, throw,
    throwThe, MonadExceptOf.throw, ReaderT.run, StateT.run, ExceptT.run, ReaderT.bind,
    StateT.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.lift, ExceptT.lift, bind,
    Option.bind, pure, ReaderT.pure, StateT.pure, ExceptT.pure, monadLift, MonadLift.monadLift,
    liftM]

include laws in
/-- What a store of an integer (or a `bool`, as the integer `0` or `1` of 8 bits) in lane `l`
    does: the lane's bits are what `pack` makes of it; the slot is written once, with those bits
    put into the word it held for a shared lane, at the lane's offset for one alone in its slot.
    The interpreter's state is unchanged and the laws' validity kept. -/
theorem storeState_lane_inv (fuel : Nat) {space : AddressSpace} (hsp : StateSpace space)
    (slot : Nat) (l : Lane) (ty : TypeId) (info : TypeInfo) (hty : prog.types[ty]? = some info)
    (t : IntTy) (n : Int) (v : Value)
    (hv : (info.kind = .int t.bits t.signed ∧ v = .int n) ∨
      (info.kind = .bool ∧ t = ⟨8, false⟩ ∧ ∃ b, v = .bool b ∧ n = if b then 1 else 0))
    (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (h : runI (storeState prog host (fuel + 1) space slot (some l) ty v) st r s =
      some (.ok (.ok ((), st'), s'))) :
    st' = st ∧ valid r s' ∧ ∃ packed, l.pack t n = .ok packed ∧ ∃ word,
      runM (hostWrite host space slot word) r s = some (.ok ((), s')) ∧
      (if l.shared then ∃ w₀, runM (hostRead host space slot) r s = some (.ok (w₀, s)) ∧
          word = l.put w₀ packed
        else word = packed * 2 ^ (8 * l.offset)) := by
  unfold storeState at h
  simp only [typeInfo, expectSome, hty, pure_bind] at h
  have h' : runI (do
      let bits ← liftOp (l.pack t n)
      if l.shared then
        let w ← stateRead host space slot
        stateWrite host space slot (l.put w bits)
      else stateWrite host space slot (bits * 2 ^ (8 * l.offset)) : InterpM ρ σ Unit) st r s =
      some (.ok (.ok ((), st'), s')) := by
    rcases hv with ⟨hk, rfl⟩ | ⟨hk, rfl, b, rfl, rfl⟩
    · rw [hk] at h; exact h
    · rw [hk] at h; exact h
  obtain ⟨packed, st₁, s₁, hp, hrest⟩ := runI_bind _ _ _ _ _ _ _ _ h'
  cases hpk : l.pack t n with
  | error e => rw [hpk] at hp; exact absurd hp (liftOp_error _ _ _ _ _ _ _)
  | ok packed' =>
    rw [hpk] at hp
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ hp
    by_cases hsh : l.shared
    · simp only [hsh, ↓reduceIte] at hrest
      obtain ⟨w₀, st₂, s₂, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrest
      rw [stateRead_eq hsp] at h₁
      obtain ⟨hr, rfl⟩ := runI_liftHost_inv _ _ _ _ _ _ _ h₁
      obtain rfl := laws.read_pure hsp hval hr
      obtain ⟨hw, rfl⟩ := stateWrite_inv host hsp h₂
      exact ⟨rfl, laws.write_valid hsp hval hw, _, rfl, _, hw, by simp only [hsh, ↓reduceIte]; exact ⟨_, hr, rfl⟩⟩
    · simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨hw, rfl⟩ := stateWrite_inv host hsp hrest
      exact ⟨rfl, laws.write_valid hsp hval hw, _, rfl, _, hw, by simp [hsh]⟩

include laws in
/-- An integer of its type's range stored in a lane within its slot's word, shared or not, is
    read back in that lane; a narrowed lane (narrower than the type) included, when the store
    succeeds (the value fits the lane). -/
theorem storeState_loadState_lane (fuel : Nat) {space : AddressSpace} (hsp : StateSpace space)
    (slot : Nat) (l : Lane) (hw : 0 < l.width) (hl : l.offset + l.width ≤ 32) (ty : TypeId)
    (info : TypeInfo) (bits : Nat) (signed : Bool) (hty : prog.types[ty]? = some info)
    (hk : info.kind = .int bits signed) (hb : 0 < bits) (n : Int)
    (hn : (⟨bits, signed⟩ : IntTy).fits n = true)
    (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (h : runI (storeState prog host (fuel + 1) space slot (some l) ty (.int n)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    valid r s' ∧ runI (loadState prog host (fuel + 1) space slot (some l) ty) st' r s' =
      some (.ok (.ok (.int n, st'), s')) := by
  obtain ⟨rfl, hval', packed, hp, word, hwr, hword⟩ := storeState_lane_inv prog host laws fuel hsp
    slot l ty info hty ⟨bits, signed⟩ n (.int n) (.inl ⟨hk, rfl⟩) st st' r s s' hval h
  obtain ⟨hpat, hlt⟩ := Lane.ofPattern_pack l ⟨bits, signed⟩ hw hb n hn packed hp
  have hget : l.get word = packed := by
    split at hword
    · obtain ⟨w₀, _, rfl⟩ := hword; exact Lane.get_put l w₀ packed hlt
    · subst hword; exact Lane.get_shift l packed hlt
  refine ⟨hval', ?_⟩
  unfold loadState
  simp only [typeInfo, expectSome, hty, pure_bind, hk]
  rw [runI_bind_ok _ _ _ _ _ _ _ _ (stateRead_stateWrite host laws hsp hval hwr), Lane.get_mod l hl,
    hget, hpat]
  rfl

include laws in
/-- A `bool` stored in a lane within its slot's word is read back in that lane. -/
theorem storeState_loadState_lane_bool (fuel : Nat) {space : AddressSpace} (hsp : StateSpace space)
    (slot : Nat) (l : Lane) (hw : 0 < l.width) (hl : l.offset + l.width ≤ 32) (ty : TypeId)
    (info : TypeInfo) (hty : prog.types[ty]? = some info) (hk : info.kind = .bool) (b : Bool)
    (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (h : runI (storeState prog host (fuel + 1) space slot (some l) ty (.bool b)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    valid r s' ∧ runI (loadState prog host (fuel + 1) space slot (some l) ty) st' r s' =
      some (.ok (.ok (.bool b, st'), s')) := by
  obtain ⟨rfl, hval', packed, hp, word, hwr, hword⟩ := storeState_lane_inv prog host laws fuel hsp
    slot l ty info hty ⟨8, false⟩ (if b then 1 else 0) (.bool b) (.inr ⟨hk, rfl, b, rfl, rfl⟩)
    st st' r s s' hval h
  have hfits : (⟨8, false⟩ : IntTy).fits (if b then 1 else 0) = true := by
    cases b <;> decide
  obtain ⟨hpat, hlt⟩ := Lane.ofPattern_pack l ⟨8, false⟩ hw (by decide) _ hfits packed hp
  have hget : l.get word = packed := by
    split at hword
    · obtain ⟨w₀, _, rfl⟩ := hword; exact Lane.get_put l w₀ packed hlt
    · subst hword; exact Lane.get_shift l packed hlt
  -- The lane holds `1` or `0`: unsigned, `ofPattern` is the bits.
  have hpb : packed = if b then 1 else 0 := by
    rw [Lane.intTy] at hpat
    simp only [IntTy.ofPattern, Nat.mod_eq_of_lt hlt, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte] at hpat
    cases b <;> simp at hpat ⊢ <;> omega
  refine ⟨hval', ?_⟩
  unfold loadState
  simp only [typeInfo, expectSome, hty, pure_bind, hk]
  rw [runI_bind_ok _ _ _ _ _ _ _ _ (stateRead_stateWrite host laws hsp hval hwr), Lane.get_mod l hl,
    hget, hpb]
  cases b <;> rfl

include laws in
/-- A store in a shared lane leaves every lane of its slot apart from it as it was: what a load
    of an integer in such a lane read before the store, it reads after. -/
theorem storeState_lane_frame (fuel fuel' : Nat) {space : AddressSpace} (hsp : StateSpace space)
    (slot : Nat) (l l' : Lane) (hsh : l.shared = true) (hl' : l'.offset + l'.width ≤ 32)
    (hd : l'.offset + l'.width ≤ l.offset ∨ l.offset + l.width ≤ l'.offset) (hw : 0 < l.width)
    (ty : TypeId) (info : TypeInfo) (bits : Nat) (signed : Bool) (hty : prog.types[ty]? = some info)
    (hk : info.kind = .int bits signed) (hb : 0 < bits) (n : Int)
    (hn : (⟨bits, signed⟩ : IntTy).fits n = true)
    (ty' : TypeId) (info' : TypeInfo) (bits' : Nat) (signed' : Bool)
    (hty' : prog.types[ty']? = some info') (hk' : info'.kind = .int bits' signed') (x : Value)
    (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (hx : runI (loadState prog host (fuel' + 1) space slot (some l') ty') st r s =
      some (.ok (.ok (x, st), s)))
    (h : runI (storeState prog host (fuel + 1) space slot (some l) ty (.int n)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    runI (loadState prog host (fuel' + 1) space slot (some l') ty') st' r s' =
      some (.ok (.ok (x, st'), s')) := by
  obtain ⟨rfl, _, packed, hp, word, hwr, hword⟩ := storeState_lane_inv prog host laws fuel hsp
    slot l ty info hty ⟨bits, signed⟩ n (.int n) (.inl ⟨hk, rfl⟩) st st' r s s' hval h
  obtain ⟨_, hlt⟩ := Lane.ofPattern_pack l ⟨bits, signed⟩ hw hb n hn packed hp
  simp only [hsh, ↓reduceIte] at hword
  obtain ⟨w₀, hr₀, rfl⟩ := hword
  unfold loadState at hx ⊢
  simp only [typeInfo, expectSome, hty', pure_bind, hk'] at hx ⊢
  rw [stateRead_eq hsp, runI_bind_ok _ _ _ _ _ _ _ _ (runI_liftHost_ok _ _ _ _ _ _ hr₀)] at hx
  rw [runI_bind_ok _ _ _ _ _ _ _ _ (stateRead_stateWrite host laws hsp hval hwr), Lane.get_mod l' hl',
    Lane.get_put_apart l l' w₀ packed hlt hd]
  obtain ⟨rfl, -, -⟩ := runI_pure _ _ _ _ _ _ _ hx
  rfl

include laws in
/-- A store of a scalar at a slot (whole, or in a lane) changes no other slot of its state space
    and nothing of the other: every read of one gives what it gave before. -/
theorem storeState_scalar_frame (fuel : Nat) {space space' : AddressSpace} (hsp : StateSpace space)
    (hsp' : StateSpace space') (slot slot' : Nat) (lane : Option Lane) (ty : TypeId) (info : TypeInfo)
    (hty : prog.types[ty]? = some info) (v : Value)
    (hscalar : (∃ w, scalarWord info.kind v = some w) ∨ ∃ (l : Lane) (t : IntTy) (n : Int), lane = some l ∧
      ((info.kind = .int t.bits t.signed ∧ v = .int n) ∨
        (info.kind = .bool ∧ t = ⟨8, false⟩ ∧ ∃ b, v = .bool b ∧ n = if b then 1 else 0)))
    (hne : space' ≠ space ∨ slot' % 2 ^ 256 ≠ slot % 2 ^ 256) (x : Nat)
    (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (hx : runM (hostRead host space' slot') r s = some (.ok (x, s)))
    (h : runI (storeState prog host (fuel + 1) space slot lane ty v) st r s =
      some (.ok (.ok ((), st'), s'))) :
    runM (hostRead host space' slot') r s' = some (.ok (x, s')) := by
  rcases hscalar with ⟨w, hw⟩ | ⟨l, t, n, rfl, hv⟩
  · cases lane with
    | none =>
      rw [storeState_scalar prog host fuel space slot ty info hty _ w hw] at h
      obtain ⟨hwr, -⟩ := stateWrite_inv host hsp h
      exact laws.read_write_ne hsp hsp' hval hne hwr hx
    | some l =>
      -- In a lane, only an integer or a `bool` has a word of its own; a pointer or a string is
      -- the slot's word.
      cases hk : info.kind <;> rw [hk] at hw <;> cases v <;> simp [scalarWord] at hw
      · obtain ⟨-, -, -, -, word, hwr, -⟩ := storeState_lane_inv prog host laws fuel hsp slot l
          ty info hty ⟨8, false⟩ _ _ (.inr ⟨hk, rfl, _, rfl, rfl⟩) st st' r s s' hval h
        exact laws.read_write_ne hsp hsp' hval hne hwr hx
      · unfold storeState at h
        simp only [typeInfo, expectSome, hty, pure_bind, hk] at h
        obtain ⟨hwr, -⟩ := stateWrite_inv host hsp h
        exact laws.read_write_ne hsp hsp' hval hne hwr hx
      · obtain ⟨-, -, -, -, word, hwr, -⟩ := storeState_lane_inv prog host laws fuel hsp slot l
          ty info hty ⟨_, _⟩ _ _ (.inl ⟨hk, rfl⟩) st st' r s s' hval h
        exact laws.read_write_ne hsp hsp' hval hne hwr hx
      · unfold storeState at h
        simp only [typeInfo, expectSome, hty, pure_bind, hk] at h
        obtain ⟨hwr, -⟩ := stateWrite_inv host hsp h
        exact laws.read_write_ne hsp hsp' hval hne hwr hx
  · obtain ⟨-, -, -, -, word, hwr, -⟩ := storeState_lane_inv prog host laws fuel hsp slot l ty
      info hty t n v hv st st' r s s' hval h
    exact laws.read_write_ne hsp hsp' hval hne hwr hx

theorem newtype_kind {info : TypeInfo} {width : Nat} {field : TypeId}
    (h : newtype? info = some (width, field)) :
    (∃ fs, info.kind = .tuple fs) ∨ (∃ fs, info.kind = .closure fs) ∨ (∃ fs, info.kind = .struct fs) := by
  have hf : oneField info ≠ none := by
    intro h0
    simp only [newtype?, h0, bind, Option.bind] at h
    split at h <;> try simp at h
    split at h <;> simp at h
  unfold oneField fieldTys at hf
  cases hk : info.kind <;> simp [hk] at hf <;> simp

/-- A newtype that lies in its field's lane is stored as its field, in the lane the reference has,
    else in its own. -/
theorem storeState_newtype (fuel : Nat) (space : AddressSpace) (slot : Nat) (lane : Option Lane)
    (ty : TypeId) (info : TypeInfo) (hty : prog.types[ty]? = some info) (width : Nat) (field : TypeId)
    (hnt : newtype? info = some (width, field)) (x : Value) :
    storeState prog host (fuel + 1) space slot lane ty (.agg #[x]) =
      storeState prog host fuel space slot (some (lane.getD ⟨0, width, false, false⟩)) field x := by
  conv => lhs; unfold storeState
  simp only [typeInfo, expectSome, hty, pure_bind]
  rcases newtype_kind hnt with ⟨fs, hk⟩ | ⟨fs, hk⟩ | ⟨fs, hk⟩ <;> simp only [hk, hnt] <;> rfl

/-- A newtype that lies in its field's lane is loaded as its field. -/
theorem loadState_newtype (fuel : Nat) (space : AddressSpace) (slot : Nat) (lane : Option Lane)
    (ty : TypeId) (info : TypeInfo) (hty : prog.types[ty]? = some info) (width : Nat) (field : TypeId)
    (hnt : newtype? info = some (width, field)) :
    loadState prog host (fuel + 1) space slot lane ty =
      (do pure (.agg #[← loadState prog host fuel space slot
        (some (lane.getD ⟨0, width, false, false⟩)) field])) := by
  conv => lhs; unfold loadState
  simp only [typeInfo, expectSome, hty, pure_bind]
  rcases newtype_kind hnt with ⟨fs, hk⟩ | ⟨fs, hk⟩ | ⟨fs, hk⟩ <;> simp only [hk, hnt]

include laws in
/-- A newtype over an integer (an `Address`, a narrowed `Uint24`, ...) stored in its lane is read
    back, when the store succeeds (a narrowed field's value fits the lane). -/
theorem storeState_loadState_newtype (fuel : Nat) {space : AddressSpace} (hsp : StateSpace space)
    (slot : Nat) (lane : Option Lane) (ty : TypeId) (info : TypeInfo)
    (hty : prog.types[ty]? = some info) (width : Nat) (field : TypeId)
    (hnt : newtype? info = some (width, field))
    (hl : 0 < (lane.getD ⟨0, width, false, false⟩).width ∧
      (lane.getD ⟨0, width, false, false⟩).offset + (lane.getD ⟨0, width, false, false⟩).width ≤ 32)
    (finfo : TypeInfo) (bits : Nat) (signed : Bool) (hfty : prog.types[field]? = some finfo)
    (hk : finfo.kind = .int bits signed) (hb : 0 < bits) (n : Int)
    (hn : (⟨bits, signed⟩ : IntTy).fits n = true)
    (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (h : runI (storeState prog host (fuel + 2) space slot lane ty (.agg #[.int n])) st r s =
      some (.ok (.ok ((), st'), s'))) :
    valid r s' ∧ runI (loadState prog host (fuel + 2) space slot lane ty) st' r s' =
      some (.ok (.ok (.agg #[.int n], st'), s')) := by
  rw [storeState_newtype prog host (fuel + 1) space slot lane ty info hty width field hnt] at h
  obtain ⟨hval', hload⟩ := storeState_loadState_lane prog host laws fuel hsp slot _ hl.1 hl.2 field
    finfo bits signed hfty hk hb n hn st st' r s s' hval h
  refine ⟨hval', ?_⟩
  rw [loadState_newtype prog host (fuel + 1) space slot lane ty info hty width field hnt,
    runI_bind_ok _ _ _ _ _ _ _ _ hload]
  rfl

/-- `storeRef` and `loadRef` at a host location of storage or transient storage are the codecs
    at the fuel the interpreter gives them. -/
theorem storeRef_host {space : AddressSpace} (hsp : StateSpace space) (slot : Nat)
    (lane : Option Lane) (ty : TypeId) (v : Value) :
    storeRef prog host (.host space slot lane) ty v =
      storeState prog host (prog.types.size + 1) space slot lane ty v := by
  rcases hsp with rfl | rfl <;> rfl

theorem loadRef_host {space : AddressSpace} (hsp : StateSpace space) (slot : Nat)
    (lane : Option Lane) (ty : TypeId) :
    loadRef prog host (.host space slot lane) ty =
      loadState prog host (prog.types.size + 1) space slot lane ty := by
  rcases hsp with rfl | rfl <;> rfl

include laws in
/-- Through the functions the machine calls: an integer of its type stored where a reference to
    storage or transient storage reaches, at a whole slot or in a lane within its word, is read
    back there. -/
theorem storeRef_loadRef_int {space : AddressSpace} (hsp : StateSpace space) (slot : Nat)
    (lane : Option Lane) (hl : ∀ l, lane = some l → 0 < l.width ∧ l.offset + l.width ≤ 32)
    (ty : TypeId) (info : TypeInfo) (bits : Nat) (signed : Bool) (hty : prog.types[ty]? = some info)
    (hk : info.kind = .int bits signed) (hb : 0 < bits) (hb' : bits ≤ 256) (n : Int)
    (hn : (⟨bits, signed⟩ : IntTy).fits n = true)
    (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (h : runI (storeRef prog host (.host space slot lane) ty (.int n)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    valid r s' ∧ runI (loadRef prog host (.host space slot lane) ty) st' r s' =
      some (.ok (.ok (.int n, st'), s')) := by
  rw [storeRef_host prog host hsp] at h
  rw [loadRef_host prog host hsp]
  cases lane with
  | none =>
    exact storeState_loadState_int prog host laws _ hsp slot ty info bits signed hty hk hb hb'
      n hn st st' r s s' hval h
  | some l =>
    obtain ⟨hw, hl'⟩ := hl l rfl
    exact storeState_loadState_lane prog host laws _ hsp slot l hw hl' ty info bits signed hty hk hb
      n hn st st' r s s' hval h

include laws in
/-- Through the functions the machine calls: a `bool` stored where a reference to storage or
    transient storage reaches is read back there. -/
theorem storeRef_loadRef_bool {space : AddressSpace} (hsp : StateSpace space) (slot : Nat)
    (lane : Option Lane) (hl : ∀ l, lane = some l → 0 < l.width ∧ l.offset + l.width ≤ 32)
    (ty : TypeId) (info : TypeInfo) (hty : prog.types[ty]? = some info) (hk : info.kind = .bool)
    (b : Bool) (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (h : runI (storeRef prog host (.host space slot lane) ty (.bool b)) st r s =
      some (.ok (.ok ((), st'), s'))) :
    valid r s' ∧ runI (loadRef prog host (.host space slot lane) ty) st' r s' =
      some (.ok (.ok (.bool b, st'), s')) := by
  rw [storeRef_host prog host hsp] at h
  rw [loadRef_host prog host hsp]
  cases lane with
  | none =>
    exact storeState_loadState_bool prog host laws _ hsp slot ty info hty hk b st st' r s s'
      hval h
  | some l =>
    obtain ⟨hw, hl'⟩ := hl l rfl
    exact storeState_loadState_lane_bool prog host laws _ hsp slot l hw hl' ty info hty hk b
      st st' r s s' hval h

include laws in
/-- Through the functions the machine calls: a newtype over an integer stored where a reference
    to storage or transient storage reaches is read back there. -/
theorem storeRef_loadRef_newtype {space : AddressSpace} (hsp : StateSpace space) (slot : Nat)
    (lane : Option Lane) (ty : TypeId) (info : TypeInfo)
    (hty : prog.types[ty]? = some info) (width : Nat) (field : TypeId)
    (hnt : newtype? info = some (width, field))
    (hl : 0 < (lane.getD ⟨0, width, false, false⟩).width ∧
      (lane.getD ⟨0, width, false, false⟩).offset + (lane.getD ⟨0, width, false, false⟩).width ≤ 32)
    (finfo : TypeInfo) (bits : Nat) (signed : Bool) (hfty : prog.types[field]? = some finfo)
    (hk : finfo.kind = .int bits signed) (hb : 0 < bits) (n : Int)
    (hn : (⟨bits, signed⟩ : IntTy).fits n = true)
    (st st' : InterpState) (r : ρ) (s s' : σ) (hval : valid r s)
    (h : runI (storeRef prog host (.host space slot lane) ty (.agg #[.int n])) st r s =
      some (.ok (.ok ((), st'), s'))) :
    valid r s' ∧ runI (loadRef prog host (.host space slot lane) ty) st' r s' =
      some (.ok (.ok (.agg #[.int n], st'), s')) := by
  rw [storeRef_host prog host hsp] at h
  rw [loadRef_host prog host hsp]
  -- The table has the newtype and its field, so the fuel is at least 2.
  obtain ⟨k, hk2⟩ : ∃ k, prog.types.size + 1 = k + 2 := by
    have := (Array.getElem?_eq_some_iff.mp hty).1
    exact ⟨prog.types.size - 1, by omega⟩
  rw [hk2] at h ⊢
  exact storeState_loadState_newtype prog host laws k hsp slot lane ty info hty width field hnt hl
    finfo bits signed hfty hk hb n hn st st' r s s' hval h

end Theorems

end Fe.Sem

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- A scalar load unfolds in one step at any fuel: the codecs consume fuel only for the parts
    of an aggregate. -/
theorem loadState_int_eq (prog : Program) (host : Host ρ σ) (fuel : Nat) (space : AddressSpace)
    (slot : Nat) (lane : Option Lane) (ty : TypeId) (info : TypeInfo) (bits : Nat) (signed : Bool)
    (hty : prog.types[ty]? = some info) (hk : info.kind = .int bits signed) :
    loadState prog host fuel space slot lane ty =
      (do let w ← stateRead host space slot
          pure (.int (match lane with
            | none => (⟨bits, signed⟩ : IntTy).ofPattern (w % 2 ^ bits)
            | some l => (l.intTy ⟨bits, signed⟩).ofPattern (l.get w)))) := by
  rw [loadState]
  simp only [typeInfo, expectSome, hty, pure_bind, hk]
  cases lane <;> rfl

/-- A scalar store unfolds in one step at any fuel. -/
theorem storeState_int_eq (prog : Program) (host : Host ρ σ) (fuel : Nat) (space : AddressSpace)
    (slot : Nat) (ty : TypeId) (info : TypeInfo) (bits : Nat) (signed : Bool) (n : Int)
    (hty : prog.types[ty]? = some info) (hk : info.kind = .int bits signed) :
    storeState prog host fuel space slot none ty (.int n) =
      stateWrite host space slot ((⟨bits, signed⟩ : IntTy).pattern n) := by
  rw [storeState]
  simp only [typeInfo, expectSome, hty, pure_bind, hk]

end Fe.Sem
