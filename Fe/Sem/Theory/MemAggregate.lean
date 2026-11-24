import Fe.Sem.Theory.MemCodec
import Fe.Sem.Theory.Run

/-!
# Aggregates in memory

`storeBytes` followed by `loadBytes` gives back any value of its type, aggregates and enums
included, and `storeBytes` changes no byte outside the value's extent, on any host satisfying
`MemoryLaws`, from a state the laws' validity holds of.

The proof goes through `Stored`: a value lies at an address of memory in a host state when each
of its scalars' bytes read back (without changing the state) as bytes that decode to the scalar,
at the address `loadBytes` reads it.  Then

* `load_of_stored`: what is `Stored` is what `loadBytes` reads;
* `stored_keep`: `Stored` is kept by a change of the host state that keeps every read outside
  the value's extent (`KeepsOutside`);
* `storeBytes_stored`: `storeBytes` keeps validity, changes nothing outside the value's extent,
  leaves the interpreter's state, and leaves the value `Stored`.

The extent of a value of `ty` at `addr` is `[addr, addr + memSize prog ty)`, below `2 ^ 256`.  The
layout facts the proofs need of the type table are `MemWF`: each scalar fits its bytes, and the
parts of an aggregate lie within it and apart.  The serializer's layouts (sums of sizes on EVM)
have them; `Program.check` does not check them.
-/

set_option linter.unusedSimpArgs false

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- A read of `len` bytes at `addr` in host state `s` gives `bytes` and changes nothing. -/
def Reads (host : Host ρ σ) (r : ρ) (s : σ) (addr len : Nat) (bytes : ByteArray) : Prop :=
  runM (host.memRead addr len) r s = some (.ok (bytes, s))

/-- Every read outside `[lo, hi)` that gives some bytes in `s` gives them in `s'`. -/
def KeepsOutside (host : Host ρ σ) (r : ρ) (lo hi : Nat) (s s' : σ) : Prop :=
  ∀ addr len bytes, addr + len ≤ 2 ^ 256 → addr + len ≤ lo ∨ hi ≤ addr →
    Reads host r s addr len bytes → Reads host r s' addr len bytes

theorem KeepsOutside.refl (host : Host ρ σ) (r : ρ) (lo hi : Nat) (s : σ) :
    KeepsOutside host r lo hi s s := fun _ _ _ _ _ h => h

theorem KeepsOutside.trans {host : Host ρ σ} {r : ρ} {lo hi : Nat} {s₁ s₂ s₃ : σ}
    (h₁ : KeepsOutside host r lo hi s₁ s₂) (h₂ : KeepsOutside host r lo hi s₂ s₃) :
    KeepsOutside host r lo hi s₁ s₃ := fun a n b hb hd h => h₂ a n b hb hd (h₁ a n b hb hd h)

/-- What keeps everything outside a range keeps everything outside a larger one. -/
theorem KeepsOutside.widen {host : Host ρ σ} {r : ρ} {lo hi lo' hi' : Nat} {s s' : σ}
    (h : KeepsOutside host r lo hi s s') (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    KeepsOutside host r lo' hi' s s' := fun a n b hb hd hr => h a n b hb (by omega) hr

/-- `R` relates the lists pointwise. -/
inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall2 R [] []
  | cons {a b l l'} : R a b → Forall2 R l l' → Forall2 R (a :: l) (b :: l')

/-- The bytes a value of `ty` takes in memory, `0` without a layout. -/
def memSize (prog : Program) (ty : TypeId) : Nat :=
  (((prog.types[ty]?).bind (·.memory)).map (·.size)).getD 0

theorem memSize_eq {prog : Program} {ty : TypeId} {info : TypeInfo} {layout : MemLayout}
    (hty : prog.types[ty]? = some info) (hmem : info.memory = some layout) :
    memSize prog ty = layout.size := by
  simp [memSize, hty, hmem]

/-- The parts `parts` (each a type and its offset from `base`) of a value of `hi` bytes lie in
    `[lo, hi)` and apart. -/
def PartsFit (prog : Program) (base lo hi : Nat) (parts : List (TypeId × Nat)) : Prop :=
  (∀ p ∈ parts, lo ≤ base + p.2 ∧ base + p.2 + memSize prog p.1 ≤ hi) ∧
    parts.Pairwise fun p q => p.2 + memSize prog p.1 ≤ q.2 ∨ q.2 + memSize prog q.1 ≤ p.2

/-- The memory layout facts of one type that the codec proofs need. -/
def MemTypeWF (prog : Program) (info : TypeInfo) (layout : MemLayout) : Prop :=
  match info.kind with
  | .int bits _ => 0 < bits ∧ bits ≤ 8 * layout.size
  | .bool => 0 < layout.size
  | .ptr .. | .string _ => 32 ≤ layout.size
  | .array elem len => len * memSize prog elem ≤ layout.size
  | .tuple _ | .closure _ | .struct _ => ∀ tys offs, fieldTys info = some tys →
      layout.offsets = some (.product (some offs)) →
      PartsFit prog 0 0 layout.size (tys.zip offs).toList
  | .enum variants => ∀ tagBytes payload (vo : Array (Array Nat)),
      layout.offsets = some (.enum tagBytes payload (some vo)) →
      variants.size ≤ 256 ^ tagBytes ∧ tagBytes ≤ layout.size ∧
      ∀ v (hv : v < variants.size) offs, vo[v]? = some offs →
        PartsFit prog payload tagBytes layout.size (variants[v].fields.zip offs).toList
  | _ => True

/-- The memory layout facts of every type of the table. -/
def MemWF (prog : Program) : Prop :=
  ∀ (ty : TypeId) info layout, prog.types[ty]? = some info → info.memory = some layout →
    MemTypeWF prog info layout

/-- `v` of type `ty` lies at `addr` of memory in host state `s`: each scalar's bytes read back
    as bytes that decode to it, at the address `loadBytes` reads it. -/
def Stored (prog : Program) (host : Host ρ σ) (r : ρ) (s : σ) : Nat → Nat → TypeId → Value → Prop
  | 0, _, _, _ => False
  | fuel + 1, addr, ty, v =>
    ∃ info layout, prog.types[ty]? = some info ∧ info.memory = some layout ∧
    match info.kind, v with
    | .int bits signed, .int n => ∃ bytes, Reads host r s addr layout.size bytes ∧
        (⟨bits, signed⟩ : IntTy).ofPattern (bytesNat bytes) = n
    | .bool, .bool b => ∃ bytes, Reads host r s addr layout.size bytes ∧ (bytesNat bytes != 0) = b
    | .ptr .., .ptr p => ∃ bytes, Reads host r s addr layout.size bytes ∧ bytesNat bytes = p
    | .string _, .word w => ∃ bytes, Reads host r s addr layout.size bytes ∧ bytesNat bytes = w
    | .item, .item => True
    | .array elem len, .agg xs => ∃ einfo elayout, prog.types[elem]? = some einfo ∧
        einfo.memory = some elayout ∧
        Forall2 (fun i x => Stored prog host r s fuel ((addr + i * elayout.size) % wordMod) elem x)
          (List.range len) xs.toList
    | .tuple _, .agg xs | .closure _, .agg xs | .struct _, .agg xs => ∃ tys offs,
        fieldTys info = some tys ∧ layout.offsets = some (.product (some offs)) ∧
        tys.size = offs.size ∧
        Forall2 (fun (p : TypeId × Nat) x => Stored prog host r s fuel ((addr + p.2) % wordMod) p.1 x)
          (tys.zip offs).toList xs.toList
    | .enum variants, .variant tag xs => ∃ tagBytes payload vo offs,
        layout.offsets = some (.enum tagBytes payload (some vo)) ∧
        ∃ (h : tag < variants.size), vo[tag]? = some offs ∧
        (∃ bytes, Reads host r s addr tagBytes bytes ∧ bytesNat bytes = tag) ∧
        variants[tag].fields.size = offs.size ∧
        Forall2
          (fun (p : TypeId × Nat) x => Stored prog host r s fuel ((addr + (payload + p.2)) % wordMod) p.1 x)
          (variants[tag].fields.zip offs).toList xs.toList
    | _, _ => False

theorem runI_pure_eq {α : Type} (a : α) (st : InterpState) (r : ρ) (s : σ) :
    runI (pure a : InterpM ρ σ α) st r s = some (.ok (.ok (a, st), s)) := rfl

/-- A `mapM` each of whose steps reads a value and changes nothing reads the list of them. -/
theorem runI_mapM {α β : Type} (f : α → InterpM ρ σ β) (st : InterpState) (r : ρ) (s : σ) :
    ∀ {l : List α} {xs : List β},
      Forall2 (fun a x => runI (f a) st r s = some (.ok (.ok (x, st), s))) l xs →
      runI (l.mapM f) st r s = some (.ok (.ok (xs, st), s))
  | _, _, .nil => rfl
  | _, _, .cons h rest => by
    rw [List.mapM_cons, runI_bind_ok _ _ _ _ _ _ _ _ h, runI_bind_ok _ _ _ _ _ _ _ _ (runI_mapM f st r s rest)]
    rfl

theorem Forall2.imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {l : List α} {l' : List β}, Forall2 R l l' → Forall2 S l l'
  | _, _, .nil => .nil
  | _, _, .cons hab rest => .cons (h _ _ hab) (Forall2.imp h rest)

theorem runI_scalar (host : Host ρ σ) (r : ρ) (s : σ) (st : InterpState) (addr n : Nat)
    (bytes : ByteArray) (h : Reads host r s addr n bytes) :
    runI (do pure (bytesNat (← liftHost (host.memRead addr n))) : InterpM ρ σ Nat) st r s =
      some (.ok (.ok (bytesNat bytes, st), s)) := by
  rw [runI_bind_ok _ _ _ _ _ _ _ _ (runI_liftHost_ok _ _ _ _ _ _ h)]; rfl

/-- What is `Stored` is what `loadBytes` reads, and the read changes nothing. -/
theorem load_of_stored (prog : Program) (host : Host ρ σ) (r : ρ) (s : σ) (st : InterpState) :
    ∀ (fuel addr : Nat) (ty : TypeId) (v : Value), Stored prog host r s fuel addr ty v →
      runI (loadBytes prog host fuel .memory addr ty) st r s = some (.ok (.ok (v, st), s))
  | 0, _, _, _, h => by simp [Stored] at h
  | fuel + 1, addr, ty, v, h => by
    obtain ⟨info, layout, hty, hmem, h⟩ := h
    unfold loadBytes
    simp only [typeInfo, memLayout, expectSome, hty, hmem, pure_bind, bytesRead]
    cases hk : info.kind <;> rw [hk] at h <;> cases v <;> simp only at h <;> dsimp only
    case int.int =>
      obtain ⟨bytes, hr, rfl⟩ := h
      rw [runI_bind_ok _ _ _ _ _ _ _ _ (runI_scalar host r s st _ _ _ hr)]; rfl
    case bool.bool =>
      obtain ⟨bytes, hr, rfl⟩ := h
      rw [runI_bind_ok _ _ _ _ _ _ _ _ (runI_scalar host r s st _ _ _ hr)]; rfl
    case ptr.ptr =>
      obtain ⟨bytes, hr, rfl⟩ := h
      rw [runI_bind_ok _ _ _ _ _ _ _ _ (runI_scalar host r s st _ _ _ hr)]; rfl
    case string.word =>
      obtain ⟨bytes, hr, rfl⟩ := h
      rw [runI_bind_ok _ _ _ _ _ _ _ _ (runI_scalar host r s st _ _ _ hr)]; rfl
    case item.item => rfl
    case array.agg elem len xs =>
      obtain ⟨einfo, elayout, he, hem, hall⟩ := h
      simp only [he, hem, pure_bind]
      have := runI_mapM (fun i => loadBytes prog host fuel .memory ((addr + i * elayout.size) % wordMod) elem)
        st r s (Forall2.imp (fun _ _ h => load_of_stored prog host r s st fuel _ _ _ h) hall)
      rw [runI_bind_ok _ _ _ _ _ _ _ _ this]
      simp only [Array.toArray_toList]; rfl
    case enum.variant variants tag xs =>
      obtain ⟨tagBytes, payload, vo, offs, ho, htag, hvo, ⟨bytes, hr, hbt⟩, hsz, hall⟩ := h
      simp only [ho, pure_bind]
      rw [runI_bind_ok _ _ _ _ _ _ _ _ (runI_liftHost_ok _ _ _ _ _ _ hr)]
      simp only [hbt, htag, ↓reduceDIte, expectSome, hvo, pure_bind, zipExact, hsz, beq_self_eq_true,
        ↓reduceIte]
      have := runI_mapM (fun (p : TypeId × Nat) =>
          loadBytes prog host fuel .memory ((addr + (payload + p.2)) % wordMod) p.1)
        st r s (Forall2.imp (fun _ _ h => load_of_stored prog host r s st fuel _ _ _ h) hall)
      rw [runI_bind_ok _ _ _ _ _ _ _ _ this]
      simp only [Array.toArray_toList]; rfl
    all_goals
      obtain ⟨tys, offs, hf, ho, hsz, hall⟩ := h
      simp only [hf, ho, expectSome, pure_bind, zipExact, hsz, beq_self_eq_true, ↓reduceIte]
      have := runI_mapM (fun (p : TypeId × Nat) =>
          loadBytes prog host fuel .memory ((addr + p.2) % wordMod) p.1)
        st r s (Forall2.imp (fun _ _ h => load_of_stored prog host r s st fuel _ _ _ h) hall)
      rw [runI_bind_ok _ _ _ _ _ _ _ _ this]
      simp only [Array.toArray_toList]; rfl

theorem Forall2.imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, (∀ a ∈ l, ∀ b, R a b → S a b) → Forall2 R l l' → Forall2 S l l'
  | _, _, _, .nil => .nil
  | _, _, h, .cons hab rest =>
    .cons (h _ (List.mem_cons_self ..) _ hab)
      (Forall2.imp_mem (fun a ha b => h a (List.mem_cons_of_mem _ ha) b) rest)

theorem mod_wordMod {a : Nat} (h : a < wordMod) : a % wordMod = a := Nat.mod_eq_of_lt h

/-- `Stored` is kept by a change of the host state that keeps every read outside a range the
    value's extent lies outside. -/
theorem stored_keep (prog : Program) (host : Host ρ σ) (r : ρ) (wf : MemWF prog) (lo hi : Nat)
    (s s' : σ) (hkeep : KeepsOutside host r lo hi s s') :
    ∀ (fuel addr : Nat) (ty : TypeId) (v : Value), Stored prog host r s fuel addr ty v →
      addr + memSize prog ty < wordMod → (addr + memSize prog ty ≤ lo ∨ hi ≤ addr) →
      Stored prog host r s' fuel addr ty v
  | 0, _, _, _, h, _, _ => by simp [Stored] at h
  | fuel + 1, addr, ty, v, h, hfit, hout => by
    obtain ⟨info, layout, hty, hmem, h⟩ := h
    have hwf := wf ty info layout hty hmem
    rw [memSize_eq hty hmem] at hfit hout
    refine ⟨info, layout, hty, hmem, ?_⟩
    unfold MemTypeWF at hwf
    cases hk : info.kind <;> rw [hk] at h hwf <;> cases v <;> simp only at h hwf ⊢
    case int.int | bool.bool | ptr.ptr | string.word =>
      obtain ⟨bytes, hr, hv⟩ := h
      exact ⟨bytes, hkeep _ _ _ (by unfold wordMod at hfit; omega) hout hr, hv⟩
    case array.agg elem len xs =>
      obtain ⟨einfo, elayout, he, hem, hall⟩ := h
      refine ⟨einfo, elayout, he, hem, Forall2.imp_mem (fun i hi' x hx => ?_) hall⟩
      rw [memSize_eq he hem] at hwf
      have hi'' := List.mem_range.mp hi'
      have hle : i * elayout.size + elayout.size ≤ layout.size := by
        have := Nat.mul_le_mul_right elayout.size (show i + 1 ≤ len by omega)
        rw [Nat.succ_mul] at this; omega
      rw [mod_wordMod (by omega)] at hx ⊢
      exact stored_keep prog host r wf lo hi s s' hkeep fuel _ _ _ hx
        (by rw [memSize_eq he hem]; omega) (by rw [memSize_eq he hem]; omega)
    case enum.variant variants tag xs =>
      obtain ⟨tagBytes, payload, vo, offs, ho, htag, hvo, ⟨bytes, hr, hbt⟩, hsz, hall⟩ := h
      obtain ⟨_, htb, hparts⟩ := hwf tagBytes payload vo ho
      obtain ⟨hin, _⟩ := hparts tag htag offs hvo
      refine ⟨tagBytes, payload, vo, offs, ho, htag, hvo,
        ⟨bytes, hkeep _ _ _ (by unfold wordMod at hfit; omega) (by omega) hr, hbt⟩, hsz,
        Forall2.imp_mem (fun p hp x hx => ?_) hall⟩
      have := hin p hp
      rw [mod_wordMod (by omega)] at hx ⊢
      exact stored_keep prog host r wf lo hi s s' hkeep fuel _ _ _ hx (by omega) (by omega)
    all_goals
      obtain ⟨tys, offs, hf, ho, hsz, hall⟩ := h
      obtain ⟨hin, _⟩ := hwf tys offs hf ho
      refine ⟨tys, offs, hf, ho, hsz, Forall2.imp_mem (fun p hp x hx => ?_) hall⟩
      have := hin p hp
      rw [mod_wordMod (by omega)] at hx ⊢
      exact stored_keep prog host r wf lo hi s s' hkeep fuel _ _ _ hx (by omega) (by omega)

/-- A `forM` of stores, each keeping the laws' validity, everything outside its part's extent
    `ext b`, and leaving its part as `P` says, with each part's `P` kept by the stores of the parts
    after it: the stores leave the interpreter's state, keep validity, keep every property each
    part's extent keeps, and leave every part as `P` says. -/
theorem runI_forM_stores {β : Type} (host : Host ρ σ) (r : ρ) (valid : ρ → σ → Prop)
    (f : β → InterpM ρ σ Unit) (ext : β → Nat × Nat) (P : β → σ → Prop) :
    ∀ (L : List β),
      (∀ b ∈ L, ∀ st st' s s', valid r s → runI (f b) st r s = some (.ok (.ok ((), st'), s')) →
        st' = st ∧ valid r s' ∧ KeepsOutside host r (ext b).1 (ext b).2 s s' ∧ P b s') →
      L.Pairwise (fun b c => ∀ t t', P b t → KeepsOutside host r (ext c).1 (ext c).2 t t' → P b t') →
      ∀ st st' s s', valid r s → runI (L.forM f) st r s = some (.ok (.ok ((), st'), s')) →
        st' = st ∧ valid r s' ∧
        (∀ Q : σ → Prop, (∀ b ∈ L, ∀ t t', Q t → KeepsOutside host r (ext b).1 (ext b).2 t t' → Q t') →
          Q s → Q s') ∧
        ∀ b ∈ L, P b s'
  | [], _, _, st, st', s, s', hv, h => by
    obtain ⟨_, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨rfl, hv, fun _ _ hq => hq, fun _ hb => nomatch hb⟩
  | b :: L, hstep, hpair, st, st', s, s', hv, h => by
    obtain ⟨u, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨rfl, hv₁, hk₁, hP₁⟩ := hstep b (List.mem_cons_self ..) _ _ _ _ hv h₁
    obtain ⟨hafter, hrest⟩ := List.pairwise_cons.mp hpair
    obtain ⟨rfl, hv', hQ, hPs⟩ := runI_forM_stores host r valid f ext P L
      (fun c hc => hstep c (List.mem_cons_of_mem _ hc)) hrest _ _ _ _ hv₁ h₂
    refine ⟨rfl, hv', fun Q hQb hq => hQ Q (fun c hc => hQb c (List.mem_cons_of_mem _ hc))
      (hQb b (List.mem_cons_self ..) _ _ hq hk₁), fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hQ (P c) (fun d hd t t' hp hk => hafter d hd t t' hp hk) hP₁
    · exact hPs c hc

/-- Keeping everything outside each of some parts within `[lo, hi)` keeps everything outside
    `[lo, hi)`. -/
theorem keeps_of_parts {β : Type} (host : Host ρ σ) (r : ρ) (ext : β → Nat × Nat) (L : List β)
    (lo hi : Nat) (hin : ∀ b ∈ L, lo ≤ (ext b).1 ∧ (ext b).2 ≤ hi) (s s' : σ)
    (hQ : ∀ Q : σ → Prop, (∀ b ∈ L, ∀ t t', Q t → KeepsOutside host r (ext b).1 (ext b).2 t t' → Q t') →
      Q s → Q s') :
    KeepsOutside host r lo hi s s' := fun a n bytes hbound hout hr =>
  hQ (fun t => Reads host r t a n bytes)
    (fun b hb _ _ hq hk => hk a n bytes hbound (by have := hin b hb; omega) hq) hr

theorem forall2_of_zip {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, l.length = l'.length → (∀ p ∈ l.zip l', R p.1 p.2) → Forall2 R l l'
  | [], [], _, _ => .nil
  | a :: l, b :: l', hl, h =>
    .cons (h (a, b) (List.mem_cons_self ..))
      (forall2_of_zip (by simpa using hl) (fun p hp => h p (List.mem_cons_of_mem _ hp)))

theorem forall2_range' {β : Type} {R : Nat → β → Prop} :
    ∀ (xs : List β) (k : Nat), (∀ p ∈ xs.zipIdx k, R p.2 p.1) → Forall2 R (List.range' k xs.length) xs
  | [], _, _ => .nil
  | x :: xs, k, h => by
    rw [List.length_cons, List.range'_succ]
    rw [List.zipIdx_cons] at h
    exact .cons (h (x, k) (List.mem_cons_self ..))
      (forall2_range' xs (k + 1) (fun p hp => h p (List.mem_cons_of_mem _ hp)))

theorem pairwise_zipIdx {β : Type} : ∀ (xs : List β) (k : Nat),
    (xs.zipIdx k).Pairwise (fun p q => p.2 < q.2)
  | [], _ => .nil
  | x :: xs, k => by
    rw [List.zipIdx_cons]
    refine List.pairwise_cons.mpr ⟨fun q hq => ?_, pairwise_zipIdx xs (k + 1)⟩
    obtain ⟨q1, q2⟩ := q
    have := (List.mem_zipIdx hq).1
    simp only; omega

theorem mem_zip_zip {α β γ : Type} : ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ} {a : α} {b : β} {c : γ},
    ((a, b), c) ∈ (l₁.zip l₂).zip l₃ → (a, c) ∈ l₁.zip l₃ ∧ (a, b) ∈ l₁.zip l₂
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, _, _, h => by simp at h
  | x :: l₁, y :: l₂, z :: l₃, a, b, c, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h ⊢
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | h
    · simp
    · have := mem_zip_zip h
      exact ⟨Or.inr this.1, Or.inr this.2⟩

theorem pairwise_zip_left {α β : Type} {R : α → α → Prop} :
    ∀ {l : List α} {l' : List β}, l.Pairwise R → (l.zip l').Pairwise (fun p q => R p.1 q.1)
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: l, b :: l', h => by
    rw [List.zip_cons_cons]
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    exact List.pairwise_cons.mpr ⟨fun q hq => ha q.1 (List.of_mem_zip hq).1, pairwise_zip_left hl⟩

theorem mem_zip_map {α β γ : Type} (g : α → γ) :
    ∀ {l : List α} {l' : List β} {c : γ} {b : β}, (c, b) ∈ (l.map g).zip l' →
      ∃ a, g a = c ∧ (a, b) ∈ l.zip l'
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l, b' :: l', c, b, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨a, rfl, List.mem_cons_self ..⟩
    · obtain ⟨a', ha, hm⟩ := mem_zip_map g h
      exact ⟨a', ha, List.mem_cons_of_mem _ hm⟩

/-- The stores of the fields of a product or variant: given the store of each field (`ih`, the
    induction hypothesis of `storeBytes_stored`), the fields, at `pos off` = `addr + base + off`,
    within `[addr + lo, addr + size)` and apart (`PartsFit`), are all `Stored` after them; the
    stores keep validity and every property each field's extent keeps. -/
theorem fields_stored (prog : Program) (host : Host ρ σ) {valid : ρ → σ → Prop} (r : ρ)
    (wf : MemWF prog) (cells : Array (Option Value)) (fuel : Nat)
    (ih : ∀ (addr : Nat) (ty : TypeId) (v : Value) (st st' : InterpState) (s s' : σ),
      valid r s → hasType prog cells fuel ty v = true → addr + memSize prog ty < wordMod →
      runI (storeBytes prog host fuel addr ty v) st r s = some (.ok (.ok ((), st'), s')) →
      st' = st ∧ valid r s' ∧ KeepsOutside host r addr (addr + memSize prog ty) s s' ∧
        Stored prog host r s' fuel addr ty v)
    (addr base lo size : Nat) (hfit : addr + size < 2 ^ 256) (L : List (TypeId × Nat))
    (hparts : PartsFit prog base lo size L) (xs : List Value) (hlen : L.length = xs.length)
    (htyped : ∀ p ∈ L.zip xs, hasType prog cells fuel p.1.1 p.2 = true)
    (pos : Nat → Nat) (hpos : ∀ off, base + off ≤ size → pos off = addr + base + off)
    (f : (TypeId × Nat) × Value → InterpM ρ σ Unit)
    (hf : ∀ t off x, f ((t, off), x) = storeBytes prog host fuel (pos off) t x)
    (st st' : InterpState) (s s' : σ) (hval : valid r s)
    (h : runI ((L.zip xs).forM f) st r s = some (.ok (.ok ((), st'), s'))) :
    st' = st ∧ valid r s' ∧
      (∀ Q : σ → Prop, (∀ p ∈ L, ∀ t t', Q t →
          KeepsOutside host r (addr + base + p.2) (addr + base + p.2 + memSize prog p.1) t t' → Q t') →
        Q s → Q s') ∧
      Forall2 (fun (p : TypeId × Nat) x => Stored prog host r s' fuel (pos p.2) p.1 x) L xs := by
  obtain ⟨hin, hdisj⟩ := hparts
  have hin' : ∀ p ∈ L.zip xs, lo ≤ base + p.1.2 ∧ base + p.1.2 + memSize prog p.1.1 ≤ size :=
    fun p hp => hin p.1 (List.of_mem_zip hp).1
  obtain ⟨rfl, hval', hQ, hP⟩ := runI_forM_stores host r valid f
    (fun p => (addr + base + p.1.2, addr + base + p.1.2 + memSize prog p.1.1))
    (fun p t => Stored prog host r t fuel (pos p.1.2) p.1.1 p.2) (L.zip xs)
    (fun p hp st₀ st₀' s₀ s₀' hv₀ hrun => by
      obtain ⟨⟨t, off⟩, x⟩ := p
      have hb := hin' _ hp
      dsimp only at hb ⊢
      rw [hf] at hrun
      have := ih (pos off) t x st₀ st₀' s₀ s₀' hv₀ (htyped _ hp)
        (by rw [hpos off (by omega)]; unfold wordMod; omega) hrun
      rw [hpos off (by omega)] at this ⊢
      exact this)
    ((pairwise_zip_left hdisj).imp_of_mem fun {p q} hp hq hd t t' hPt hk => by
      obtain ⟨⟨t₁, o₁⟩, x⟩ := p
      obtain ⟨⟨t₂, o₂⟩, y⟩ := q
      have h₁ := hin' _ hp
      have h₂ := hin' _ hq
      dsimp only at h₁ h₂ hd hPt hk ⊢
      rw [hpos o₁ (by omega)] at hPt ⊢
      exact stored_keep prog host r wf _ _ t t' hk fuel _ t₁ x hPt (by unfold wordMod; omega)
        (by omega))
    _ _ _ _ hval h
  refine ⟨rfl, hval', fun Q hQb => hQ Q (fun p hp => hQb p.1 (List.of_mem_zip hp).1), ?_⟩
  exact forall2_of_zip hlen (fun p hp => hP p hp)

/-- `storeBytes` of a value of its type, at an extent below `2 ^ 256`, from a valid state: it
    leaves the interpreter's state, keeps validity, changes nothing outside the value's extent,
    and leaves the value `Stored` at its address. -/
theorem storeBytes_stored (prog : Program) (host : Host ρ σ) {valid : ρ → σ → Prop}
    (laws : MemoryLaws host valid) (r : ρ) (wf : MemWF prog) (cells : Array (Option Value)) :
    ∀ (fuel addr : Nat) (ty : TypeId) (v : Value) (st st' : InterpState) (s s' : σ),
      valid r s → hasType prog cells fuel ty v = true → addr + memSize prog ty < wordMod →
      runI (storeBytes prog host fuel addr ty v) st r s = some (.ok (.ok ((), st'), s')) →
      st' = st ∧ valid r s' ∧ KeepsOutside host r addr (addr + memSize prog ty) s s' ∧
        Stored prog host r s' fuel addr ty v
  | 0, _, _, _, _, _, _, _, _, ht, _, _ => by simp [hasType] at ht
  | fuel + 1, addr, ty, v, st, st', s, s', hval, ht, hfit, h => by
    cases hty : prog.types[ty]? with
    | none => simp [hasType, hty] at ht
    | some info =>
    cases hmem : info.memory with
    | none =>
      unfold storeBytes at h
      simp only [typeInfo, memLayout, expectSome, hty, hmem, pure_bind, malformed] at h
      exact absurd h (runI_throw_bind_ne _ _ _ _ _ _ _ _)
    | some layout =>
    have hwf := wf ty info layout hty hmem
    rw [memSize_eq hty hmem] at hfit ⊢
    unfold MemTypeWF at hwf
    unfold wordMod at hfit
    -- A scalar: one write of its bytes.
    have scalar : ∀ w, scalarWord info.kind v = some w →
        (∀ s₁, Reads host r s₁ addr layout.size (natBytes w layout.size) →
          Stored prog host r s₁ (fuel + 1) addr ty v) →
        st' = st ∧ valid r s' ∧ KeepsOutside host r addr (addr + layout.size) s s' ∧
          Stored prog host r s' (fuel + 1) addr ty v := by
      intro w hw hst
      rw [storeBytes_scalar prog host fuel addr ty info layout hty hmem v w hw] at h
      obtain ⟨hwr, rfl⟩ := runI_liftHost_inv _ _ _ _ _ _ _ h
      have hread := laws.memRead_memWrite _ _ _ _ _ hval (by rw [natBytes_size]; omega) hwr
      rw [natBytes_size] at hread
      refine ⟨rfl, laws.memWrite_valid _ _ _ _ _ hval hwr,
        fun a n b hb hd hr => laws.memRead_memWrite_disjoint _ _ _ _ _ _ _ _ hval
          (by rw [natBytes_size]; omega) hb (by rw [natBytes_size]; omega) hwr hr, hst _ hread⟩
    obtain ⟨name, kind, memory, storage, pinned, dynString, dropGlue, needsDrop, dropImpl⟩ := info
    simp only at hwf hmem
    subst hmem
    cases kind <;> cases v <;> simp only [hasType, hty, Bool.false_eq_true] at ht <;>
      simp only at hwf
    case int.int bits signed n =>
      obtain ⟨hb, hsize⟩ := hwf
      refine scalar _ rfl fun s₁ hr => ?_
      unfold Stored
      exact ⟨_, _, hty, rfl, _, hr, ofPattern_bytes _ hb _ hsize n ht⟩
    case bool.bool b =>
      refine scalar _ rfl fun s₁ hr => ?_
      unfold Stored
      refine ⟨_, _, hty, rfl, _, hr, ?_⟩
      have : 1 < 256 ^ layout.size := Nat.one_lt_pow (by omega) (by decide)
      rw [bytesNat_natBytes]
      cases b <;> simp [Nat.mod_eq_of_lt this]
    case ptr.ptr a =>
      refine scalar _ rfl fun s₁ hr => ?_
      unfold Stored
      refine ⟨_, _, hty, rfl, _, hr, ?_⟩
      have : 2 ^ 256 ≤ 256 ^ layout.size := by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      rw [bytesNat_natBytes, Nat.mod_eq_of_lt (by simp at ht; omega)]
    case string.word w =>
      refine scalar _ rfl fun s₁ hr => ?_
      unfold Stored
      refine ⟨_, _, hty, rfl, _, hr, ?_⟩
      have : 2 ^ 256 ≤ 256 ^ layout.size := by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      rw [bytesNat_natBytes, Nat.mod_eq_of_lt (by simp at ht; omega)]
    case item.item =>
      unfold storeBytes at h
      simp only [typeInfo, memLayout, expectSome, hty, pure_bind] at h
      obtain ⟨-, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
      refine ⟨rfl, hval, KeepsOutside.refl _ _ _ _ _, ?_⟩
      unfold Stored
      exact ⟨_, _, hty, rfl, trivial⟩
    case capability.ref =>
      unfold storeBytes at h
      simp only [typeInfo, memLayout, expectSome, hty, pure_bind, unsupported] at h
      exact absurd h (runI_throw_ne _ _ _ _ _ _ _)
    case array.agg elem len xs =>
      simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at ht
      obtain ⟨hlen, hall⟩ := ht
      unfold storeBytes at h
      simp only [typeInfo, memLayout, expectSome, hty, pure_bind] at h
      cases he : prog.types[elem]? with
      | none =>
        simp only [he, malformed] at h; exact absurd h (runI_throw_bind_ne _ _ _ _ _ _ _ _)
      | some einfo =>
      cases hem : einfo.memory with
      | none =>
        simp only [he, hem, pure_bind, malformed] at h
        exact absurd h (runI_throw_bind_ne _ _ _ _ _ _ _ _)
      | some elayout =>
      simp only [he, hem, pure_bind] at h
      rw [memSize_eq he hem] at hwf
      have hbound : ∀ i, i < len → addr + i * elayout.size + elayout.size ≤ addr + layout.size := by
        intro i hi
        have := Nat.mul_le_mul_right elayout.size (show i + 1 ≤ len by omega)
        rw [Nat.succ_mul] at this; omega
      have hmemb : ∀ p ∈ xs.toList.zipIdx, p.2 < len ∧ p.1 ∈ xs := by
        intro p hp
        obtain ⟨x, i⟩ := p
        obtain ⟨-, hi, hx⟩ := List.mem_zipIdx hp
        simp only [Nat.zero_add, Array.length_toList, Nat.sub_zero] at hi hx
        refine ⟨by omega, ?_⟩
        rw [hx]; exact Array.mem_def.mpr (List.getElem_mem _)
      obtain ⟨rfl, hval', hQ, hP⟩ := runI_forM_stores host r valid _
        (fun p => (addr + p.2 * elayout.size, addr + p.2 * elayout.size + elayout.size))
        (fun p t => Stored prog host r t fuel ((addr + p.2 * elayout.size) % wordMod) elem p.1)
        xs.toList.zipIdx
        (fun p hp st₀ st₀' s₀ s₀' hv₀ hrun => by
          obtain ⟨x, i⟩ := p
          obtain ⟨hi, hx⟩ := hmemb _ hp
          dsimp only at hrun hi hx ⊢
          have hb := hbound i hi
          have := storeBytes_stored prog host laws r wf cells fuel _ elem x st₀ st₀' s₀ s₀' hv₀
            (hall x hx) (by rw [mod_wordMod (by unfold wordMod; omega), memSize_eq he hem]
                            unfold wordMod; omega) hrun
          rw [mod_wordMod (by unfold wordMod; omega), memSize_eq he hem] at this
          obtain ⟨h1, h2, h3, h4⟩ := this
          refine ⟨h1, h2, h3, ?_⟩
          rw [mod_wordMod (by unfold wordMod; omega)]; exact h4)
        ((pairwise_zipIdx xs.toList 0).imp_of_mem fun {p q} hp hq hlt t t' hPt hk => by
          obtain ⟨x, i⟩ := p
          obtain ⟨y, j⟩ := q
          have hi := (hmemb _ hp).1
          have hj := (hmemb _ hq).1
          simp only at hlt hPt hk ⊢
          have hb := hbound i hi
          have hij := Nat.mul_le_mul_right elayout.size (show i + 1 ≤ j by omega)
          rw [Nat.succ_mul] at hij
          rw [mod_wordMod (by unfold wordMod; omega)] at hPt ⊢
          exact stored_keep prog host r wf _ _ t t' hk fuel _ elem x hPt
            (by rw [memSize_eq he hem]; unfold wordMod; omega)
            (Or.inl (by rw [memSize_eq he hem]; omega)))
        _ _ _ _ hval h
      refine ⟨rfl, hval', keeps_of_parts host r _ xs.toList.zipIdx addr (addr + layout.size)
        (fun p hp => ⟨by simp, hbound p.2 (hmemb p hp).1⟩) s s' hQ, ?_⟩
      unfold Stored
      refine ⟨_, _, hty, rfl, einfo, elayout, he, hem, ?_⟩
      rw [List.range_eq_range', ← hlen, ← Array.length_toList]
      exact forall2_range' xs.toList 0 (fun p hp => hP p hp)
    case tuple.agg fields xs =>
      simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at ht
      obtain ⟨hlen, hall⟩ := ht
      unfold storeBytes at h
      simp only [typeInfo, memLayout, expectSome, hty, pure_bind, fieldTys] at h
      obtain ⟨offs, ho⟩ : ∃ offs, layout.offsets = some (.product (some offs)) := by
        cases ho : layout.offsets with
        | none =>
          simp only [ho, unsupported] at h; exact absurd h (runI_throw_bind_ne _ _ _ _ _ _ _ _)
        | some o =>
          cases o with
          | product fs =>
            cases fs with
            | none =>
              simp only [ho, unsupported] at h; exact absurd h (runI_throw_bind_ne _ _ _ _ _ _ _ _)
            | some offs => exact ⟨offs, rfl⟩
          | «enum» =>
            simp only [ho, unsupported] at h; exact absurd h (runI_throw_bind_ne _ _ _ _ _ _ _ _)
      simp only [ho, pure_bind] at h
      obtain ⟨hs1, h⟩ := runI_zipExact _ _ _ _ _ _ _ _ _ _ h
      obtain ⟨hs2, h⟩ := runI_zipExact _ _ _ _ _ _ _ _ _ _ h
      have hparts := hwf fields offs rfl ho
      simp only [Array.toList_zip] at h hparts
      have htyped : ∀ p ∈ (fields.toList.zip offs.toList).zip xs.toList,
          hasType prog cells fuel p.1.1 p.2 = true := by
        intro p hp
        obtain ⟨⟨t, o⟩, x⟩ := p
        have hm := (mem_zip_zip hp).1
        exact hall _ (Array.mem_def.mpr (by rw [Array.toList_zip]; exact hm))
      obtain ⟨rfl, hval', hQ, hF⟩ := fields_stored prog host r wf cells fuel
        (storeBytes_stored prog host laws r wf cells fuel) addr 0 0 layout.size hfit
        (fields.toList.zip offs.toList) hparts xs.toList
        (by simp only [List.length_zip, Array.length_toList, Array.size_zip, Array.size_map,
          List.length_map] at hs2 hs1 ⊢; omega) htyped
        (fun o => (addr + o) % wordMod) (fun off hoff => by
          rw [mod_wordMod (by unfold wordMod; omega)]; omega) _ (fun _ _ _ => rfl)
        st st' s s' hval h
      refine ⟨rfl, hval', keeps_of_parts host r
        (fun (p : TypeId × Nat) => (addr + 0 + p.2, addr + 0 + p.2 + memSize prog p.1)) _ addr
        (addr + layout.size)
        (fun p hp => by have := hparts.1 p hp; dsimp only; omega) s s' hQ, ?_⟩
      unfold Stored
      exact ⟨_, _, hty, rfl, fields, offs, rfl, ho, hs1, by rw [Array.toList_zip]; exact hF⟩
    case closure.agg fields xs =>
      simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at ht
      obtain ⟨hlen, hall⟩ := ht
      unfold storeBytes at h
      simp only [typeInfo, memLayout, expectSome, hty, pure_bind, fieldTys] at h
      obtain ⟨offs, ho⟩ : ∃ offs, layout.offsets = some (.product (some offs)) := by
        cases ho : layout.offsets with
        | none =>
          simp only [ho, unsupported] at h; exact absurd h (runI_throw_bind_ne _ _ _ _ _ _ _ _)
        | some o =>
          cases o with
          | product fs =>
            cases fs with
            | none =>
              simp only [ho, unsupported] at h; exact absurd h (runI_throw_bind_ne _ _ _ _ _ _ _ _)
            | some offs => exact ⟨offs, rfl⟩
          | «enum» =>
            simp only [ho, unsupported] at h; exact absurd h (runI_throw_bind_ne _ _ _ _ _ _ _ _)
      simp only [ho, pure_bind] at h
      obtain ⟨hs1, h⟩ := runI_zipExact _ _ _ _ _ _ _ _ _ _ h
      obtain ⟨hs2, h⟩ := runI_zipExact _ _ _ _ _ _ _ _ _ _ h
      have hparts := hwf fields offs rfl ho
      simp only [Array.toList_zip] at h hparts
      have htyped : ∀ p ∈ (fields.toList.zip offs.toList).zip xs.toList,
          hasType prog cells fuel p.1.1 p.2 = true := by
        intro p hp
        obtain ⟨⟨t, o⟩, x⟩ := p
        have hm := (mem_zip_zip hp).1
        exact hall _ (Array.mem_def.mpr (by rw [Array.toList_zip]; exact hm))
      obtain ⟨rfl, hval', hQ, hF⟩ := fields_stored prog host r wf cells fuel
        (storeBytes_stored prog host laws r wf cells fuel) addr 0 0 layout.size hfit
        (fields.toList.zip offs.toList) hparts xs.toList
        (by simp only [List.length_zip, Array.length_toList, Array.size_zip, Array.size_map,
          List.length_map] at hs2 hs1 ⊢; omega) htyped
        (fun o => (addr + o) % wordMod) (fun off hoff => by
          rw [mod_wordMod (by unfold wordMod; omega)]; omega) _ (fun _ _ _ => rfl)
        st st' s s' hval h
      refine ⟨rfl, hval', keeps_of_parts host r
        (fun (p : TypeId × Nat) => (addr + 0 + p.2, addr + 0 + p.2 + memSize prog p.1)) _ addr
        (addr + layout.size)
        (fun p hp => by have := hparts.1 p hp; dsimp only; omega) s s' hQ, ?_⟩
      unfold Stored
      exact ⟨_, _, hty, rfl, fields, offs, rfl, ho, hs1, by rw [Array.toList_zip]; exact hF⟩
    case struct.agg fields xs =>
      simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at ht
      obtain ⟨hlen, hall⟩ := ht
      unfold storeBytes at h
      simp only [typeInfo, memLayout, expectSome, hty, pure_bind, fieldTys] at h
      obtain ⟨offs, ho⟩ : ∃ offs, layout.offsets = some (.product (some offs)) := by
        cases ho : layout.offsets with
        | none =>
          simp only [ho, unsupported] at h; exact absurd h (runI_throw_bind_ne _ _ _ _ _ _ _ _)
        | some o =>
          cases o with
          | product fs =>
            cases fs with
            | none =>
              simp only [ho, unsupported] at h; exact absurd h (runI_throw_bind_ne _ _ _ _ _ _ _ _)
            | some offs => exact ⟨offs, rfl⟩
          | «enum» =>
            simp only [ho, unsupported] at h; exact absurd h (runI_throw_bind_ne _ _ _ _ _ _ _ _)
      simp only [ho, pure_bind] at h
      obtain ⟨hs1, h⟩ := runI_zipExact _ _ _ _ _ _ _ _ _ _ h
      obtain ⟨hs2, h⟩ := runI_zipExact _ _ _ _ _ _ _ _ _ _ h
      have hparts := hwf (fields.map (·.ty)) offs rfl ho
      simp only [Array.toList_zip] at h hparts
      have htyped : ∀ p ∈ ((fields.map (·.ty)).toList.zip offs.toList).zip xs.toList,
          hasType prog cells fuel p.1.1 p.2 = true := by
        intro p hp
        obtain ⟨⟨t, o⟩, x⟩ := p
        have hm := (mem_zip_zip hp).1
        rw [Array.toList_map] at hm
        obtain ⟨fi, rfl, hm'⟩ := mem_zip_map (fun (f : FieldInfo) => f.ty) hm
        exact hall (fi, x) (Array.mem_def.mpr (by rw [Array.toList_zip]; exact hm'))
      obtain ⟨rfl, hval', hQ, hF⟩ := fields_stored prog host r wf cells fuel
        (storeBytes_stored prog host laws r wf cells fuel) addr 0 0 layout.size hfit
        ((fields.map (·.ty)).toList.zip offs.toList) hparts xs.toList
        (by simp only [List.length_zip, Array.length_toList, Array.size_zip, Array.size_map,
          List.length_map] at hs2 hs1 ⊢; omega) htyped
        (fun o => (addr + o) % wordMod) (fun off hoff => by
          rw [mod_wordMod (by unfold wordMod; omega)]; omega) _ (fun _ _ _ => rfl)
        st st' s s' hval h
      refine ⟨rfl, hval', keeps_of_parts host r
        (fun (p : TypeId × Nat) => (addr + 0 + p.2, addr + 0 + p.2 + memSize prog p.1)) _ addr
        (addr + layout.size)
        (fun p hp => by have := hparts.1 p hp; dsimp only; omega) s s' hQ, ?_⟩
      unfold Stored
      exact ⟨_, _, hty, rfl, (fields.map (·.ty)), offs, rfl, ho, hs1, by rw [Array.toList_zip]; exact hF⟩
    case enum.variant variants tag xs =>
      cases hvt : variants[tag]? with
      | none => simp [hvt] at ht
      | some variant =>
      simp only [hvt, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at ht
      obtain ⟨hlen, hall⟩ := ht
      obtain ⟨htag, hvar⟩ := Array.getElem?_eq_some_iff.mp hvt
      subst hvar
      unfold storeBytes at h
      simp only [typeInfo, memLayout, expectSome, hty, pure_bind] at h
      obtain ⟨tagBytes, payload, vo, ho⟩ :
          ∃ tb pl vo, layout.offsets = some (.enum tb pl (some vo)) := by
        cases ho : layout.offsets with
        | none =>
          simp only [ho, unsupported] at h; exact absurd h (runI_throw_bind_ne _ _ _ _ _ _ _ _)
        | some o =>
          cases o with
          | product =>
            simp only [ho, unsupported] at h; exact absurd h (runI_throw_bind_ne _ _ _ _ _ _ _ _)
          | «enum» tb pl vo =>
            cases vo with
            | none =>
              simp only [ho, unsupported] at h; exact absurd h (runI_throw_bind_ne _ _ _ _ _ _ _ _)
            | some vo => exact ⟨tb, pl, vo, rfl⟩
      simp only [ho, pure_bind, hvt] at h
      cases hvo : vo[tag]? with
      | none =>
        simp only [hvo, malformed] at h; exact absurd h (runI_throw_bind_ne _ _ _ _ _ _ _ _)
      | some offs =>
      simp only [hvo, pure_bind] at h
      obtain ⟨u, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
      obtain ⟨hwr, rfl⟩ := runI_liftHost_inv _ _ _ _ _ _ _ h₁
      obtain ⟨hcount, htb, hparts⟩ := hwf tagBytes payload vo ho
      have hparts' := hparts tag htag offs hvo
      have hval₁ := laws.memWrite_valid _ _ _ _ _ hval hwr
      have hread := laws.memRead_memWrite _ _ _ _ _ hval (by rw [natBytes_size]; omega) hwr
      rw [natBytes_size] at hread
      obtain ⟨hs1, h₂⟩ := runI_zipExact _ _ _ _ _ _ _ _ _ _ h₂
      obtain ⟨hs2, h₂⟩ := runI_zipExact _ _ _ _ _ _ _ _ _ _ h₂
      simp only [Array.toList_zip] at h₂ hparts'
      have htyped : ∀ p ∈ (variants[tag].fields.toList.zip offs.toList).zip xs.toList,
          hasType prog cells fuel p.1.1 p.2 = true := by
        intro p hp
        obtain ⟨⟨t, o⟩, x⟩ := p
        have hm := (mem_zip_zip hp).1
        exact hall _ (Array.mem_def.mpr (by rw [Array.toList_zip]; exact hm))
      obtain ⟨rfl, hval', hQ, hF⟩ := fields_stored prog host r wf cells fuel
        (storeBytes_stored prog host laws r wf cells fuel) addr payload tagBytes layout.size hfit
        (variants[tag].fields.toList.zip offs.toList) hparts' xs.toList
        (by simp only [List.length_zip, Array.length_toList, Array.size_zip] at hs2 hs1 ⊢; omega)
        htyped (fun o => (addr + (payload + o)) % wordMod) (fun off hoff => by
          rw [mod_wordMod (by unfold wordMod; omega)]; omega) _ (fun _ _ _ => rfl)
        _ _ s₁ s' hval₁ h₂
      have htagread : Reads host r s' addr tagBytes (natBytes tag tagBytes) :=
        hQ (fun t => Reads host r t addr tagBytes (natBytes tag tagBytes))
          (fun p hp t t' hq hk => hk _ _ _ (by omega)
            (Or.inl (by have := hparts'.1 p hp; omega)) hq) hread
      refine ⟨rfl, hval', KeepsOutside.trans
        (KeepsOutside.widen (fun a n b hb hd hr => laws.memRead_memWrite_disjoint _ _ _ _ _ _ _ _
          hval (by rw [natBytes_size]; omega) hb (by rw [natBytes_size]; omega) hwr hr)
          (Nat.le_refl _) (show addr + tagBytes ≤ addr + layout.size by omega))
        (keeps_of_parts host r
          (fun (p : TypeId × Nat) => (addr + payload + p.2, addr + payload + p.2 + memSize prog p.1))
          _ addr (addr + layout.size)
          (fun p hp => by have := hparts'.1 p hp; dsimp only; omega) s₁ s' hQ), ?_⟩
      unfold Stored
      refine ⟨_, _, hty, rfl, tagBytes, payload, vo, offs, ho, htag, hvo,
        ⟨_, htagread, ?_⟩, hs1, by rw [Array.toList_zip]; exact hF⟩
      rw [bytesNat_natBytes, Nat.mod_eq_of_lt (by omega)]

end Fe.Sem

set_option linter.unusedSimpArgs false

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- Round-trip in memory, through the functions the machine calls: a value of its type (any
    type the byte codecs handle: scalars, arrays, tuples, structs, closures, enums), stored where
    a memory reference reaches with its extent below `2 ^ 256`, is read back there, on a host
    satisfying `MemoryLaws`, for a type table with `MemWF`. -/
theorem storeRef_loadRef_memory (prog : Program) (host : Host ρ σ) {valid : ρ → σ → Prop}
    (laws : MemoryLaws host valid) (wf : MemWF prog) (cells : Array (Option Value)) (addr : Nat)
    (lane : Option Lane) (ty : TypeId) (v : Value)
    (hT : hasType prog cells (prog.types.size + 1) ty v = true)
    (hfit : addr + memSize prog ty < wordMod) (st st' : InterpState) (r : ρ) (s s' : σ)
    (hval : valid r s)
    (h : runI (storeRef prog host (.host .memory addr lane) ty v) st r s =
      some (.ok (.ok ((), st'), s'))) :
    valid r s' ∧ runI (loadRef prog host (.host .memory addr lane) ty) st' r s' =
      some (.ok (.ok (v, st'), s')) := by
  rw [storeRef_memory] at h
  obtain ⟨rfl, hval', -, hst⟩ := storeBytes_stored prog host laws r wf cells _ addr ty v st st' s s'
    hval hT hfit h
  exact ⟨hval', load_of_stored prog host r s' _ _ addr ty v hst⟩

/-- Frame rule in memory, through the functions the machine calls: a store of a value of its
    type where a memory reference reaches leaves the interpreter's state, and every read of a
    range outside the value's extent `[addr, addr + memSize prog ty)` gives what it gave before. -/
theorem storeRef_memory_frame (prog : Program) (host : Host ρ σ) {valid : ρ → σ → Prop}
    (laws : MemoryLaws host valid) (wf : MemWF prog) (cells : Array (Option Value)) (addr : Nat)
    (lane : Option Lane) (ty : TypeId) (v : Value)
    (hT : hasType prog cells (prog.types.size + 1) ty v = true)
    (hfit : addr + memSize prog ty < wordMod) (st st' : InterpState) (r : ρ) (s s' : σ)
    (hval : valid r s)
    (h : runI (storeRef prog host (.host .memory addr lane) ty v) st r s =
      some (.ok (.ok ((), st'), s'))) :
    st' = st ∧ KeepsOutside host r addr (addr + memSize prog ty) s s' := by
  rw [storeRef_memory] at h
  obtain ⟨rfl, -, hk, -⟩ := storeBytes_stored prog host laws r wf cells _ addr ty v st st' s s'
    hval hT hfit h
  exact ⟨rfl, hk⟩

end Fe.Sem

namespace Fe.Sem

open Fe.IR

instance (prog : Program) (base lo hi : Nat) (parts : List (TypeId × Nat)) :
    Decidable (PartsFit prog base lo hi parts) := by
  unfold PartsFit; infer_instance

/-- `MemTypeWF`, decided. -/
def memTypeWF? (prog : Program) (info : TypeInfo) (layout : MemLayout) : Bool :=
  match info.kind with
  | .int bits _ => decide (0 < bits ∧ bits ≤ 8 * layout.size)
  | .bool => decide (0 < layout.size)
  | .ptr .. | .string _ => decide (32 ≤ layout.size)
  | .array elem len => decide (len * memSize prog elem ≤ layout.size)
  | .tuple _ | .closure _ | .struct _ =>
    match fieldTys info, layout.offsets with
    | some tys, some (.product (some offs)) => decide (PartsFit prog 0 0 layout.size (tys.zip offs).toList)
    | _, _ => true
  | .enum variants =>
    match layout.offsets with
    | some (.enum tagBytes payload (some vo)) =>
      decide (variants.size ≤ 256 ^ tagBytes ∧ tagBytes ≤ layout.size) &&
        (List.range variants.size).all fun v => match variants[v]?, vo[v]? with
          | some variant, some offs =>
            decide (PartsFit prog payload tagBytes layout.size (variant.fields.zip offs).toList)
          | _, _ => true
    | _ => true
  | _ => true

/-- `MemWF`, decided: every type with a memory layout has the layout facts. -/
def memWF? (prog : Program) : Bool :=
  (List.range prog.types.size).all fun ty => match prog.types[ty]? with
    | some info => match info.memory with
      | some layout => memTypeWF? prog info layout
      | none => true
    | none => true

theorem memTypeWF?_sound (prog : Program) (info : TypeInfo) (layout : MemLayout)
    (h : memTypeWF? prog info layout = true) : MemTypeWF prog info layout := by
  unfold memTypeWF? at h
  unfold MemTypeWF
  cases hk : info.kind <;> simp only [hk] at h ⊢
  all_goals first
    | trivial
    | (simpa using h)
    | skip
  case tuple | closure | struct =>
    intro tys offs hf ho
    simp only [hf, ho] at h
    simpa using h
  case «enum» variants =>
    intro tagBytes payload vo ho
    simp only [ho, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨h1, h2, fun v hv offs hvo => ?_⟩
    have := h3 v hv
    rw [Array.getElem?_eq_getElem hv, hvo] at this
    simpa using this

theorem memWF?_sound (prog : Program) (h : memWF? prog = true) : MemWF prog := by
  intro ty info layout hty hmem
  unfold memWF? at h
  rw [List.all_eq_true] at h
  have := h ty (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hty).1)
  simp only [hty, hmem] at this
  exact memTypeWF?_sound prog info layout this

end Fe.Sem
