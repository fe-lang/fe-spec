import Fe.Sem.Theory.Run
import Fe.Sem.Theory.Int

/-!
# Typing of what host loads return: scalars

`loadBytes` of an integer or a `bool`, and `loadState` of an integer outside a lane or a `bool`,
return a value of the load's type.  (Pointers and fixed strings need the word a host read returns
to be below `2 ^ 256`, a host law; integers in a lane need the lane no wider than the type, a
layout fact; aggregates are open.)
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

theorem loadBytes_int_typed (prog : Program) (host : Host ρ σ) (cells : Array (Option Value))
    (fuel : Nat) (space : AddressSpace) (addr : Nat) (ty : TypeId) (info : TypeInfo) (bits : Nat)
    (signed : Bool) (hinfo : prog.types[ty]? = some info) (hk : info.kind = .int bits signed)
    (hbits : 0 < bits) (st : InterpState) (r : ρ) (s : σ) (v : Value) (st' : InterpState) (s' : σ)
    (h : runI (loadBytes prog host fuel space addr ty) st r s = some (.ok (.ok (v, st'), s')))
    (F : Nat) : hasType prog cells (F + 1) ty v = true := by
  unfold loadBytes at h
  obtain ⟨info', st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨hi, rfl, rfl⟩ := typeInfo_run h₁
  rw [hinfo] at hi
  cases hi
  obtain ⟨layout, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  simp only [hk] at h₃
  obtain ⟨p, st₃, s₃, -, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₃
  obtain ⟨rfl, -, -⟩ := runI_pure _ _ _ _ _ _ _ h₄
  rw [hasType_int prog cells F ty info bits signed hinfo hk]
  exact IntTy.ofPattern_fits _ hbits _

theorem loadBytes_bool_typed (prog : Program) (host : Host ρ σ) (cells : Array (Option Value))
    (fuel : Nat) (space : AddressSpace) (addr : Nat) (ty : TypeId) (info : TypeInfo)
    (hinfo : prog.types[ty]? = some info) (hk : info.kind = .bool)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (st' : InterpState) (s' : σ)
    (h : runI (loadBytes prog host fuel space addr ty) st r s = some (.ok (.ok (v, st'), s')))
    (F : Nat) : hasType prog cells (F + 1) ty v = true := by
  unfold loadBytes at h
  obtain ⟨info', st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨hi, rfl, rfl⟩ := typeInfo_run h₁
  rw [hinfo] at hi
  cases hi
  obtain ⟨layout, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  simp only [hk] at h₃
  obtain ⟨p, st₃, s₃, -, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₃
  obtain ⟨rfl, -, -⟩ := runI_pure _ _ _ _ _ _ _ h₄
  exact hasType_bool prog cells F ty (by simp [isBool, kind?, hinfo, hk]) _

theorem loadState_int_typed (prog : Program) (host : Host ρ σ) (cells : Array (Option Value))
    (fuel : Nat) (space : AddressSpace) (slot : Nat) (ty : TypeId) (info : TypeInfo) (bits : Nat)
    (signed : Bool) (hinfo : prog.types[ty]? = some info) (hk : info.kind = .int bits signed)
    (hbits : 0 < bits) (st : InterpState) (r : ρ) (s : σ) (v : Value) (st' : InterpState) (s' : σ)
    (h : runI (loadState prog host fuel space slot none ty) st r s = some (.ok (.ok (v, st'), s')))
    (F : Nat) : hasType prog cells (F + 1) ty v = true := by
  unfold loadState at h
  obtain ⟨info', st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨hi, rfl, rfl⟩ := typeInfo_run h₁
  rw [hinfo] at hi
  cases hi
  simp only [hk] at h₂
  obtain ⟨w, st₃, s₃, -, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨rfl, -, -⟩ := runI_pure _ _ _ _ _ _ _ h₄
  rw [hasType_int prog cells F ty info bits signed hinfo hk]
  exact IntTy.ofPattern_fits _ hbits _

theorem loadState_bool_typed (prog : Program) (host : Host ρ σ) (cells : Array (Option Value))
    (fuel : Nat) (space : AddressSpace) (slot : Nat) (lane : Option Lane) (ty : TypeId)
    (info : TypeInfo) (hinfo : prog.types[ty]? = some info) (hk : info.kind = .bool)
    (st : InterpState) (r : ρ) (s : σ) (v : Value) (st' : InterpState) (s' : σ)
    (h : runI (loadState prog host fuel space slot lane ty) st r s = some (.ok (.ok (v, st'), s')))
    (F : Nat) : hasType prog cells (F + 1) ty v = true := by
  unfold loadState at h
  obtain ⟨info', st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨hi, rfl, rfl⟩ := typeInfo_run h₁
  rw [hinfo] at hi
  cases hi
  simp only [hk] at h₂
  obtain ⟨w, st₃, s₃, -, h₄⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨rfl, -, -⟩ := runI_pure _ _ _ _ _ _ _ h₄
  exact hasType_bool prog cells F ty (by simp [isBool, kind?, hinfo, hk]) _

end Fe.Sem
