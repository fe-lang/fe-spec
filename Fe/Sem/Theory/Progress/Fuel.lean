import Fe.Sem.Theory.Progress.Pure
import Fe.Sem.Theory.Progress.CheckFacts
import Fe.Sem.Theory.Progress.Const

/-!
# No `malformed`: fuelled recursions over types

`checkTypeTable_acyclic` bounds the chains of parts from any type of the table; a fuelled
recursion that follows one chain (`peelScalar`) never runs out of its `types.size + 1` fuel.
(`castValue` follows two chains and does run out: finding C20.)
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

theorem ContainChain.pred {prog : Program} : ∀ (k : Nat) (ty : TypeId),
    ContainChain prog (k + 1) ty → ContainChain prog k ty
  | 0, _, _ => trivial
  | k + 1, _, ⟨t, ht, hc⟩ => ⟨t, ht, ContainChain.pred k t hc⟩

theorem ContainChain.mono {prog : Program} {k j : Nat} {ty : TypeId} (hkj : k ≤ j)
    (h : ContainChain prog j ty) : ContainChain prog k ty := by
  induction hkj with
  | refl => exact h
  | step _ ih => exact ih (ContainChain.pred _ _ h)

/-- The one field of a one-field product is one of its parts. -/
theorem oneField_contained {prog : Program} {ty : TypeId} {info : TypeInfo} {field : TypeId}
    (hinfo : prog.types[ty]? = some info) (h : oneField info = some field) :
    field ∈ (containedTys prog ty).toList := by
  unfold oneField fieldTys at h
  unfold containedTys kind?
  rw [hinfo]
  simp only [Option.map_some]
  cases hk : info.kind <;> simp only [hk, Option.map_none, Option.map_some, reduceCtorEq] at h <;>
    (split at h <;> simp_all)
  obtain ⟨a, ha, hty⟩ := ‹∃ a : FieldInfo, _ ∧ _›
  exact ⟨a, by rw [← Array.mem_toList_iff, ha]; simp, hty⟩

/-- `peelScalar` does not run out of fuel when no chain of `fuel + 1` parts starts at the type,
    the parts of the table's types being in the table (`checkTypeInfo`). -/
theorem peelScalar_noMal (prog : Program)
    (hclosed : ∀ t < prog.types.size, ∀ c ∈ (containedTys prog t).toList, c < prog.types.size)
    (st : InterpState) (r : ρ) (s : σ) :
    ∀ (fuel : Nat) (ty : TypeId) (v : Value), ty < prog.types.size →
      ¬ ContainChain prog (fuel + 1) ty →
      NoMal (peelScalar prog fuel ty v : InterpM ρ σ (TypeId × Value)) st r s := by
  intro fuel
  induction fuel with
  | zero =>
    intro ty v hty hchain
    unfold peelScalar
    have hinfo : prog.types[ty]? = some prog.types[ty] := Array.getElem?_eq_getElem hty
    refine NoMal.bind_returns (typeInfo_returns prog ty _ hinfo st r s) ?_
    split
    · rename_i field x hf _
      exact absurd ⟨field, oneField_contained hinfo hf, trivial⟩ hchain
    · exact NoMal.pure _ _ _ _
  | succ fuel ih =>
    intro ty v hty hchain
    unfold peelScalar
    have hinfo : prog.types[ty]? = some prog.types[ty] := Array.getElem?_eq_getElem hty
    refine NoMal.bind_returns (typeInfo_returns prog ty _ hinfo st r s) ?_
    split
    · rename_i field x hf _
      have hmem := oneField_contained hinfo hf
      exact ih field x (hclosed ty hty field hmem) fun hc => hchain ⟨field, hmem, hc⟩
    · exact NoMal.pure _ _ _ _

/-- With the table's fuel: a checked type table (`checkTypeTable_acyclic`). -/
theorem peelScalar_table_noMal (prog : Program) (htable : checkTypeTable prog = .ok ())
    (hclosed : ∀ t < prog.types.size, ∀ c ∈ (containedTys prog t).toList, c < prog.types.size)
    (ty : TypeId) (hty : ty < prog.types.size) (v : Value) (st : InterpState) (r : ρ) (s : σ) :
    NoMal (peelScalar prog (prog.types.size + 1) ty v : InterpM ρ σ (TypeId × Value)) st r s :=
  peelScalar_noMal prog hclosed st r s _ ty v hty fun hc =>
    checkTypeTable_acyclic prog htable ty hty (ContainChain.mono (by omega) hc)

end Fe.Sem

namespace Fe.Sem

open Fe.IR

theorem checkTy_ok {prog : Program} {w : String} {ty : TypeId} (h : checkTy prog w ty = .ok ()) :
    ty < prog.types.size := by
  unfold checkTy checkThat at h
  split at h
  · rename_i hd; simpa using hd
  · cases h

theorem forM_checkTy_ok {prog : Program} {w : String} {α : Type} (g : α → TypeId) (xs : Array α)
    (h : xs.forM (fun x => checkTy prog w (g x)) = .ok ()) : ∀ x ∈ xs.toList, g x < prog.types.size :=
  fun x hx => checkTy_ok (array_forM_ok _ xs h x hx)

/-- `checkTypeInfo` puts the parts of a type in the table. -/
theorem checkTypeInfo_parts {prog : Program} {i : Nat} {info : TypeInfo}
    (h : checkTypeInfo prog i info = .ok ()) (hty : prog.types[i]? = some info) :
    ∀ c ∈ (containedTys prog i).toList, c < prog.types.size := by
  intro c hc
  unfold containedTys kind? at hc
  rw [hty] at hc
  simp only [Option.map_some] at hc
  unfold checkTypeInfo at h
  simp only at h
  cases hk : info.kind <;> simp only [hk] at hc h <;> simp at hc <;>
    obtain ⟨_, h, -⟩ := Fe.IR.Except.bind_ok h
  case array elem len => subst hc; exact checkTy_ok h
  case tuple => exact forM_checkTy_ok id _ h c (Array.mem_toList_iff.mpr hc)
  case closure => exact forM_checkTy_ok id _ h c (Array.mem_toList_iff.mpr hc)
  case «struct» =>
    obtain ⟨f, hf, rfl⟩ := hc
    exact forM_checkTy_ok (·.ty) _ h f (Array.mem_toList_iff.mpr hf)
  case «enum» =>
    obtain ⟨v, hv, hcv⟩ := hc
    have := array_forM_ok _ _ h v (Array.mem_toList_iff.mpr hv)
    exact forM_checkTy_ok id v.fields this c (Array.mem_toList_iff.mpr hcv)

end Fe.Sem

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- In a checked program the parts of every type of the table are in the table. -/
theorem check_parts {prog : Program} (h : prog.check = .ok ()) :
    ∀ t < prog.types.size, ∀ c ∈ (containedTys prog t).toList, c < prog.types.size := by
  intro t ht
  unfold Program.check at h
  obtain ⟨_, hloop, -⟩ := Fe.IR.Except.bind_ok h
  have hmem : (prog.types[t], t) ∈ prog.types.zipIdx.toList := by
    rw [Array.mem_toList_iff, Array.mem_zipIdx_iff_getElem?]; simp [ht]
  have := forIn_array_ok _ (fun x y hxy => by
    obtain ⟨_, _, hxy⟩ := Fe.IR.Except.bind_ok hxy; cases hxy; rfl) _ hloop _ hmem
  obtain ⟨_, hti, -⟩ := Fe.IR.Except.bind_ok this
  exact checkTypeInfo_parts hti (Array.getElem?_eq_getElem ht)

/-- `peelScalar` in a checked program, with the table's fuel. -/
theorem peelScalar_check_noMal (prog : Program) (h : prog.check = .ok ()) (ty : TypeId)
    (hty : ty < prog.types.size) (v : Value) (st : InterpState) (r : ρ) (s : σ) :
    NoMal (peelScalar prog (prog.types.size + 1) ty v : InterpM ρ σ (TypeId × Value)) st r s :=
  peelScalar_table_noMal prog (check_funcs prog h).1 (check_parts h) ty hty v st r s

end Fe.Sem
