import Fe.Sem.Theory.Progress.Expr
import Fe.Sem.Theory.Progress.CheckFacts

/-!
# No `malformed`: constants

`constValue` of a constant `checkConst` (`checkWellFormed`) accepts does not fail `malformed`:
integers in range of their type, string constants in range, byte constants of lower-case hex of
even length that fit their `String<N>` or `[u8; N]`.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

theorem checkThat_ok' {b : Bool} {w : Unit → String} (h : checkThat b w = .ok ()) : b = true := by
  unfold checkThat at h
  split at h
  · assumption
  · cases h

theorem fits_of_check (bits : Nat) (signed : Bool) (n : Int)
    (h : (if signed then -(2 ^ (bits - 1) : Int) ≤ n && n < 2 ^ (bits - 1)
      else 0 ≤ n && n < 2 ^ bits) = true) : (⟨bits, signed⟩ : IntTy).fits n = true := by
  simp only [IntTy.fits, IntTy.min, IntTy.max, decide_eq_true_eq]
  cases signed <;> simp_all <;> omega

/-- The bytes of the hex digits, two digits each. -/
theorem hexBytes_pairs_length : ∀ (ds : List Nat), (hexBytes.pairs ds).length = ds.length / 2
  | [] => rfl
  | [_] => by simp [hexBytes.pairs]
  | _ :: _ :: rest => by
    simp only [hexBytes.pairs, List.length_cons, hexBytes_pairs_length rest]
    omega

theorem mapM_some_length {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some ys' =>
        simp [hx, hxs] at h
        subst h
        simp [mapM_some_length f xs ys' hxs]

theorem mapM_some_of_all {α β : Type} (f : α → Option β) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).isSome) → ∃ ys, xs.mapM f = some ys
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (List.mem_cons_self ..))
    obtain ⟨ys, hys⟩ := mapM_some_of_all f xs fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]⟩

/-- `hexBytes` of an even number of lower-case hex digits returns as many bytes as half the
    digits. -/
theorem hexBytes_returns (hex : String)
    (h : (hex.toList.length % 2 == 0 && hex.toList.all fun d => d.isDigit || 'a' ≤ d && d ≤ 'f') = true)
    (st : InterpState) (r : ρ) (s : σ) :
    ∃ bytes, Returns (hexBytes hex : InterpM ρ σ (List Nat)) st r s bytes st s ∧
      bytes.length = hex.toList.length / 2 := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨heven, hall⟩ := h
  let digit := fun (c : Char) =>
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
  obtain ⟨ds, hds⟩ := mapM_some_of_all digit hex.toList fun c hc => by
    rcases hall c hc with hd | hd
    · simp [digit, hd]
    · simp only [digit]
      split <;> simp_all
  have hlen := mapM_some_length digit hex.toList ds hds
  refine ⟨hexBytes.pairs ds, ?_, by rw [hexBytes_pairs_length, hlen]⟩
  unfold hexBytes
  simp only
  rw [show (hex.toList.mapM fun c => if c.isDigit then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none) = some ds from hds]
  refine Returns.bind (Returns.expectSome _ _ st r s) ?_
  have hev : (ds.length % 2 != 0) = false := by simp [hlen, heven]
  simp only [hev, Bool.false_eq_true, ↓reduceIte]
  exact Returns.pure _ st r s

theorem list_foldlM_unit_ok {ε α : Type} (f : α → Except ε Unit) :
    ∀ (l : List α), l.foldlM (fun _ => f) () = .ok () → ∀ x ∈ l, f x = .ok ()
  | [], _, x, hx => by cases hx
  | a :: l, h, x, hx => by
    simp only [List.foldlM_cons] at h
    obtain ⟨u, ha, hl⟩ := Fe.IR.Except.bind_ok h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact list_foldlM_unit_ok f l hl x hx

theorem array_forM_ok {ε α : Type} (f : α → Except ε Unit) (xs : Array α)
    (h : xs.forM f = .ok ()) : ∀ x ∈ xs.toList, f x = .ok () := by
  unfold Array.forM at h
  rw [← Array.foldlM_toList] at h
  exact list_foldlM_unit_ok f xs.toList h

/-- The parts `checkConsts` checks, as many as their types, are checked. -/
theorem checkConsts_parts (prog : Program) (name : String) :
    ∀ (ts : List TypeId) (es : List ConstValue), checkConsts prog name ts es = .ok () →
      ts.length = es.length → ∀ e ∈ es, checkConst prog name e = .ok ()
  | _, [], _, _ => by simp
  | [], _ :: _, _, hl => by simp at hl
  | t :: ts, e :: es, h, hl => by
    simp only [checkConsts] at h
    obtain ⟨-, h⟩ := Fe.IR.Except.bind_ok_unit h
    obtain ⟨he, h⟩ := Fe.IR.Except.bind_ok_unit h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact he
    · exact checkConsts_parts prog name ts es h (by simpa using hl) x hx

theorem dynStringLiteral_noMal (host : Host ρ σ) (bytes : List Nat) (st : InterpState) (r : ρ)
    (s : σ) : NoMal (dynStringLiteral host bytes : InterpM ρ σ Value) st r s := by
  unfold dynStringLiteral
  refine NoMal.bind (NoMal.liftHost _ _ _ _) fun _ _ _ _ => ?_
  refine NoMal.bind (NoMal.liftHost _ _ _ _) fun _ _ _ _ => ?_
  simp only
  split
  · exact NoMal.bind (NoMal.liftHost _ _ _ _) fun _ _ _ _ => NoMal.pure _ _ _ _
  · exact NoMal.pure _ _ _ _

mutual

/-- A constant `checkConst` accepts evaluates without `malformed`. -/
theorem constValue_noMal (prog : Program) (host : Host ρ σ) (name : String) (r : ρ) :
    ∀ (c : ConstValue), checkConst prog name c = .ok () → ∀ st s,
      NoMal (constValue prog host c : InterpM ρ σ Value) st r s
  | .unit, _, st, s => NoMal.pure _ st r s
  | .bool _ _, _, st, s => NoMal.pure _ st r s
  | .int ty n, h, st, s => by
    simp only [checkConst] at h
    simp only [constValue]
    cases hk : kind? prog ty with
    | none => simp [hk, throw, throwThe, MonadExceptOf.throw] at h
    | some k =>
      cases k
      case int bits signed =>
        simp only [hk] at h
        have hi : intTy? prog ty = some ⟨bits, signed⟩ := by
          unfold intTy?; unfold kind? at hk
          cases ht : prog.types[ty]? with
          | none => simp [ht] at hk
          | some info =>
            obtain ⟨_, kind, _, _, _, _, _, _, _⟩ := info
            simp only [ht, Option.map_some, Option.some.injEq] at hk
            subst hk; rfl
        rw [hi]
        simp only [fits_of_check bits signed n.val (checkThat_ok' h), ↓reduceIte]
        exact NoMal.pure _ st r s
      case string cap =>
        simp only [hk] at h
        have hi : intTy? prog ty = none := by
          unfold intTy?; unfold kind? at hk
          cases ht : prog.types[ty]? with
          | none => simp [ht] at hk
          | some info =>
            obtain ⟨_, kind, _, _, _, _, _, _, _⟩ := info
            simp only [ht, Option.map_some, Option.some.injEq] at hk
            subst hk; rfl
        rw [hi]
        obtain ⟨info, hinfo, hkind⟩ : ∃ info, prog.types[ty]? = some info ∧ info.kind = .string cap := by
          unfold kind? at hk
          cases ht : prog.types[ty]? with
          | none => simp [ht] at hk
          | some info => exact ⟨info, rfl, by simpa [ht] using hk⟩
        refine NoMal.bind_returns (typeInfo_returns prog ty info hinfo st r s) ?_
        simp only [hkind]
        have := checkThat_ok' h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        have hw : (0 ≤ n.val ∧ n.val < (wordMod : Int)) := by
          refine ⟨this.1, ?_⟩
          have : (wordMod : Int) = 2 ^ 256 := by simp [wordMod]
          omega
        simp only [hw.1, hw.2, decide_true, Bool.and_self, ↓reduceIte]
        exact NoMal.pure _ st r s
      all_goals simp [hk, throw, throwThe, MonadExceptOf.throw] at h
  | .bytes ty hex, h, st, s => by
    simp only [checkConst] at h
    obtain ⟨_, hhex, h⟩ := Fe.IR.Except.bind_ok h
    obtain ⟨bytes, hb, hlen⟩ := hexBytes_returns hex (checkThat_ok' hhex) st r s
    simp only [constValue]
    cases hinfo : prog.types[ty]? with
    | none =>
      simp [kind?, hinfo, checkThat, throw, throwThe, MonadExceptOf.throw] at h
    | some info =>
      refine NoMal.bind_returns (typeInfo_returns prog ty info hinfo st r s) ?_
      refine NoMal.bind_returns hb ?_
      cases hk : info.kind <;> try simp only [kind?, hinfo, hk, Option.map_some] at h
      case string cap =>
        have := checkThat_ok' h
        simp only [decide_eq_true_eq] at this
        simp only [← hlen] at this
        simp only [this, ↓reduceIte]
        exact NoMal.pure _ st r s
      case array elem len =>
        have := checkThat_ok' h
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        obtain ⟨helem, hn⟩ := this
        have hi : intTy? prog elem = some ⟨8, false⟩ := by
          unfold intTy?
          cases ht : prog.types[elem]? with
          | none => simp [ht] at helem
          | some info =>
            obtain ⟨_, kind, _, _, _, _, _, _, _⟩ := info
            simp only [ht, Option.map_some, Option.some.injEq] at helem
            subst helem; rfl
        simp only [hi, ↓reduceIte, hlen, hn, beq_self_eq_true]
        exact NoMal.pure _ st r s
      all_goals
        show NoMal (if info.dynString = true then dynStringLiteral host bytes else unsupported _) st r s
        split
        · exact dynStringLiteral_noMal host bytes _ r _
        · exact NoMal.unsupported _ _ _ _
  | .tuple _ ⟨elems⟩, h, st, s => by
    simp only [checkConst] at h
    simp only [constValue]
    split at h
    · rename_i fields _
      obtain ⟨hlen, h⟩ := Fe.IR.Except.bind_ok_unit h
      have hlen := checkThat_ok' hlen
      simp only [beq_iff_eq] at hlen
      exact NoMal.bind (constValues_noMal prog host name r elems
        (checkConsts_parts prog name _ elems h (by simpa using hlen)) st s)
        fun _ _ _ _ => NoMal.pure _ _ _ _
    · cases h
  | .struct _ ⟨elems⟩, h, st, s => by
    simp only [checkConst] at h
    simp only [constValue]
    split at h
    · rename_i fields _
      obtain ⟨hlen, h⟩ := Fe.IR.Except.bind_ok_unit h
      have hlen := checkThat_ok' hlen
      simp only [beq_iff_eq] at hlen
      exact NoMal.bind (constValues_noMal prog host name r elems
        (checkConsts_parts prog name _ elems h (by simpa using hlen)) st s)
        fun _ _ _ _ => NoMal.pure _ _ _ _
    · cases h
  | .array _ ⟨elems⟩, h, st, s => by
    simp only [checkConst] at h
    simp only [constValue]
    split at h
    · rename_i elem len _
      obtain ⟨hlen, h⟩ := Fe.IR.Except.bind_ok_unit h
      have hlen := checkThat_ok' hlen
      simp only [beq_iff_eq] at hlen
      exact NoMal.bind (constValues_noMal prog host name r elems
        (checkConsts_parts prog name _ elems h (by simpa using hlen)) st s)
        fun _ _ _ _ => NoMal.pure _ _ _ _
    · cases h
  | .enum ty variant ⟨fields⟩, h, st, s => by
    simp only [checkConst] at h
    simp only [constValue]
    split at h
    · split at h
      · rename_i info _
        obtain ⟨hlen, h⟩ := Fe.IR.Except.bind_ok_unit h
        have hlen := checkThat_ok' hlen
        simp only [beq_iff_eq] at hlen
        exact NoMal.bind (constValues_noMal prog host name r fields
          (checkConsts_parts prog name _ fields h (by simpa using hlen)) st s)
          fun _ _ _ _ => NoMal.pure _ _ _ _
      · cases h
    · cases h

/-- Constants `checkConst` accepts evaluate without `malformed`, in order. -/
theorem constValues_noMal (prog : Program) (host : Host ρ σ) (name : String) (r : ρ) :
    ∀ (cs : List ConstValue), (∀ c ∈ cs, checkConst prog name c = .ok ()) → ∀ st s,
      NoMal (constValues prog host cs : InterpM ρ σ (List Value)) st r s
  | [], _, st, s => NoMal.pure _ st r s
  | c :: cs, h, st, s => by
    simp only [constValues]
    exact NoMal.bind (constValue_noMal prog host name r c (h c (List.mem_cons_self ..)) st s)
      fun _ st₁ s₁ _ => NoMal.bind (constValues_noMal prog host name r cs
        (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) st₁ s₁) fun _ _ _ _ => NoMal.pure _ _ _ _

end

end Fe.Sem
