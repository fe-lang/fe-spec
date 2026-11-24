import Fe.Sem.Theory.Progress.Expr
import Fe.Sem.Theory.Progress.CheckFacts

/-!
# No `malformed`: projections along a path

`ProjectValue v path` on a typed value, for a path the typing rules accept
(`Verify.BodyCtx.pathTy`) whose steps are fields and constant indices.  A variant field needs the
value to be that variant (finding C2) and a value index to be in range (finding C4), which
neither the checker nor the invariant gives.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

theorem zip_all_get {α β : Type} {p : α × β → Bool} {a : Array α} {b : Array β}
    (h : (a.zip b).all p = true) (hsize : a.size = b.size) {i : Nat} (hi : i < a.size) :
    p (a[i], b[i]'(hsize ▸ hi)) = true := by
  rw [Array.all_eq_true] at h
  have hz : i < (a.zip b).size := by rw [Array.size_zip]; omega
  have := h i hz
  rwa [Array.getElem_zip] at this

/-- A typed value of a product type has the field the type has, of the field's type. -/
theorem hasType_field {prog : Program} {cells : Array (Option Value)} {fuel : Nat} {ty : TypeId}
    {v : Value} (h : hasType prog cells (fuel + 1) ty v = true) {fields : Array TypeId}
    (hpf : productFields prog ty = some fields) {i : Nat} {ty' : TypeId} (hi : fields[i]? = some ty') :
    ∃ xs : Array Value, v = .agg xs ∧ ∃ hx : i < xs.size, hasType prog cells fuel ty' xs[i] = true := by
  have hlt : i < fields.size := (Array.getElem?_eq_some_iff.mp hi).1
  have hget : fields[i] = ty' := (Array.getElem?_eq_some_iff.mp hi).2
  unfold productFields kind? at hpf
  unfold hasType at h
  cases hty : prog.types[ty]? with
  | none => simp [hty] at hpf
  | some info =>
    obtain ⟨name, kind, m, st, p, d, g, nd, di⟩ := info
    rw [hty] at h hpf
    cases kind <;> simp only [Option.map_some, Option.some.injEq, reduceCtorEq] at hpf
    case tuple fs | closure fs =>
      subst hpf
      cases v <;> simp only [Bool.false_eq_true] at h
      case agg xs =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hsize, hall⟩ := h
        refine ⟨xs, rfl, hsize ▸ hlt, ?_⟩
        have := zip_all_get hall hsize hlt
        simpa [hget] using this
    case «struct» fs =>
      subst hpf
      cases v <;> simp only [Bool.false_eq_true] at h
      case agg xs =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hsize, hall⟩ := h
        have hlt' : i < fs.size := by simpa using hlt
        refine ⟨xs, rfl, hsize ▸ hlt', ?_⟩
        have := zip_all_get hall hsize hlt'
        simp only [Array.getElem_map] at hget
        simpa [hget] using this

/-- A typed value of an array type has every element below the length, of the element type. -/
theorem hasType_elem {prog : Program} {cells : Array (Option Value)} {fuel : Nat} {ty : TypeId}
    {v : Value} (h : hasType prog cells (fuel + 1) ty v = true) {elem : TypeId} {len : Nat}
    (hk : kind? prog ty = some (.array elem len)) {i : Nat} (hi : i < len) :
    ∃ xs : Array Value, v = .agg xs ∧ ∃ hx : i < xs.size, hasType prog cells fuel elem xs[i] = true := by
  unfold kind? at hk
  unfold hasType at h
  cases hty : prog.types[ty]? with
  | none => simp [hty] at hk
  | some info =>
    obtain ⟨name, kind, m, st, p, d, g, nd, di⟩ := info
    rw [hty] at h hk
    simp only [Option.map_some, Option.some.injEq] at hk
    subst hk
    cases v <;> simp only [Bool.false_eq_true] at h
    case agg xs =>
      simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at h
      obtain ⟨hsize, hall⟩ := h
      exact ⟨xs, rfl, hsize ▸ hi, hall i (hsize ▸ hi)⟩

theorem stepTy_index_const {c : BodyCtx} {ty mid : TypeId} {i : Nat}
    (h : c.stepTy ty (.index (.const i)) = .ok mid) :
    ∃ len, kind? c.prog ty = some (.array mid len) ∧ i < len := by
  unfold BodyCtx.stepTy kindOf at h
  cases hty : c.prog.types[ty]? with
  | none => simp [hty, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | some info =>
    cases hk : info.kind <;>
      simp [hty, hk, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, BodyCtx.fail,
        checkThat, pure, Except.pure] at h
    case array elem len =>
      split at h
      · cases h
      · rename_i heq
        cases h
        refine ⟨len, by simp [kind?, hty, hk], ?_⟩
        split at heq
        · assumption
        · cases heq

/-- A step that is a field or a constant index. -/
def Step.plain : Step → Bool
  | .field _ | .index (.const _) => true
  | _ => false

/-- `ProjectValue` along a path of fields and constant indices the typing rules accept, of a
    value of the path's start type with fuel for the path. -/
theorem projectValue_path_noMal (c : BodyCtx) (fr : Frame) (cells : Array (Option Value))
    (st : InterpState) (r : ρ) (s : σ) :
    ∀ (path : List Step) (ty ty' : TypeId) (v : Value) (fuel : Nat),
      c.pathTy ty path = .ok ty' → path.all Step.plain = true → path.length < fuel →
      hasType c.prog cells fuel ty v = true →
      NoMal (path.foldlM (projectValue fr) v : InterpM ρ σ Value) st r s
  | [], _, _, v, _, _, _, _, _ => NoMal.pure v st r s
  | step :: path, ty, ty', v, fuel, hpath, hplain, hlen, hv => by
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hlen; omega⟩
    simp only [BodyCtx.pathTy, List.foldlM_cons] at hpath
    obtain ⟨mid, hstep, hrest⟩ := Except.bind_ok hpath
    simp only [List.all_cons, Bool.and_eq_true] at hplain
    obtain ⟨hp, hplain⟩ := hplain
    simp only [List.length_cons] at hlen
    simp only [List.foldlM_cons]
    have hnext : ∀ (x : Value), hasType c.prog cells fuel mid x = true →
        NoMal (path.foldlM (projectValue fr) x : InterpM ρ σ Value) st r s := fun x hx =>
      projectValue_path_noMal c fr cells st r s path mid ty' x fuel hrest hplain (by omega) hx
    match step, hp with
    | .field i, _ =>
      simp only [BodyCtx.stepTy] at hstep
      cases hpf : productFields c.prog ty with
      | none => simp [hpf, BodyCtx.fail, throw, throwThe, MonadExceptOf.throw] at hstep
      | some fields =>
        cases hfi : fields[i]? with
        | none => simp [hpf, hfi, BodyCtx.fail, throw, throwThe, MonadExceptOf.throw] at hstep
        | some f =>
          simp only [hpf, hfi, pure, Except.pure, Except.ok.injEq] at hstep
          subst hstep
          obtain ⟨xs, rfl, hx, htx⟩ := hasType_field hv hpf hfi
          have hret : Returns (projectValue fr (.agg xs) (.field i) : InterpM ρ σ Value) st r s xs[i] st s := by
            unfold projectValue
            simp only [Array.getElem?_eq_getElem hx]
            exact Returns.expectSome _ _ st r s
          exact NoMal.bind_returns hret (hnext _ htx)
    | .index (.const i), _ =>
      obtain ⟨len, hk', hi⟩ := stepTy_index_const hstep
      obtain ⟨xs, rfl, hx, htx⟩ := hasType_elem hv hk' hi
      have hret : Returns (projectValue fr (.agg xs) (.index (.const i)) : InterpM ρ σ Value)
          st r s xs[i] st s := by
        unfold projectValue
        refine Returns.bind (Returns.pure i st r s) ?_
        simp only [Array.getElem?_eq_getElem hx]
        exact Returns.expectSome _ _ st r s
      exact NoMal.bind_returns hret (hnext _ htx)

end Fe.Sem
