import Fe.Sem.Theory.FramePreservation.Jump
import Fe.Sem.Theory.Run

/-!
# What the checker says of terminators

`BodyCtx.successor` (`verify_successor`) that succeeds gives `SuccessorTyped`
(`successor_typed`); `BodyCtx.terminator` that succeeds gives it for every successor of the
terminator (`terminator_goto_typed`, `terminator_branch_typed`, `terminator_matchEnum_typed`,
`terminator_yield_typed`).
-/

set_option linter.unusedSimpArgs false

namespace Fe.Sem.Frames

open Fe.IR

/-- A `for` loop in `Except` whose body only yields succeeds only if its body succeeds on every
    element. -/
theorem forIn_except_ok {ε α : Type} (f : α → PUnit → Except ε (ForInStep PUnit))
    (hf : ∀ x y, f x ⟨⟩ = .ok y → y = .yield ⟨⟩) :
    ∀ (l : List α) (u : PUnit), forIn l ⟨⟩ f = .ok u → ∀ x ∈ l, ∃ y, f x ⟨⟩ = .ok y
  | [], _, _, x, hx => by simp at hx
  | a :: l, u, h, x, hx => by
    rw [List.forIn_cons] at h
    cases ha : f a ⟨⟩ with
    | error e => simp [ha, bind, Except.bind] at h
    | ok y =>
      have hy := hf a y ha
      subst hy
      simp only [ha, bind, Except.bind] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, ha⟩
      · exact forIn_except_ok f hf l u h x hx

theorem successor_typed (c : BodyCtx) (s : Successor) (h : c.successor s = .ok ()) :
    SuccessorTyped c.body s := by
  intro block hblock i param arg hp ha pinfo hpinfo
  unfold BodyCtx.successor at h
  simp only [hblock] at h
  obtain ⟨u, -, h₂⟩ := except_bind_ok h
  obtain ⟨u', h₃, -⟩ := except_bind_ok h₂
  rw [← Array.forIn_toList] at h₃
  have hmem : (param, arg) ∈ (block.params.zip s.args).toList := by
    rw [Array.toList_zip]
    exact List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr
      ⟨by simpa using hp, by simpa using ha⟩⟩
  obtain ⟨y, hy⟩ := forIn_except_ok _ (fun x y hxy => by
      obtain ⟨_, -, h1⟩ := except_bind_ok hxy
      obtain ⟨_, -, h2⟩ := except_bind_ok h1
      obtain ⟨_, -, h3⟩ := except_bind_ok h2
      simp only [pure, Except.pure, Except.ok.injEq] at h3
      exact h3.symm) _ u' h₃ _ hmem
  obtain ⟨t₁, h₄, h₅⟩ := except_bind_ok hy
  obtain ⟨t₂, h₆, h₇⟩ := except_bind_ok h₅
  obtain ⟨_, h₈, -⟩ := except_bind_ok h₇
  simp only [BodyCtx.valueTy, hpinfo, pure, Except.pure, Except.ok.injEq] at h₄
  subst h₄
  simp only [BodyCtx.operandTy, BodyCtx.valueTy] at h₆
  cases hai : c.body.values[arg.value]? with
  | none => simp [hai, throw, throwThe, MonadExceptOf.throw] at h₆
  | some ainfo =>
    simp only [hai, pure, Except.pure, Except.ok.injEq] at h₆
    subst h₆
    exact ⟨ainfo, rfl, by simpa using checkThat_ok h₈⟩

theorem foldlM_except_ok {ε α : Type} (f : α → Except ε PUnit) :
    ∀ (l : List α) (u : PUnit), l.foldlM (fun _ a => f a) ⟨⟩ = .ok u → ∀ x ∈ l, f x = .ok ⟨⟩
  | [], _, _, x, hx => by simp at hx
  | a :: l, u, h, x, hx => by
    rw [List.foldlM_cons] at h
    cases ha : f a with
    | error e => simp [ha, bind, Except.bind] at h
    | ok y =>
      simp only [ha, bind, Except.bind] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact foldlM_except_ok f l u h x hx

theorem forM_except_ok {ε α : Type} (f : α → Except ε PUnit) (as : Array α) (u : PUnit)
    (h : as.forM f = .ok u) : ∀ x ∈ as, f x = .ok ⟨⟩ := by
  intro x hx
  unfold Array.forM at h
  rw [← Array.foldlM_toList] at h
  exact foldlM_except_ok f _ u h x (Array.mem_toList_iff.mpr hx)

theorem terminator_goto_typed (c : BodyCtx) (t : Successor)
    (h : c.terminator (.goto t) = .ok ()) : SuccessorTyped c.body t :=
  successor_typed c t h

theorem terminator_branch_typed (c : BodyCtx) (cond : Operand) (t e : Successor)
    (h : c.terminator (.branch cond t e) = .ok ()) :
    SuccessorTyped c.body t ∧ SuccessorTyped c.body e := by
  simp only [BodyCtx.terminator] at h
  obtain ⟨_, -, h₁⟩ := except_bind_ok h
  obtain ⟨_, -, h₂⟩ := except_bind_ok h₁
  obtain ⟨u, ht, he⟩ := except_bind_ok h₂
  exact ⟨successor_typed c t (by cases u; exact ht), successor_typed c e he⟩

theorem terminator_matchEnum_typed (c : BodyCtx) (v : Operand) (enumTy : TypeId)
    (cases : Array MatchCase) (dflt : Option Successor)
    (h : c.terminator (.matchEnum v enumTy cases dflt) = .ok ()) :
    (∀ mc ∈ cases, SuccessorTyped c.body mc.target) ∧
      ∀ d, dflt = some d → SuccessorTyped c.body d := by
  simp only [BodyCtx.terminator] at h
  obtain ⟨k, -, h₁⟩ := except_bind_ok h
  split at h₁
  · obtain ⟨_, -, h₂⟩ := except_bind_ok h₁
    obtain ⟨_, -, h₃⟩ := except_bind_ok h₂
    obtain ⟨_, -, h₄⟩ := except_bind_ok h₃
    obtain ⟨u, h₅, h₆⟩ := except_bind_ok h₄
    refine ⟨fun mc hmc => successor_typed c _ (forM_except_ok _ cases u h₅ mc hmc), ?_⟩
    intro d hd
    subst hd
    exact successor_typed c d h₆
  · simp [BodyCtx.fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h₁

theorem terminator_yield_typed (c : BodyCtx) (v : Operand) (resume : Successor)
    (h : c.terminator (.yield v resume) = .ok ()) :
    SuccessorTyped c.body resume ∧ ∃ info, c.body.values[v.value]? = some info ∧
      info.ty = BodyCtx.funcResult c.func := by
  simp only [BodyCtx.terminator] at h
  obtain ⟨ty, h₀, h₁⟩ := except_bind_ok h
  obtain ⟨u, h₂, h₃⟩ := except_bind_ok h₁
  refine ⟨successor_typed c _ h₃, ?_⟩
  simp only [BodyCtx.operandTy, BodyCtx.valueTy] at h₀
  cases hv : c.body.values[v.value]? with
  | none => simp [hv, throw, throwThe, MonadExceptOf.throw] at h₀
  | some info =>
    simp only [hv, pure, Except.pure, Except.ok.injEq] at h₀
    subst h₀
    exact ⟨info, rfl, by simpa using checkThat_ok h₂⟩

theorem terminator_return_typed (c : BodyCtx) (v : Operand)
    (h : c.terminator (.return (some v)) = .ok ()) :
    ∃ info, c.body.values[v.value]? = some info ∧ info.ty = BodyCtx.funcResult c.func := by
  simp only [BodyCtx.terminator] at h
  obtain ⟨ty, h₀, h₁⟩ := except_bind_ok h
  simp only [BodyCtx.operandTy, BodyCtx.valueTy] at h₀
  cases hv : c.body.values[v.value]? with
  | none => simp [hv, throw, throwThe, MonadExceptOf.throw] at h₀
  | some info =>
    simp only [hv, pure, Except.pure, Except.ok.injEq] at h₀
    subst h₀
    exact ⟨info, rfl, by simpa using checkThat_ok h₁⟩

end Fe.Sem.Frames
