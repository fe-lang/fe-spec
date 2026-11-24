import Fe.Sem.Theory.StmtPreservation.Mono
import Fe.Sem.Theory.StmtPreservation.Drops

/-!
# Preservation for the work items that call a body

`invoke` (a statement's own call) and `call` of a body push the callee's frame, built by `enter`,
and leave the caller waiting.  That the callee's frame is typed is the other half's
(`preserve-frames`), stated here as `EnterTyped`; what is shown here is that the caller and the
frames under it stay typed in the cells `enter` leaves, and that the caller's lane copies move to
the call it waits on.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- The effect arguments of a call of `func` are references of the types the callee's provider
    roots have.  (The invariant does not carry this: an `invoke` item's effects are no
    `itemRefs`.) -/
def EffectsTyped (prog : Program) (cells : Array (Option Value)) (func : FuncId)
    (effects : Array (Nat × Ref)) : Prop :=
  ∀ f owner projection dropImpl result body, prog.funcs[func]? = some f →
    f.kind = .body owner projection dropImpl result body →
    ∀ root ∈ body.roots, ∀ binding, root.kind = .provider binding →
      ∀ r, (effects.find? (·.1 == binding.provider)).map (·.2) = some r →
        refHasType prog cells (typeFuel prog cells) root.ty r = true

/-- What `preserve-frames` proves of `enter`: from arguments of the callee's parameters' types
    (`argTypes`) and effect arguments of its providers' types, `enter` makes a typed frame, and
    only adds cells. -/
def EnterTyped (prog : Program) (host : Host ρ σ) (func : FuncId) (args : Array Value)
    (effects : Array (Nat × Ref)) : Prop :=
  ∀ st r s callee st' s', RunsTo (enter prog host func args effects) st r s callee st' s' →
    (∀ p ∈ argTypes prog func args, hasType prog st.cells (typeFuel prog st.cells) p.1 p.2 = true) →
    EffectsTyped prog st.cells func effects →
    Extends st.cells st'.cells ∧ FrameOk prog st'.cells 1023 callee

theorem effectsTyped_empty (prog : Program) (cells : Array (Option Value)) (func : FuncId) :
    EffectsTyped prog cells func #[] := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ r hr
  simp at hr

theorem stepWork_invoke (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (result : ValueId) (func : FuncId) (args : Array Value)
    (effects : Array (Nat × Ref)) (copies : Array LaneCopy) (items : List Item)
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (henter : EnterTyped prog host func args effects)
    (heffects : EffectsTyped prog st.cells func effects)
    (hviol : Machine.violation prog st.cells m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = .invoke result func args effects copies :: items)
    (hrun : RunsTo (stepWork prog host m fr rest (.invoke result func args effects copies) items)
      st r s m' st' s') :
    Machine.violation prog st'.cells m' = none := by
  have hall := (violation_eq_none _ _ _).1 hviol
  rw [hm] at hall
  have hfr := hall fr List.mem_cons_self
  have hitem := hfr.work _ (by rw [hwork]; exact List.mem_cons_self)
  simp only [stepWork] at hrun
  obtain ⟨callee, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
  obtain ⟨hext, hcallee⟩ := henter _ _ _ _ _ _ h₁ hitem.1 heffects
  rw [violation_eq_none]
  intro f hf
  simp only [List.mem_cons] at hf
  rcases hf with rfl | rfl | hf
  · exact hcallee
  · have h := hfr.extends hext
    refine ⟨h.env, h.roots, fun copy hcopy => h.copies copy ?_, fun i hi => by simp at hi,
      h.sessions⟩
    rw [mem_frameLaneCopies] at hcopy ⊢
    simp only [workCopies_nil, Option.map_some, Option.getD_some] at hcopy
    rw [hwork, workCopies_cons, Array.mem_append]
    rcases hcopy with (hcopy | hcopy | hcopy) | hcopy
    · exact .inl (.inl hcopy)
    · exact .inr (.inl hcopy)
    · exact .inl (.inr (.inr hcopy))
    · simp at hcopy
  · exact (hall f (List.mem_cons_of_mem _ hf)).extends hext

theorem stepWork_call_body (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (func : FuncId) (args : Array Value) (items : List Item) (f : Func)
    (owner : Owner) (projection dropImpl : Bool) (resultTy : TypeId) (body : Body)
    (hf : prog.funcs[func]? = some f) (hkind : f.kind = .body owner projection dropImpl resultTy body)
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (henter : EnterTyped prog host func args #[])
    (hviol : Machine.violation prog st.cells m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = .call func args :: items)
    (hrun : RunsTo (stepWork prog host m fr rest (.call func args) items) st r s m' st' s') :
    Machine.violation prog st'.cells m' = none := by
  have hall := (violation_eq_none _ _ _).1 hviol
  rw [hm] at hall
  have hfr := hall fr List.mem_cons_self
  have hitem := hfr.work _ (by rw [hwork]; exact List.mem_cons_self)
  simp only [stepWork] at hrun
  obtain ⟨f', st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨hf', rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₁
  rw [hf] at hf'
  cases hf'
  rw [hkind] at h₂
  simp only at h₂
  obtain ⟨callee, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₃
  obtain ⟨hext, hcallee⟩ := henter _ _ _ _ _ _ h₂ hitem.1 (effectsTyped_empty _ _ _)
  rw [violation_eq_none]
  intro g hg
  simp only [List.mem_cons] at hg
  rcases hg with rfl | rfl | hg
  · exact hcallee
  · have h := (frameOk_drop_item hwork hfr).extends hext
    refine ⟨h.env, h.roots, fun copy hcopy => h.copies copy ?_, h.work, h.sessions⟩
    rw [mem_frameLaneCopies] at hcopy ⊢
    simp only [Option.map_some, Option.getD_some] at hcopy
    rcases hcopy with (hcopy | hcopy | hcopy) | hcopy
    · exact .inl (.inl hcopy)
    · simp at hcopy
    · exact .inl (.inr (.inr hcopy))
    · exact .inr hcopy
  · exact (hall g (List.mem_cons_of_mem _ hg)).extends hext

end Fe.Sem
