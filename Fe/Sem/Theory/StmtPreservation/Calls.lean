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

/-- What `preserve-frames` proves of `enter`: from typed cells, arguments of the callee's
    parameters' types (`argTypes`) and effect arguments of its providers' types (`effectTypes`),
    `enter` makes a typed and shaped frame, and only adds cells, of their types. -/
def EnterTyped (prog : Program) (host : Host ρ σ) (func : FuncId) (args : Array Value)
    (effects : Array (Nat × Ref)) : Prop :=
  ∀ st r s callee st' s', RunsTo (enter prog host func args effects) st r s callee st' s' →
    CellsOk prog st →
    (∀ p ∈ argTypes prog func args, hasType prog st.tys (typeFuel prog) p.1 p.2 = true) →
    (∀ p ∈ effectTypes prog func effects, refHasType prog st.tys p.1 p.2 = true) →
    StoreExt st st' ∧ CellsOk prog st' ∧ FrameOk prog st' callee ∧ FrameShape true callee ∧
      callee.func = func

theorem stepWork_invoke (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (result : ValueId) (func : FuncId) (args : Array Value)
    (effects : Array (Nat × Ref)) (copies : Array LaneCopy) (items : List Item)
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (henter : EnterTyped prog host func args effects)
    (hcallres : ∃ info f, fr.body.values[result]? = some info ∧ prog.funcs[func]? = some f ∧
      (info.ty == BodyCtx.funcResult f || kind? prog (BodyCtx.funcResult f) == some .never) = true)
    (hviol : Machine.violation prog st m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = .invoke result func args effects copies :: items)
    (hrun : RunsTo (stepWork prog host m fr rest (.invoke result func args effects copies) items)
      st r s m' st' s') :
    Machine.violation prog st' m' = none := by
  obtain ⟨⟨hres, hca, ht, hsh⟩, hc, hfr, hrest⟩ := (violation_cons _ _ _ _ _ hm).1 hviol
  have hitem := hfr.work _ (by rw [hwork]; exact List.mem_cons_self)
  simp only [stepWork] at hrun
  obtain ⟨callee, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ hrun
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
  obtain ⟨hext, hc', hcallee, hshape, hfunc⟩ := henter _ _ _ _ _ _ h₁ hc hitem.1 hitem.2
  have hts := (frameShape_iff _ _).1 ht
  refine (violation_cons _ _ _ _ _ rfl).2 ⟨⟨?_, ?_, (frameShape_iff _ _).2 hshape, ?_⟩, hc', hcallee, ?_⟩
  · intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · intro result' copies' hp'
      simp only [Option.some.injEq, Pending.mk.injEq, PendingKind.define.injEq] at hp'
      obtain ⟨rfl, -⟩ := hp'
      rw [hfunc]
      exact hcallres
    · exact results_top hres (by rfl) p hp
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · rfl
    · exact hca f hf
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact (frameShape_iff _ _).2 ⟨hts.env, hts.roots, hts.flags, hts.block, hts.located,
        by simp [GotOk], by simp⟩
    · exact hsh f hf
  intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · have h := hfr.ext hext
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
  · exact (hrest f hf).ext hext

theorem stepWork_call_body (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (func : FuncId) (args : Array Value) (items : List Item) (f : Func)
    (owner : Owner) (projection dropImpl : Bool) (resultTy : TypeId) (body : Body)
    (hf : prog.funcs[func]? = some f) (hkind : f.kind = .body owner projection dropImpl resultTy body)
    (st : InterpState) (r : ρ) (s : σ) (m' : Machine) (st' : InterpState) (s' : σ)
    (henter : EnterTyped prog host func args #[])
    (hviol : Machine.violation prog st m = none) (hm : m.frames = fr :: rest)
    (hwork : fr.work = .call func args :: items)
    (hrun : RunsTo (stepWork prog host m fr rest (.call func args) items) st r s m' st' s') :
    Machine.violation prog st' m' = none := by
  obtain ⟨⟨hres, hca, ht, hsh⟩, hc, hfr, hrest⟩ := (violation_cons _ _ _ _ _ hm).1 hviol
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
  obtain ⟨hext, hc', hcallee, hshape, hfunc⟩ := henter _ _ _ _ _ _ h₂ hc hitem.1
    (by simp [effectTypes]; split <;> simp)
  have hts := (frameShape_iff _ _).1 ht
  refine (violation_cons _ _ _ _ _ rfl).2 ⟨⟨?_, ?_, (frameShape_iff _ _).2 hshape, ?_⟩, hc', hcallee, ?_⟩
  · intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · intro result' copies' hp'
      simp at hp'
    · exact results_top hres (by rfl) p hp
  · intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · rfl
    · exact hca g hg
  · intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · refine (frameShape_iff _ _).2 ⟨hts.env, hts.roots, hts.flags, hts.block, hts.located, ?_,
        by simp⟩
      have := hts.got
      rw [hwork] at this
      exact this.tail
    · exact hsh g hg
  intro g hg
  rcases List.mem_cons.1 hg with rfl | hg
  · have h := (frameOk_drop_item hwork hfr).ext hext
    refine ⟨h.env, h.roots, fun copy hcopy => h.copies copy ?_, h.work, h.sessions⟩
    rw [mem_frameLaneCopies] at hcopy ⊢
    simp only [Option.map_some, Option.getD_some] at hcopy
    rcases hcopy with (hcopy | hcopy | hcopy) | hcopy
    · exact .inl (.inl hcopy)
    · simp at hcopy
    · exact .inl (.inr (.inr hcopy))
    · exact .inr hcopy
  · exact (hrest g hg).ext hext

end Fe.Sem
