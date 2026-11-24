import Fe.Sem.Theory.StmtPreservation.Basic
import Fe.Sem.Theory.StmtPreservation.Monad

/-!
# The frame operations a statement ends with

`Frame.applyFlags`, `Frame.next` and `Frame.define` change neither the cells nor the host, and
keep a frame typed (`define` given a value of the defined value's type).
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- The lane copies one work item holds (the summand of `workCopies`). -/
def itemCopies : Item → Array LaneCopy
  | .walk _ _ _ (.effect call) | .located _ _ _ (.effect call) | .got _ (.effect call _) =>
    call.copies.map (·.2.2)
  | .invoke _ _ _ _ copies => copies
  | .storeBacks copies => copies.toArray
  | .release copy => #[copy]
  | _ => #[]

theorem foldl_append_init (g : Item → Array LaneCopy) :
    ∀ (l : List Item) (init : Array LaneCopy),
      l.foldl (fun acc x => acc ++ g x) init = init ++ l.foldl (fun acc x => acc ++ g x) #[]
  | [], init => by simp
  | a :: l, init => by
    simp only [List.foldl]
    rw [foldl_append_init g l (init ++ g a), foldl_append_init g l (#[] ++ g a)]
    simp [Array.append_assoc]

theorem workCopies_eq (l : List Item) : workCopies l = l.foldl (fun acc x => acc ++ itemCopies x) #[] := by
  unfold workCopies
  congr

theorem workCopies_nil : workCopies [] = #[] := rfl

theorem workCopies_cons (a : Item) (l : List Item) :
    workCopies (a :: l) = itemCopies a ++ workCopies l := by
  rw [workCopies_eq, workCopies_eq, List.foldl, foldl_append_init]
  simp

theorem workCopies_append (a l : List Item) :
    workCopies (a ++ l) = workCopies a ++ workCopies l := by
  induction a with
  | nil => simp [workCopies_nil]
  | cons x a ih => rw [List.cons_append, workCopies_cons, workCopies_cons, ih, Array.append_assoc]

theorem mem_frameLaneCopies (fr : Frame) (copy : LaneCopy) :
    copy ∈ frameLaneCopies fr ↔
      (copy ∈ fr.borrows.map (·.2) ∨ copy ∈ (fr.pending.map (·.copies)).getD #[] ∨
        copy ∈ fr.sessions.flatMap (·.2.2)) ∨ copy ∈ workCopies fr.work := by
  simp only [frameLaneCopies, Array.mem_append, or_assoc]

/-- A fold whose step keeps the state and `P` keeps both. -/
theorem list_foldlM_inv {α β : Type} (P : β → Prop) (f : β → α → InterpM ρ σ β)
    (hf : ∀ b a st r s b' st' s', P b → RunsTo (f b a) st r s b' st' s' → st' = st ∧ s' = s ∧ P b') :
    ∀ (l : List α) (init : β) st r s b st' s', P init → RunsTo (l.foldlM f init) st r s b st' s' →
      st' = st ∧ s' = s ∧ P b
  | [], init, st, r, s, b, st', s', hp, h => by
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨rfl, rfl, hp⟩
  | a :: l, init, st, r, s, b, st', s', hp, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨b₁, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
    obtain ⟨rfl, rfl, hp₁⟩ := hf _ _ _ _ _ _ _ _ hp h₁
    exact list_foldlM_inv P f hf l b₁ _ _ _ _ _ _ hp₁ h₂

theorem applyFlags_run (fr : Frame) (point : DropPoint) (st : InterpState) (r : ρ) (s : σ)
    (fr' : Frame) (st' : InterpState) (s' : σ) (h : RunsTo (fr.applyFlags point) st r s fr' st' s') :
    st' = st ∧ s' = s ∧ fr' = { fr with flags := fr'.flags } ∧ fr'.flags.size = fr.flags.size := by
  unfold Frame.applyFlags at h
  split at h
  · obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨rfl, rfl, by cases fr'; rfl, rfl⟩
  · obtain ⟨flags, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
    rw [← Array.foldlM_toList] at h₁
    obtain ⟨rfl, rfl, hsize⟩ := list_foldlM_inv (fun (b : Array Bool) => b.size = fr.flags.size) _
      (fun flags update st r s b' st' s' hp h => by
        split at h
        · split at h
          · obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
            exact ⟨rfl, rfl, by simp [hp]⟩
          · exact absurd h (runI_malformed _ _ _ _ _ _ _)
        · obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
          exact ⟨rfl, rfl, hp⟩) _ _ _ _ _ _ _ _ rfl h₁
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₂
    exact ⟨rfl, rfl, rfl, hsize⟩

theorem next_run (fr : Frame) (st : InterpState) (r : ρ) (s : σ) (fr' : Frame)
    (st' : InterpState) (s' : σ) (h : RunsTo fr.next st r s fr' st' s') :
    st' = st ∧ s' = s ∧ ∃ flags, flags.size = fr.flags.size ∧
      fr' = { fr with stmt := fr.stmt + 1, work := [], flags } := by
  unfold Frame.next at h
  obtain ⟨_, st₁, s₁, h₁, h₂⟩ := runI_bind _ _ _ _ _ _ _ _ h
  obtain ⟨_, rfl, rfl⟩ := runI_expectSome _ _ _ _ _ _ _ _ h₁
  obtain ⟨fr₂, st₂, s₂, h₂, h₃⟩ := runI_bind _ _ _ _ _ _ _ _ h₂
  obtain ⟨rfl, rfl, hfr, hsize⟩ := applyFlags_run _ _ _ _ _ _ _ _ h₂
  obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h₃
  rw [hfr]
  exact ⟨rfl, rfl, fr₂.flags, hsize, rfl⟩

/-- The roots of `fr` after `Frame.define fr v`: a temporary or capability representation made
    for `v` is reset. -/
def definedRoots (fr : Frame) (v : ValueId) : Array (Option Ref) :=
  (fr.roots.zip fr.body.roots).map fun (r, info) =>
    match info.kind with
    | .temporary source | .capabilityRepresentation source => if source == v then none else r
    | _ => r

theorem define_run (fr : Frame) (v : ValueId) (x : Value) (st : InterpState) (r : ρ) (s : σ)
    (fr' : Frame) (st' : InterpState) (s' : σ) (h : RunsTo (fr.define v x) st r s fr' st' s') :
    st' = st ∧ s' = s ∧ ∃ hv : v < fr.env.size,
      fr' = { fr with env := fr.env.set v (some x) hv, roots := definedRoots fr v } := by
  unfold Frame.define at h
  split at h
  · rename_i hv
    obtain ⟨rfl, rfl, rfl⟩ := runI_pure _ _ _ _ _ _ _ h
    exact ⟨rfl, rfl, hv, rfl⟩
  · exact absurd h (runI_malformed _ _ _ _ _ _ _)

/-- A frame after its statement is typed if it was before. -/
theorem frameOk_next {prog : Program} {st : InterpState} {fuel : Nat} {fr : Frame}
    (h : FrameOk prog st fuel fr) (stmt : Nat) (flags : Array Bool) :
    FrameOk prog st fuel { fr with stmt, work := [], flags } := by
  refine ⟨h.env, h.roots, fun copy hcopy => h.copies copy ?_, fun item hitem => by simp at hitem,
    h.sessions⟩
  rw [mem_frameLaneCopies] at hcopy ⊢
  simp only [workCopies_nil] at hcopy
  rcases hcopy with hcopy | hcopy
  · exact .inl hcopy
  · simp at hcopy

theorem getElem?_definedRoots {fr : Frame} {v : ValueId} {i : Nat} {r : Ref}
    (h : (definedRoots fr v)[i]? = some (some r)) : fr.roots[i]? = some (some r) := by
  unfold definedRoots at h
  rw [Array.getElem?_map] at h
  cases hz' : (fr.roots.zip fr.body.roots)[i]? with
  | none => simp [hz'] at h
  | some p =>
    obtain ⟨r', info⟩ := p
    have hz := Array.getElem?_zip_eq_some.1 hz'
    rw [hz.1]
    rw [hz', Option.map_some, Option.some.injEq] at h
    congr 1
    revert h
    dsimp only
    split <;> (try split) <;> simp_all

/-- A frame with `v` defined as a value of `v`'s type is typed if it was before. -/
theorem frameOk_define {prog : Program} {st : InterpState} {fuel : Nat} {fr : Frame}
    (h : FrameOk prog st fuel fr) (v : ValueId) (x : Value) (hv : v < fr.env.size)
    (hx : ∀ info, fr.body.values[v]? = some info →
      hasType prog st.tys (typeFuel prog) info.ty x = true) :
    FrameOk prog st fuel { fr with env := fr.env.set v (some x) hv, roots := definedRoots fr v } := by
  refine ⟨?_, ?_, h.copies, h.work, h.sessions⟩
  · intro i y info hy hinfo
    simp only [Array.getElem?_set] at hy
    split at hy
    · rename_i hiv
      subst hiv
      simp only [Option.some.injEq] at hy
      subst hy
      exact hx info hinfo
    · exact h.env i y info hy hinfo
  · intro i r info hr hinfo
    exact h.roots i r info (getElem?_definedRoots hr) hinfo

end Fe.Sem
