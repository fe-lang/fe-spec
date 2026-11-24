import Fe.Sem.Theory.Shaped
import Fe.Sem.Theory.FramePreservation.Sessions

/-!
# `Yield` without its shape hypothesis

`execTerminator_yield` (`FramePreservation/Sessions.lean`) takes the shape of the frame it
suspends (`hshape`), because `Machine.violation` checks the shape of suspended frames since
`5f80407`. The suspended frame is the yielding frame jumped to its resume block; `jump` keeps a
frame's shape (`jump_shape`), given the frame's own shape and that the body's flag updates are in
range (`checkDrops`). `execTerminator_yield_typed` discharges `hshape` so.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- `jump` keeps the number of drop flags. -/
theorem jump_flags_size {prog : Program} {fr fr' : Frame} {target : Successor}
    (h : FrameShaped prog fr)
    (hflags : ∀ drops, fr.body.drops = some drops → ∀ u ∈ drops.updates.toList, u.flag < fr.flags.size)
    {st : InterpState} {r : ρ} {s : σ} {st' : InterpState} {s' : σ}
    (hret : Returns (Fe.Sem.jump fr target : InterpM ρ σ Frame) st r s fr' st' s') :
    fr'.flags.size = fr.flags.size ∧ fr'.work = [] := by
  unfold Fe.Sem.jump at hret
  obtain ⟨block, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  simp only at hret
  split at hret
  · obtain ⟨_, _, _, hm, -⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    rw [runI_malformed] at hm; cases hm
  obtain ⟨args, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  obtain ⟨fr₁, _, _, h₁, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
  rw [← Array.foldlM_toList] at h₁
  obtain ⟨-, hf₁, hb₁⟩ := FrameShaped.define_params _ fr fr₁ _ _ h h₁
  obtain ⟨fr'', h'', -, -, -, hfl⟩ := Frame.applyFlags_returns
    { fr₁ with block := target.block, stmt := 0, work := [] } (.blockStart target.block)
    (fun drops hd u hu => by
      simp only at hd ⊢; rw [hf₁]; exact hflags drops (hb₁ ▸ hd) u hu) _ r _
  have := Returns.unique hret h''
  subst this
  refine ⟨by rw [hfl]; simp [hf₁], ?_⟩
  obtain ⟨flags, rfl, -, -⟩ := Frames.applyFlags_run _ _ _ _ _ _ _ _ h''
  rfl

/-- A well-formed frame with no work whose flags are as many as its body's is of its shape. -/
theorem shape_of_wf {prog : Program} {fr : Frame} (hwf : FrameWf prog fr)
    (hflags : fr.flags.size = ((fr.body.drops.map (·.flags.size)).getD 0)) (hwork : fr.work = []) :
    frameShapeViolation false fr = none := by
  have hall : ((fr.roots.zip fr.body.roots).all fun a =>
      a.1.isSome || a.2.kind matches .temporary _ | .capabilityRepresentation _) = true := by
    rw [Array.all_eq_true]
    intro i hi
    simp only [Array.size_zip] at hi
    have hr : fr.roots[i]? = some fr.roots[i] := Array.getElem?_eq_getElem (by omega)
    have hb : fr.body.roots[i]? = some fr.body.roots[i] := Array.getElem?_eq_getElem (by omega)
    simp only [Array.getElem_zip]
    cases hri : fr.roots[i] with
    | some _ => simp
    | none =>
      rw [hri] at hr
      rcases hwf.rootsSome i _ hb hr with ⟨v, hv⟩ | ⟨v, hv⟩ <;> simp [hv]
  unfold frameShapeViolation
  simp only [hwf.envSize, hwf.rootsSize, hflags, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, show ¬ fr.block ≥ fr.body.blocks.size from Nat.not_le.mpr hwf.block,
    Bool.not_true, hwork, List.all_nil, Bool.false_and]
  split
  · rename_i hc
    rw [Bool.not_eq_true'] at hc
    exact Bool.noConfusion (hall.symm.trans hc)
  · rfl

/-- `jump` of a shaped frame of its shape gives a frame of its shape. -/
theorem jump_shape {prog : Program} {b : Bool} {fr fr' : Frame} {target : Successor}
    (hsh : FrameShaped prog fr) (hs : frameShapeViolation b fr = none)
    (hflags : ∀ drops, fr.body.drops = some drops → ∀ u ∈ drops.updates.toList, u.flag < fr.flags.size)
    {st : InterpState} {r : ρ} {s : σ} {st' : InterpState} {s' : σ}
    (hret : Returns (Fe.Sem.jump fr target : InterpM ρ σ Frame) st r s fr' st' s') :
    frameShapeViolation false fr' = none := by
  have htarget : target.block < fr.body.blocks.size := by
    unfold Fe.Sem.jump at hret
    obtain ⟨block, _, _, h₁, -⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    obtain ⟨hb, -, -⟩ := Frames.runI_expectSome _ _ _ _ _ _ _ _ h₁
    exact (Array.getElem?_eq_some_iff.mp hb).1
  have hsh' := hsh.jump htarget hflags hret
  obtain ⟨hfl, hwork⟩ := jump_flags_size hsh hflags hret
  have hbody : fr'.body = fr.body := by
    unfold Fe.Sem.jump at hret
    obtain ⟨block, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    simp only at hret
    split at hret
    · obtain ⟨_, _, _, hm, -⟩ := runI_bind _ _ _ _ _ _ _ _ hret
      rw [runI_malformed] at hm; cases hm
    obtain ⟨args, _, _, -, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    obtain ⟨fr₁, _, _, h₁, hret⟩ := runI_bind _ _ _ _ _ _ _ _ hret
    rw [← Array.foldlM_toList] at h₁
    obtain ⟨-, -, hb₁⟩ := FrameShaped.define_params _ fr fr₁ _ _ hsh h₁
    obtain ⟨flags, rfl, -, -⟩ := Frames.applyFlags_run _ _ _ _ _ _ _ _ hret
    exact hb₁
  have h3 : fr.flags.size = ((fr.body.drops.map (·.flags.size)).getD 0) := by
    unfold frameShapeViolation at hs
    split at hs; · cases hs
    split at hs; · cases hs
    split at hs; · cases hs
    rename_i h3
    simpa using h3
  exact shape_of_wf hsh'.wf (by rw [hfl, hbody]; exact h3) hwork

/-- `Yield` keeps the typing half, its suspended frame's shape discharged: from the yielding
    frame's shape (`Machine.Invariant`, `shaped_of_invariant`) and the flag updates in range
    (`checkDrops`). The yielded value's type (`hty`) is still a hypothesis. -/
theorem execTerminator_yield_typed (prog : Program) (host : Host ρ σ) (m : Machine)
    (fr caller : Frame) (rest : List Frame) (value : Operand) (resume : Successor)
    (result : ValueId) (copies : Array LaneCopy) (st : InterpState) (r : ρ) (s : σ)
    (m' : Machine) (st' : InterpState) (s' : σ) {b : Bool}
    (hv : Frames.Typing prog st { frames := fr :: caller :: rest })
    (hsh : FrameShaped prog fr) (hs : frameShapeViolation b fr = none)
    (hflags : ∀ drops, fr.body.drops = some drops → ∀ u ∈ drops.updates.toList, u.flag < fr.flags.size)
    (hpending : caller.pending = some ⟨.define result, copies⟩)
    (hsucc : Frames.SuccessorTyped fr.body resume)
    (hty : ∀ info, caller.body.values[result]? = some info →
      ∃ oinfo, fr.body.values[value.value]? = some oinfo ∧ oinfo.ty = info.ty)
    (h : runI (execTerminator prog host m fr (caller :: rest) (.yield value resume)) st r s =
      some (.ok (.ok (.inl m', st'), s'))) :
    Frames.Typing prog st' m' :=
  Frames.execTerminator_yield prog host m fr caller rest value resume result copies st r s m' st' s'
    hv (fun _ hj => jump_shape hsh hs hflags hj) hpending hsucc hty h

end Fe.Sem
