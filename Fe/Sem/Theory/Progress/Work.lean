import Fe.Sem.Theory.Progress.Place

/-!
# No `malformed`: work items

The work items of `stepWork` that make no call and walk no place: `define`, `finish`, the empty
`storeBacks` and `dropParts`, `release`, `dropPart` with no checks left, and the `unwind` of the
outermost frame.  An item that waits for a call's result (`located`, `got`, `setWord`, `dropped`)
at the head of the innermost frame's work is `malformed` (`stepWork`'s last case): the structural
invariant must say the item after a `call` is consumed by `deliver` (inventory, class (s)).
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

section
variable (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame) (rest : List Frame)
  (items : List Item) (st : InterpState) (r : ρ) (s : σ)

/-- The facts `Frame.next` needs of a frame at a statement. -/
def AtStatement (fr : Frame) : Prop :=
  ∃ block statement, fr.body.blocks[fr.block]? = some block ∧
    block.statements[fr.stmt]? = some statement ∧
    ∀ drops, fr.body.drops = some drops → ∀ u ∈ drops.updates.toList, u.flag < fr.flags.size

theorem stepWork_finish_noMal (h : AtStatement fr) :
    NoMal (stepWork prog host m fr rest .finish items) st r s := by
  obtain ⟨block, statement, hb, hs, hf⟩ := h
  exact NoMal.bind (Frame.next_noMal fr block statement hb hs hf st r s) fun _ _ _ _ => NoMal.pure _ _ _ _

theorem stepWork_define_noMal (result : ValueId) (v : Value) (hresult : result < fr.env.size)
    (h : AtStatement fr) :
    NoMal (stepWork prog host m fr rest (.define result v) items) st r s := by
  obtain ⟨block, statement, hb, hs, hf⟩ := h
  obtain ⟨fr₁, h₁, -, hf₁, hb₁, hbl₁, hst₁⟩ := Frame.define_returns fr result v hresult st r s
  simp only [stepWork]
  refine NoMal.bind_returns h₁ ?_
  refine NoMal.bind (Frame.next_noMal fr₁ block statement (hb₁ ▸ hbl₁ ▸ hb) (hst₁ ▸ hs) ?_ st r s)
    fun _ _ _ _ => NoMal.pure _ _ _ _
  intro drops hd u hu
  rw [hf₁]
  exact hf drops (hb₁ ▸ hd) u hu

theorem stepWork_storeBacks_nil_noMal :
    NoMal (stepWork prog host m fr rest (.storeBacks []) items) st r s := NoMal.pure _ _ _ _

theorem stepWork_release_noMal (copy : LaneCopy) :
    NoMal (stepWork prog host m fr rest (.release copy) items) st r s := NoMal.pure _ _ _ _

theorem stepWork_dropParts_nil_noMal (src : DropSrc) (ty : TypeId) (fieldWise : Bool) :
    NoMal (stepWork prog host m fr rest (.dropParts src ty [] fieldWise) items) st r s := NoMal.pure _ _ _ _

theorem stepWork_dropPart_nochecks_noMal (part : DropPartWork) (h : part.checks = []) :
    NoMal (stepWork prog host m fr rest (.dropPart part) items) st r s := by
  simp only [stepWork, h]
  exact NoMal.pure _ _ _ _

/-- The `unwind` of the outermost frame halts (a Fe exit, or `unsupported` for a self-destruct
    the host cannot do). -/
theorem stepWork_unwind_outermost_noMal (data : (Nat × Nat) ⊕ ByteArray) (destruct : Option Nat) :
    NoMal (stepWork prog host m fr [] (.unwind data destruct) items) st r s := by
  simp only [stepWork]
  have hhalt : ∀ (d : ByteArray) st' s', NoMal (halt host d destruct : InterpM ρ σ Machine) st' r s' := by
    intro d st' s'
    unfold halt
    cases destruct with
    | none =>
      first
        | exact NoMal.liftHost _ _ _ _
        | exact NoMal.bind_returns (Returns.pure () _ _ _) (NoMal.liftHost _ _ _ _)
    | some b =>
      simp only
      refine NoMal.bind (NoMal.liftHost _ _ _ _) fun o _ _ _ => ?_
      split
      · exact NoMal.bind (NoMal.unsupported _ _ _ _) fun _ _ _ _ => NoMal.liftHost _ _ _ _
      · exact NoMal.liftHost _ _ _ _
  cases data with
  | inl p => exact NoMal.bind (NoMal.liftHost _ _ _ _) fun d _ _ _ => hhalt d _ _
  | inr d => exact NoMal.bind_returns (Returns.pure d _ _ _) (hhalt d _ _)

end

end Fe.Sem
