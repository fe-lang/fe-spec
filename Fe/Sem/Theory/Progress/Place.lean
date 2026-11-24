import Fe.Sem.Theory.Progress.Step

/-!
# No `malformed`: place bases and the statements that walk places

`placeBase` for each kind of base, and the statements `Load`, `Borrow`, `MakeView` and `Store`,
which only resolve the base and leave a `walk` item.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

theorem newCell_returns (ty : TypeId) (v : Option Value) (st : InterpState) (r : ρ) (s : σ) :
    Returns (newCell ty v : InterpM ρ σ Nat) st r s st.cells.size ⟨st.cells.push v, st.tys.push ty⟩ s := rfl

theorem Frame.setRoot_returns (fr : Frame) (root : RootId) (ref : Ref) (h : root < fr.roots.size)
    (st : InterpState) (r : ρ) (s : σ) :
    Returns (fr.setRoot root ref : InterpM ρ σ Frame) st r s
      { fr with roots := fr.roots.set root (some ref) h } st s := by
  unfold Frame.setRoot
  simp only [h, ↓reduceDIte]
  exact Returns.pure _ _ _ _

/-- A root base: the root is the body's (`checkBody`: `root r`), the frame has a slot for it
    (`FrameWf.rootsSize`), and a root that names no location yet is a temporary or capability
    representation (`FrameWf.rootsSome`) whose value is defined (`statementUses` lists it). -/
theorem placeBase_root_noMal (prog : Program) (fr : Frame) (place : Place) (root : RootId)
    (hbase : place.base = .root root) (info : RootInfo) (hinfo : fr.body.roots[root]? = some info)
    (hsize : fr.roots.size = fr.body.roots.size)
    (hnone : fr.roots[root]? = some none →
      ∃ v, ((info.kind = .temporary v) ∨ (info.kind = .capabilityRepresentation v)) ∧ Defined fr v)
    (st : InterpState) (r : ρ) (s : σ) :
    NoMal (placeBase prog fr place : InterpM ρ σ (Ref × TypeId × List Step × Frame)) st r s := by
  have hlt : root < fr.roots.size := hsize ▸ (Array.getElem?_eq_some_iff.mp hinfo).1
  unfold placeBase
  rw [hbase]
  simp only
  rw [hinfo]
  refine NoMal.bind_returns (Returns.expectSome _ _ st r s) ?_
  cases hr : fr.roots[root]? with
  | none => rw [Array.getElem?_eq_getElem hlt] at hr; cases hr
  | some ref? =>
    cases ref? with
    | some ref => exact NoMal.pure _ _ _ _
    | none =>
      obtain ⟨v, hk, x, hx⟩ := hnone hr
      rcases hk with hk | hk <;> simp only [hk] <;>
      · refine NoMal.bind_returns (Returns.pure v st r s) ?_
        refine NoMal.bind_returns (Frame.value_returns fr v x hx st r s) ?_
        refine NoMal.bind_returns (newCell_returns _ _ st r s) ?_
        exact NoMal.bind_returns (Frame.setRoot_returns fr root _ hlt _ r s) (NoMal.pure _ _ _ _)

/-- A capability target base: the carrier is defined, of a capability type
    (`Verify.BodyCtx.baseTy`), so a reference (`hasType`). -/
theorem placeBase_capabilityTarget_noMal (prog : Program) (fr : Frame) (place : Place)
    (carrier : ValueId) (hbase : place.base = .capabilityTarget carrier) (info : ValueInfo)
    (hinfo : fr.body.values[carrier]? = some info) (tinfo : TypeInfo)
    (htinfo : prog.types[info.ty]? = some tinfo) (k : CapabilityKind) (target : TypeId)
    (hk : tinfo.kind = .capability k target) (ref : Ref) (hx : fr.env[carrier]? = some (some (.ref ref)))
    (st : InterpState) (r : ρ) (s : σ) :
    NoMal (placeBase prog fr place : InterpM ρ σ (Ref × TypeId × List Step × Frame)) st r s := by
  unfold placeBase
  rw [hbase]
  simp only
  refine NoMal.bind_returns (Frame.value_returns fr carrier _ hx st r s) ?_
  refine NoMal.bind_returns (Frame.valueTy_returns fr carrier info hinfo st r s) ?_
  have hsel : Returns (selectAccess prog fr (.ref ref) info.ty place.path.toList : InterpM ρ σ _) st r s
      (.ref ref, info.ty, place.path.toList) st s := by
    cases hp : place.path.toList with
    | nil => exact Returns.pure _ _ _ _
    | cons step more =>
      unfold selectAccess
      refine Returns.bind (typeInfo_returns prog _ tinfo htinfo st r s) ?_
      simp only [hk]
      exact Returns.pure _ _ _ _
  refine NoMal.bind_returns hsel ?_
  refine NoMal.bind_returns (typeInfo_returns prog _ tinfo htinfo st r s) ?_
  simp only [hk]
  exact NoMal.pure _ _ _ _

/-- A deref base: the pointer is defined, of a pointer type (`Verify.BodyCtx.baseTy`), so a
    pointer (`hasType`). -/
theorem placeBase_deref_noMal (prog : Program) (fr : Frame) (place : Place) (pointer : ValueId)
    (hbase : place.base = .deref pointer) (info : ValueInfo)
    (hinfo : fr.body.values[pointer]? = some info) (tinfo : TypeInfo)
    (htinfo : prog.types[info.ty]? = some tinfo) (pointee : TypeId) (space : AddressSpace)
    (hk : tinfo.kind = .ptr pointee space) (addr : Nat) (hx : fr.env[pointer]? = some (some (.ptr addr)))
    (st : InterpState) (r : ρ) (s : σ) :
    NoMal (placeBase prog fr place : InterpM ρ σ (Ref × TypeId × List Step × Frame)) st r s := by
  unfold placeBase
  rw [hbase]
  simp only
  refine NoMal.bind_returns (Frame.value_returns fr pointer _ hx st r s) ?_
  refine NoMal.bind_returns (Frame.valueTy_returns fr pointer info hinfo st r s) ?_
  refine NoMal.bind_returns (typeInfo_returns prog _ tinfo htinfo st r s) ?_
  simp only [hk]
  exact NoMal.pure _ _ _ _

/-! ## Statements that walk a place -/

section
variable (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame) (rest : List Frame)
  (statement : Statement) (st : InterpState) (r : ρ) (s : σ)

theorem statementWork_load_noMal (result : ValueId) (place : Place) (mode : ReadMode)
    (hkind : statement.kind = .define result (.load place mode))
    (hbase : NoMal (placeBase prog fr place : InterpM ρ σ (Ref × TypeId × List Step × Frame)) st r s) :
    NoMal (statementWork prog host m fr rest statement) st r s := by
  unfold statementWork
  rw [hkind]
  exact NoMal.bind hbase fun _ _ _ _ => NoMal.pure _ _ _ _

theorem statementWork_borrow_noMal (result : ValueId) (place : Place) (kind : BorrowKind)
    (provider : Option AddressSpace) (hkind : statement.kind = .define result (.borrow place kind provider))
    (hbase : NoMal (placeBase prog fr place : InterpM ρ σ (Ref × TypeId × List Step × Frame)) st r s) :
    NoMal (statementWork prog host m fr rest statement) st r s := by
  unfold statementWork
  rw [hkind]
  exact NoMal.bind hbase fun _ _ _ _ => NoMal.pure _ _ _ _

theorem statementWork_makeView_noMal (result : ValueId) (place : Place) (access : ViewAccess)
    (hkind : statement.kind = .define result (.makeView place access))
    (hbase : NoMal (placeBase prog fr place : InterpM ρ σ (Ref × TypeId × List Step × Frame)) st r s) :
    NoMal (statementWork prog host m fr rest statement) st r s := by
  unfold statementWork
  rw [hkind]
  exact NoMal.bind hbase fun _ _ _ _ => NoMal.pure _ _ _ _

theorem statementWork_store_noMal (destination : Place) (value : Operand)
    (hkind : statement.kind = .store destination value) (hdef : Defined fr value.value)
    (hbase : NoMal (placeBase prog fr destination : InterpM ρ σ (Ref × TypeId × List Step × Frame)) st r s) :
    NoMal (statementWork prog host m fr rest statement) st r s := by
  obtain ⟨x, hx⟩ := hdef
  unfold statementWork
  rw [hkind]
  exact NoMal.bind_returns (Frame.value_returns fr _ x hx st r s)
    (NoMal.bind hbase fun _ _ _ _ => NoMal.pure _ _ _ _)

/-- `End` of a session, of a borrow of a packed lane, or of anything else: the last needs the
    frame at a statement (`Frame.next_noMal`). -/
theorem statementWork_end_noMal (access : ValueId) (hkind : statement.kind = .end access)
    (hnext : NoMal (fr.next : InterpM ρ σ Frame) st r s) :
    NoMal (statementWork prog host m fr rest statement) st r s := by
  unfold statementWork
  rw [hkind]
  simp only
  split
  · exact NoMal.pure _ _ _ _
  · exact NoMal.pure _ _ _ _
  · exact NoMal.bind hnext fun _ _ _ _ => NoMal.pure _ _ _ _

end

end Fe.Sem
