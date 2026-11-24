import Fe.Sem.Theory.Progress.Terminator

/-!
# No `malformed`: enum tags and matches

`Value.tag`, `loadEnumTag`, `enumTag` (`GetEnumTag`, `IsEnumVariant`) and the `MatchEnum`
terminator.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

theorem Value.tag_returns (i : Nat) (xs : Array Value) (st : InterpState) (r : ρ) (s : σ) :
    Returns ((Value.variant i xs).tag : InterpM ρ σ Nat) st r s i st s :=
  Returns.pure i st r s

/-- What a read of an enum's tag through a reference needs: a cell reference reaches a variant
    in a cell that holds a value (`refHasType` gives the part's type where the path reaches one;
    findings C2 and C3 where it does not); a host reference outside contract state needs the
    type's memory layout (finding C7). -/
def TagReadable (prog : Program) (st : InterpState) (target : TypeId) : Ref → Prop
  | .cell id path => ∃ v i xs, st.cells[id]? = some (some v) ∧ v.reachPart path = some (some (.variant i xs))
  | .host space _ _ => space = .storage ∨ space = .transient ∨
      ∃ info, prog.types[target]? = some info ∧ info.memory.isSome
  | .entryLane .. => True

theorem loadEnumTag_noMal (prog : Program) (host : Host ρ σ) (ref : Ref) (ty : TypeId) (info : TypeInfo)
    (variants : Array VariantInfo) (hinfo : prog.types[ty]? = some info) (hk : info.kind = .enum variants)
    (st : InterpState) (hread : TagReadable prog st ty ref) (r : ρ) (s : σ) :
    NoMal (loadEnumTag prog host ref ty : InterpM ρ σ Nat) st r s := by
  unfold loadEnumTag
  refine NoMal.bind_returns (typeInfo_returns prog ty info hinfo st r s) ?_
  simp only [hk]
  have hjp : ∀ (t : Nat) st' s', NoMal (if t < variants.size then pure t
      else Fe.Sem.liftHost (Fe.M.panic 33) : InterpM ρ σ Nat) st' r s' := by
    intro t st' s'
    split
    · exact NoMal.pure _ _ _ _
    · exact NoMal.liftHost _ _ _ _
  cases ref with
  | cell id path =>
    obtain ⟨v, i, xs, hcell, hreach⟩ := hread
    exact NoMal.bind_returns (readCell_returns id path v _ st hcell hreach r s)
      (NoMal.of_returns (Value.tag_returns i xs st r s))
  | host space addr lane =>
    cases space with
    | storage => exact NoMal.bind (NoMal.liftHost _ _ _ _) fun _ _ _ _ =>
        NoMal.bind_returns (Returns.pure _ _ _ _) (hjp _ _ _)
    | transient => exact NoMal.bind (NoMal.liftHost _ _ _ _) fun _ _ _ _ =>
        NoMal.bind_returns (Returns.pure _ _ _ _) (hjp _ _ _)
    | memory | calldata | code =>
      obtain hs | hs | ⟨info', hinfo', hmem⟩ := hread
      · cases hs
      · cases hs
      · rw [hinfo] at hinfo'
        cases hinfo'
        obtain ⟨layout, hl⟩ := Option.isSome_iff_exists.mp hmem
        have hret : Returns (memLayout info : InterpM ρ σ MemLayout) st r s layout st s := by
          unfold memLayout; rw [hl]; exact Returns.pure _ _ _ _
        refine NoMal.bind_returns hret ?_
        split
        · exact NoMal.bind (NoMal.liftHost _ _ _ _) fun _ _ _ _ =>
            NoMal.bind_returns (Returns.pure _ _ _ _) (hjp _ _ _)
        · exact NoMal.bind (NoMal.unsupported _ _ _ _) fun _ _ _ _ => hjp _ _ _
  | entryLane _ _ _ _ _ _ _ => exact NoMal.bind (NoMal.unsupported _ _ _ _) fun _ _ _ _ => hjp _ _ _

/-- `enumTag` of a defined operand: of an enum type, its value is a variant (`hasType`); of an
    access to an enum, the reference must be readable (`TagReadable`). -/
theorem enumTag_noMal (prog : Program) (host : Host ρ σ) (fr : Frame) (operand : Operand)
    (x : Value) (hx : fr.env[operand.value]? = some (some x)) (info : ValueInfo)
    (hinfo : fr.body.values[operand.value]? = some info) (tinfo : TypeInfo)
    (htinfo : prog.types[info.ty]? = some tinfo)
    (hshape : (∃ variants, tinfo.kind = .enum variants ∧ ∃ i xs, x = .variant i xs) ∨
      (∃ k target ref tgt variants, tinfo.kind = .capability k target ∧ x = .ref ref ∧
        prog.types[target]? = some tgt ∧ tgt.kind = .enum variants))
    (st : InterpState) (r : ρ) (s : σ)
    (hread : ∀ k target ref, tinfo.kind = .capability k target → x = .ref ref →
      TagReadable prog st target ref) :
    NoMal (enumTag prog host fr operand : InterpM ρ σ Nat) st r s := by
  unfold enumTag
  refine NoMal.bind_returns (Frame.value_returns fr _ x hx st r s) ?_
  refine NoMal.bind_returns (Frame.valueTy_returns fr _ info hinfo st r s) ?_
  refine NoMal.bind_returns (typeInfo_returns prog _ tinfo htinfo st r s) ?_
  rcases hshape with ⟨variants, hk, i, xs, rfl⟩ | ⟨k, target, ref, tgt, variants, hk, rfl, htgt, hk'⟩
  · simp only [hk]
    exact NoMal.of_returns (Value.tag_returns i xs st r s)
  · simp only [hk]
    exact loadEnumTag_noMal prog host ref target tgt variants htgt hk' st (hread k target ref hk rfl) r s

/-- `MatchEnum` on an enum value (not through an access): its variant is below the variant
    count (`hasType`), and the match must have a case for it or a default (finding C17: the
    checker does not require it). -/
theorem execTerminator_matchEnum_noMal (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (value : Operand) (enumTy : TypeId) (cases : Array MatchCase)
    (default : Option Successor) (i : Nat) (xs : Array Value)
    (hx : fr.env[value.value]? = some (some (.variant i xs))) (info : ValueInfo)
    (hinfo : fr.body.values[value.value]? = some info) (tinfo : TypeInfo)
    (htinfo : prog.types[info.ty]? = some tinfo) (variants : Array VariantInfo)
    (hk : tinfo.kind = .enum variants)
    (hcase : ∃ target, ((cases.find? (·.variant == i)).map (·.target) <|> default) = some target ∧
      JumpsFit fr target)
    (st : InterpState) (r : ρ) (s : σ) :
    NoMal (execTerminator prog host m fr rest (.matchEnum value enumTy cases default)) st r s := by
  simp only [execTerminator]
  have htag : Returns (enumTag prog host fr value : InterpM ρ σ Nat) st r s i st s := by
    unfold enumTag
    refine Returns.bind (Frame.value_returns fr _ _ hx st r s) ?_
    refine Returns.bind (Frame.valueTy_returns fr _ info hinfo st r s) ?_
    refine Returns.bind (typeInfo_returns prog _ tinfo htinfo st r s) ?_
    simp only [hk]
    exact Value.tag_returns i xs st r s
  refine NoMal.bind_returns htag ?_
  obtain ⟨target, ht, block, hb, hs, hd, hp, hf⟩ := hcase
  rw [ht]
  refine NoMal.bind_returns (Returns.expectSome _ _ st r s) ?_
  exact NoMal.bind (jump_noMal fr target block hb hs hd hp hf st r s) fun _ _ _ _ => NoMal.pure _ _ _ _

theorem evalExpr_getEnumTag_noMal (prog : Program) (host : Host ρ σ) (fr : Frame) (value : Operand)
    (st : InterpState) (r : ρ) (s : σ) (h : NoMal (enumTag prog host fr value : InterpM ρ σ Nat) st r s) :
    NoMal (evalExpr prog host fr (.getEnumTag value)) st r s :=
  NoMal.bind h fun _ _ _ _ => NoMal.pure _ _ _ _

theorem evalExpr_isEnumVariant_noMal (prog : Program) (host : Host ρ σ) (fr : Frame) (value : Operand)
    (variant : Nat) (st : InterpState) (r : ρ) (s : σ)
    (h : NoMal (enumTag prog host fr value : InterpM ρ σ Nat) st r s) :
    NoMal (evalExpr prog host fr (.isEnumVariant value variant)) st r s :=
  NoMal.bind h fun _ _ _ _ => NoMal.pure _ _ _ _

end Fe.Sem
