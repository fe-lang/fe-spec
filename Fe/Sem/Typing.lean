import Fe.Sem.Machine

/-!
# Typing of values and machines

`hasType prog cells ty v` decides whether `v` is a value of type `ty`: an integer in the range of
its type, a variant of its enum with its fields' types, an aggregate of its type's shape, a
reference that reaches something (a cell of the store, or a host location) for an access.
`Machine.wellTyped` checks every defined value of every frame (and of the frames suspended in
sessions) against its type.

The intended theorems, stated here as documentation and not yet proved:

* **Preservation.** If `prog.check` succeeds, `m.wellTyped` holds, and `step prog host m`
  returns `.inl m'` in state `s'`, then `m'.wellTyped` holds in `s'`.
* **No malformed.** If `prog.check` succeeds and `m.wellTyped` holds, `step prog host m` never
  fails with `SpecError.malformed`.

The checked runner of the probe (`Tools/Probe.lean`) checks `wellTyped` after every step of every
run of the corpus: the empirical form of preservation.
-/

namespace Fe.Sem

open Fe.IR

/-- Whether `v` is a value of type `ty`, given the cell store `cells`. -/
def hasType (prog : Program) (cells : Array (Option Value)) : Nat → TypeId → Value → Bool
  | 0, _, _ => false
  | fuel + 1, ty, v =>
    match prog.types[ty]?, v with
    | some { kind := .int bits signed, .. }, .int n => (⟨bits, signed⟩ : IntTy).fits n
    | some { kind := .bool, .. }, .bool _ => true
    | some { kind := .ptr .., .. }, .ptr a => a < 2 ^ 256
    | some { kind := .string _, .. }, .word w => w < 2 ^ 256
    | some { kind := .item, .. }, .item => true
    | some { kind := .capability .., .. }, .ref r =>
      match r with
      | .cell id _ => id < cells.size
      | _ => true
    | some { kind := .tuple fields, .. }, .agg xs | some { kind := .closure fields, .. }, .agg xs =>
      fields.size == xs.size && (fields.zip xs).all fun (t, x) => hasType prog cells fuel t x
    | some { kind := .struct fields, .. }, .agg xs =>
      fields.size == xs.size && (fields.zip xs).all fun (f, x) => hasType prog cells fuel f.ty x
    | some { kind := .array elem len, .. }, .agg xs =>
      xs.size == len && xs.all (hasType prog cells fuel elem)
    | some { kind := .enum variants, .. }, .variant i xs =>
      match variants[i]? with
      | some variant => variant.fields.size == xs.size &&
          (variant.fields.zip xs).all fun (t, x) => hasType prog cells fuel t x
      | none => false
    | _, _ => false

/-- The first value of `fr` (or of a frame suspended in its sessions) that is not of its type. -/
def frameViolation (prog : Program) (cells : Array (Option Value)) : Nat → Frame → Option String
  | 0, _ => some "sessions nested too deep"
  | fuel + 1, fr =>
    let own := (fr.env.zip fr.body.values).zipIdx.findSome? fun ((v, info), i) =>
      match v with
      | some x =>
        if hasType prog cells (prog.types.size + 1) info.ty x then none
        else some s!"f{fr.func} v{i} = {repr x} is no value of type {info.ty}"
      | none => none
    own <|> fr.sessions.findSome? fun (_, suspended, _) => frameViolation prog cells fuel suspended

/-- The first ill-typed value of the machine, if there is one. -/
def Machine.violation (prog : Program) (cells : Array (Option Value)) (m : Machine) :
    Option String :=
  m.frames.findSome? (frameViolation prog cells 1024)

end Fe.Sem
