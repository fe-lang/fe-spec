import Fe.Sem.Machine

/-!
# Typing of values and machines

`hasType prog cells ty v` decides whether `v` is a value of type `ty`: an integer in the range of
its type, a variant of its enum with its fields' types, an aggregate of its type's shape, a
reference for an access that reaches a value of its target in a cell of the store, or a host
word or lane, or a packed element's lane.  `Machine.violation` checks every defined value of
every frame (and of the frames suspended in sessions), the cells of its roots and its lane
copies, and the values its work items hold, against their types.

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
    | some { kind := .capability _ target, .. }, .ref r =>
      match r with
      -- A cell reference reaches a value of the target in a cell that holds one.
      | .cell id path =>
        match cells[id]? with
        | some (some x) => match x.get path with
          | .ok part => hasType prog cells fuel target part
          | .error _ => false
        | _ => false
      | .host _ addr lane => addr < 2 ^ 256 && lane.all fun l => 0 < l.width && l.offset + l.width ≤ 32
      | .entryLane _ slot offset _ _ _ _ => slot < 2 ^ 256 && offset < 256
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

/-- The values a work item holds, with their types. -/
def itemValues (fr : Frame) : Item → List (TypeId × Value)
  | .define result v => match fr.body.values[result]? with
    | some info => [(info.ty, v)]
    | none => []
  | .walk _ _ _ (.store ty v) => [(ty, v)]
  | _ => []

/-- The first value of `fr` (or of a frame suspended in its sessions) that is not of its type:
    its defined values, what the cells of its local slots and owned parameters hold, its lane
    copies, and the values its work holds. -/
def frameViolation (prog : Program) (cells : Array (Option Value)) : Nat → Frame → Option String
  | 0, _ => some "sessions nested too deep"
  | fuel + 1, fr =>
    let typed := hasType prog cells (prog.types.size + 1)
    let own := (fr.env.zip fr.body.values).zipIdx.findSome? fun ((v, info), i) =>
      match v with
      | some x =>
        if typed info.ty x then none
        else some s!"f{fr.func} v{i} = {repr x} is no value of type {info.ty}"
      | none => none
    let cell := fun (what : String) (id : Nat) (ty : TypeId) =>
      match cells[id]? with
      | some (some x) => if typed ty x then none else some s!"f{fr.func}: {what} holds {repr x}, no {ty}"
      | _ => none
    let roots := (fr.roots.zip fr.body.roots).zipIdx.findSome? fun ((r, info), i) =>
      match r, info.kind with
      | some (.cell id []), .localSlot _ | some (.cell id []), .paramPlace _ => cell s!"root r{i}" id info.ty
      | _, _ => none
    let copies := (fr.borrows.map (·.2) ++ ((fr.pending.map (·.copies)).getD #[])).findSome? fun copy =>
      cell s!"lane copy {copy.cell}" copy.cell copy.ty
    let work := fr.work.findSome? fun item => (itemValues fr item).findSome? fun (ty, x) =>
      if typed ty x then none else some s!"f{fr.func}: work item value {repr x} is no {ty}"
    own <|> roots <|> copies <|> work <|>
      fr.sessions.findSome? fun (_, suspended, _) => frameViolation prog cells fuel suspended

/-- The first ill-typed value of the machine, if there is one. -/
def Machine.violation (prog : Program) (cells : Array (Option Value)) (m : Machine) :
    Option String :=
  m.frames.findSome? (frameViolation prog cells 1024)

end Fe.Sem
