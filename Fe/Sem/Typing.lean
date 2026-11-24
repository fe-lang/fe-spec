import Fe.Sem.Machine
import Fe.IR.Verify

/-!
# Typing of values and machines

`hasType prog cells fuel ty v` decides whether `v` is a value of type `ty`: an integer in the
range of its type, a variant of its enum with its fields' types, an aggregate of its type's
shape, or a reference for an access (`refHasType`).  A cell reference is typed by what it
reaches in the cell, where it reaches anything: a reference into a variant of an enum the cell
now holds as another variant (an access that has ended, the enum reassigned since) is of its
type by shape, as the access checker keeps such a reference from being used.  A host reference
is a word address with a lane inside its word; a packed element's reference a word slot and an
offset inside the word.

`Machine.violation` checks, in every frame (and in the frames suspended in its sessions):

* every defined value against its type;
* every root that is a cell (local slots, owned parameters, temporaries, capability
  representations, providers a cell holds) against the root's type, a root cell that does not
  exist being a violation;
* every lane copy (of the frame's borrows, of the call it waits on, of its sessions, and of its
  work items): the copy's cell, which must exist and hold a value, against the copy's type, and
  the location it copies as a reference of that type;
* the values its work items hold, against their types (`itemValues`): a value a statement
  defines, a value to store and where, the arguments of a call to a body whose parameters'
  types the IR gives, the location a place walk starts from, a value a drop destroys.

Fuel: a reference into a cell is typed by what the cell holds, so typing a chain of references
through cells takes the type table's depth for each cell of it; `typeFuel` is enough for any
chain that visits no cell twice.

The theorems intended about it (`docs/design.md`, "Metatheory"): preservation, if
`Program.check prog = .ok ()`, `Machine.violation prog cells m = none` and `step` succeeds, then
the machine after the step has no violation; and no-`malformed` under the same hypotheses.  The
checked runner of the probe (`Tools/Probe.lean`) checks the machine after every step of every run
of the corpus: the empirical form of preservation.
-/

namespace Fe.Sem

open Fe.IR

/-- What `path` reaches of `v`: `some (some part)`, or `some none` when the path goes through a
    variant the value (or a part on the way) is not, or `none` when the path does not fit the
    value's shape. -/
def Value.reach : Value → List CellStep → Option (Option Value)
  | v, [] => some (some v)
  | .agg fields, .field i :: rest | .agg fields, .index i :: rest =>
    match fields[i]? with
    | some f => reach f rest
    | none => none
  | .variant idx fields, .variant v i :: rest =>
    if idx == v then
      match fields[i]? with
      | some f => reach f rest
      | none => none
    else some none
  | _, _ :: _ => none

/-- The fuel that types any chain of references through distinct cells. -/
def typeFuel (prog : Program) (cells : Array (Option Value)) : Nat :=
  (prog.types.size + 1) * (cells.size + 1)

mutual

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
    | some { kind := .capability _ target, .. }, .ref r => refHasType prog cells fuel target r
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

/-- Whether `r` is a reference to a value of type `target`. -/
def refHasType (prog : Program) (cells : Array (Option Value)) : Nat → TypeId → Ref → Bool
  | 0, _, _ => false
  | fuel + 1, target, r =>
    match r with
    -- A cell reference reaches a value of the target in a cell that holds one, or reaches
    -- into a variant the cell's value is not, or is to a cell not initialized yet.
    | .cell id path =>
      match cells[id]? with
      | some (some x) => match x.reach path with
        | some (some part) => hasType prog cells fuel target part
        | some none => true
        | none => false
      -- A cell not initialized yet (a local slot before its first store).
      | some none => true
      | none => false
    | .host _ addr lane => addr < 2 ^ 256 && lane.all fun l => 0 < l.width && l.offset + l.width ≤ 32
    | .entryLane _ slot offset _ _ _ _ => slot < 2 ^ 256 && offset < 256

end

/-- The arguments of a call with the types the callee's parameters give them: a plain value
    passed for an access is of the access's target (`enter` puts it in a fresh cell). -/
def argTypes (prog : Program) (func : FuncId) (args : Array Value) : List (TypeId × Value) :=
  match prog.funcs[func]? with
  | some f => ((BodyCtx.paramTys f).zip args).toList.filterMap fun (ty?, x) => ty?.map fun ty =>
    match x, prog.types[ty]?.map (·.kind) with
    | .ref _, _ => (ty, x)
    | _, some (TyKind.capability _ target) => (target, x)
    | _, _ => (ty, x)
  | none => []

/-- The values a work item holds, with their types. -/
def itemValues (prog : Program) (fr : Frame) : Item → List (TypeId × Value)
  | .define result v => match fr.body.values[result]? with
    | some info => [(info.ty, v)]
    | none => []
  | .walk _ _ _ (.store ty v) => [(ty, v)]
  | .call func args | .invoke _ func args _ _ => argTypes prog func args
  | .walk _ _ _ (.effect call) | .located _ _ _ (.effect call) | .got _ (.effect call _) =>
    argTypes prog call.callee call.args
  | .dropParts (.value v) ty _ _ => [(ty, v)]
  | _ => []

/-- The references a work item holds, with the types they reach. -/
def itemRefs : Item → List (TypeId × Ref)
  | .walk r ty _ _ => [(ty, r)]
  | _ => []

/-- The first value of `fr` (or of a frame suspended in its sessions) that is not of its type:
    its defined values, what the cells of its roots hold, its lane copies, and the values and
    references its work holds. -/
def frameViolation (prog : Program) (cells : Array (Option Value)) : Nat → Frame → Option String
  | 0, _ => some "sessions nested too deep"
  | fuel + 1, fr =>
    let typed := hasType prog cells (typeFuel prog cells)
    let refTyped := refHasType prog cells (typeFuel prog cells)
    let own := (fr.env.zip fr.body.values).zipIdx.findSome? fun ((v, info), i) =>
      match v with
      | some x =>
        if typed info.ty x then none
        else some s!"f{fr.func} v{i} = {repr x} is no value of type {info.ty}"
      | none => none
    -- A root cell exists; it may hold nothing yet (a local slot before its first store).
    let cell := fun (what : String) (id : Nat) (ty : TypeId) =>
      match cells[id]? with
      | some (some x) => if typed ty x then none else some s!"f{fr.func}: {what} holds {repr x}, no {ty}"
      | some none => none
      | none => some s!"f{fr.func}: {what} is no cell"
    let roots := (fr.roots.zip fr.body.roots).zipIdx.findSome? fun ((r, info), i) =>
      match r with
      | some (.cell id []) => cell s!"root r{i}" id info.ty
      | _ => none
    let copies := (fr.borrows.map (·.2) ++ ((fr.pending.map (·.copies)).getD #[]) ++
        fr.sessions.flatMap (·.2.2) ++ workCopies fr.work).findSome? fun copy =>
      match cells[copy.cell]? with
      | some (some _) =>
        cell s!"lane copy {copy.cell}" copy.cell copy.ty <|>
          if refTyped copy.ty copy.loc then none
          else some s!"f{fr.func}: lane copy {copy.cell} of {repr copy.loc}, no {copy.ty}"
      | _ => some s!"f{fr.func}: lane copy {copy.cell} holds nothing"
    let work := fr.work.findSome? fun item =>
      (itemValues prog fr item).findSome? (fun (ty, x) =>
        if typed ty x then none else some s!"f{fr.func}: work item value {repr x} is no {ty}") <|>
      (itemRefs item).findSome? fun (ty, r) =>
        if refTyped ty r then none else some s!"f{fr.func}: work item reference {repr r} is no {ty}"
    own <|> roots <|> copies <|> work <|>
      fr.sessions.findSome? fun (_, suspended, _) => frameViolation prog cells fuel suspended

/-- The first ill-typed value of the machine, if there is one. -/
def Machine.violation (prog : Program) (cells : Array (Option Value)) (m : Machine) :
    Option String :=
  m.frames.findSome? (frameViolation prog cells 1024)

end Fe.Sem
