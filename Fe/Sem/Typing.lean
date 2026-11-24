import Fe.Sem.Machine
import Fe.IR.Verify

/-!
# Typing of values and machines

A store typing: every cell has the type it was made for (`InterpState.tys`, a ghost field that
`newCell` records and no behaviour reads).

* `hasType prog tys fuel ty v` decides whether `v` is a value of type `ty`: an integer in the
  range of its type, a variant of its enum with its fields' types, an aggregate of its type's
  shape, or a reference for an access (`refHasType`).  The fuel bounds only the nesting of the
  value's parts; a reference is not followed.
* `refHasType prog tys target r`: a cell reference `cell id path` reaches a `target` when the
  cell's type, walked along `path` (`cellPathTy`), is `target` (a step into a variant by shape,
  whatever variant the cell holds now); a host reference is a word address in a space whose
  layout the target has, with a lane within the word only in storage or transient storage; a
  packed element's reference is a word slot of a state space and a word offset (what the
  collection's `locate` gives its codec), whose element type walked along its path is `target`.
* `Machine.violation prog st m` checks: every cell holds nothing or a value of its type; in every
  frame (and every frame suspended in a session) every defined value, every root (by the
  reference rule, against the root's type), every lane copy (its cell of the copy's type, holding
  a value, and the location it copies), the values its work items hold, the reference a place
  walk starts from, and the effects of a call being made or located (against the callee's
  provider roots).
* The machine's shape: it has a frame; every frame but the innermost waits for a call; each
  frame's arrays are as long as its body's, its block is in range, a root not yet located is a
  temporary or a capability representation, a codec result belongs to a packed element, and the
  innermost frame's next item does not wait for a call (`frameShapeViolation`).
* `Machine.Invariant prog st m` adds what is not executable cheaply: every frame's body is the
  body of its function in the program.

Values are checked at `typeFuel prog`, the table's size plus one: a value of a type has at most
that nesting of parts when the table is acyclic, as `checkTypeTable` checks.

The theorems intended about it (`docs/design.md`, "Metatheory"): preservation, if
`Program.check prog = .ok ()`, `Machine.Invariant` before a `step` gives it after; and
no-`malformed` under the same hypotheses.  The checked runner of the probe checks
`Machine.violation` after every step of every run of the corpus.
-/

namespace Fe.Sem

open Fe.IR

/-- The type a cell path reaches from `ty`: fields of products, elements of arrays, fields of
    variants (whatever variant a value holds). -/
def cellPathTy (prog : Program) : TypeId → List CellStep → Option TypeId
  | ty, [] => some ty
  | ty, step :: rest => do
    let info ← prog.types[ty]?
    let next ← match info.kind, step with
      | .tuple fields, .field i | .closure fields, .field i => fields[i]?
      | .struct fields, .field i => (·.ty) <$> fields[i]?
      -- A cell path's index is a number: in range, or the reference reaches nothing.
      | .array elem len, .index i => if i < len then some elem else none
      | .enum variants, .variant v i => variants[v]? >>= (·.fields[i]?)
      | _, _ => none
    cellPathTy prog next rest

/-- The fuel at which values are checked. -/
def typeFuel (prog : Program) : Nat := prog.types.size + 1

/-- Whether `r` is a reference to a place of type `target`, given the store typing `tys`. -/
def refHasType (prog : Program) (tys : Array TypeId) (target : TypeId) : Ref → Bool
  | .cell id path => match tys[id]? with
    | some ty => cellPathTy prog ty path == some target
    | none => false
  | .host space addr lane =>
    let layout := match prog.types[target]?, space with
      | some info, .storage | some info, .transient => info.storage.isSome
      | some info, _ => info.memory.isSome
      | none, _ => false
    addr < 2 ^ 256 && layout && lane.all fun l =>
      0 < l.width && l.offset + l.width ≤ 32 && (space == .storage || space == .transient)
  | .entryLane space slot offset _ _ ty path =>
    -- The offset is a word the collection's `locate` computes and its codec reads; any word.
    slot < 2 ^ 256 && offset < 2 ^ 256 && (space == .storage || space == .transient) &&
      cellPathTy prog ty path == some target

/-- Whether `v` is a value of type `ty`, given the store typing `tys`. -/
def hasType (prog : Program) (tys : Array TypeId) : Nat → TypeId → Value → Bool
  | 0, _, _ => false
  | fuel + 1, ty, v =>
    match prog.types[ty]?, v with
    | some { kind := .int bits signed, .. }, .int n => (⟨bits, signed⟩ : IntTy).fits n
    | some { kind := .bool, .. }, .bool _ => true
    | some { kind := .ptr .., .. }, .ptr a => a < 2 ^ 256
    | some { kind := .string _, .. }, .word w => w < 2 ^ 256
    | some { kind := .item, .. }, .item => true
    | some { kind := .capability _ target, .. }, .ref r => refHasType prog tys target r
    | some { kind := .tuple fields, .. }, .agg xs | some { kind := .closure fields, .. }, .agg xs =>
      fields.size == xs.size && (fields.zip xs).all fun (t, x) => hasType prog tys fuel t x
    | some { kind := .struct fields, .. }, .agg xs =>
      fields.size == xs.size && (fields.zip xs).all fun (f, x) => hasType prog tys fuel f.ty x
    | some { kind := .array elem len, .. }, .agg xs =>
      xs.size == len && xs.all (hasType prog tys fuel elem)
    | some { kind := .enum variants, .. }, .variant i xs =>
      match variants[i]? with
      | some variant => variant.fields.size == xs.size &&
          (variant.fields.zip xs).all fun (t, x) => hasType prog tys fuel t x
      | none => false
    | _, _ => false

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

/-- The provider root of a body that an effect argument for `provider` becomes. -/
def providerRoot? (body : Body) (provider : Nat) : Option RootInfo :=
  body.roots.find? fun root => match root.kind with
    | .provider binding => binding.provider == provider
    | _ => false

/-- The effect arguments of a call with the types of the callee's provider roots they become. -/
def effectTypes (prog : Program) (func : FuncId) (effects : Array (Nat × Ref)) :
    List (TypeId × Ref) :=
  match prog.funcs[func]? with
  | some { kind := .body _ _ _ _ body, .. } =>
    effects.toList.filterMap fun (provider, r) => (providerRoot? body provider).map (·.ty, r)
  | _ => []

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
def itemRefs (prog : Program) : Item → List (TypeId × Ref)
  | .walk r ty _ (.effect call) => (ty, r) :: effectTypes prog call.callee call.effects
  | .walk r ty _ _ => [(ty, r)]
  | .located _ _ _ (.effect call) | .got _ (.effect call _) =>
    effectTypes prog call.callee call.effects
  | .invoke _ func _ effects _ => effectTypes prog func effects
  | _ => []

/-- A work item that waits for a call's result. -/
def Item.waits : Item → Bool
  | .located .. | .got .. | .setWord .. | .dropped => true
  | _ => false

/-- The first shape fact of a frame that does not hold: its arrays as long as its body's, its
    block in range, a root not yet located only for a temporary or a capability representation,
    a packed element's codec result only for a packed element, and (when it is the innermost
    frame, `innermost`) no item waiting for a call at the head of its work. -/
def frameShapeViolation (innermost : Bool) (fr : Frame) : Option String :=
  if fr.env.size != fr.body.values.size then some s!"f{fr.func}: environment of the wrong size"
  else if fr.roots.size != fr.body.roots.size then some s!"f{fr.func}: roots of the wrong size"
  else if fr.flags.size != ((fr.body.drops.map (·.flags.size)).getD 0) then
    some s!"f{fr.func}: drop flags of the wrong size"
  else if fr.block ≥ fr.body.blocks.size then some s!"f{fr.func}: block {fr.block} out of range"
  else if !((fr.roots.zip fr.body.roots).all fun (r, info) =>
      r.isSome || info.kind matches .temporary _ | .capabilityRepresentation _) then
    some s!"f{fr.func}: a root that names no location"
  else if !(fr.work.all fun item => (match item with
      | .got (.entryLane ..) _ => true
      | .got _ _ => false
      | _ => true)) then some s!"f{fr.func}: a codec's result for no packed element"
  else if innermost && (fr.work.head?.map Item.waits).getD false then
    some s!"f{fr.func}: the innermost frame waits for a call"
  else none

mutual

/-- The first value of `fr` (or of a frame suspended in its sessions) that is not of its type:
    its defined values, its roots, its lane copies, and the values and references its work
    holds. -/
def frameViolation (prog : Program) (st : InterpState) : Frame → Option String
  | fr@{ sessions := ⟨sessions⟩, .. } =>
    let typed := hasType prog st.tys (typeFuel prog)
    let refTyped := refHasType prog st.tys
    let own := (fr.env.zip fr.body.values).zipIdx.findSome? fun ((v, info), i) =>
      match v with
      | some x =>
        if typed info.ty x then none
        else some s!"f{fr.func} v{i} = {repr x} is no value of type {info.ty}"
      | none => none
    let roots := (fr.roots.zip fr.body.roots).zipIdx.findSome? fun ((r, info), i) =>
      match r with
      | some r =>
        if refTyped info.ty r then none else some s!"f{fr.func}: root r{i} is {repr r}, no {info.ty}"
      | none => none
    let copies := (fr.borrows.map (·.2) ++ ((fr.pending.map (·.copies)).getD #[]) ++
        fr.sessions.flatMap (·.2.2) ++ workCopies fr.work).findSome? fun copy =>
      match st.tys[copy.cell]?, st.cells[copy.cell]? with
      | some ty, some (some _) =>
        if ty != copy.ty then
          some s!"f{fr.func}: lane copy {copy.cell} of a cell of {ty}, no {copy.ty}"
        else if refTyped copy.ty copy.loc then none
        else some s!"f{fr.func}: lane copy {copy.cell} of {repr copy.loc}, no {copy.ty}"
      | _, _ => some s!"f{fr.func}: lane copy {copy.cell} holds nothing"
    let work := fr.work.findSome? fun item =>
      (itemValues prog fr item).findSome? (fun (ty, x) =>
        if typed ty x then none else some s!"f{fr.func}: work item value {repr x} is no {ty}") <|>
      (itemRefs prog item).findSome? fun (ty, r) =>
        if refTyped ty r then none else some s!"f{fr.func}: work item reference {repr r} is no {ty}"
    own <|> roots <|> copies <|> work <|> sessionsViolation prog st sessions

/-- The first violation of the frames suspended in sessions, their shape included. -/
def sessionsViolation (prog : Program) (st : InterpState) :
    List (ValueId × Frame × Array LaneCopy) → Option String
  | [] => none
  | (_, suspended, _) :: rest =>
    frameShapeViolation false suspended <|> frameViolation prog st suspended <|>
      sessionsViolation prog st rest

end

/-- The first cell that does not hold nothing or a value of its type. -/
def cellViolation (prog : Program) (st : InterpState) : Option String :=
  if st.tys.size != st.cells.size then some "cells and their types out of step"
  else (st.cells.zip st.tys).zipIdx.findSome? fun ((v, ty), i) =>
    match v with
    | some x => if hasType prog st.tys (typeFuel prog) ty x then none
      else some s!"cell {i} holds {repr x}, no {ty}"
    | none => none

/-- The first ill-typed value of the machine, if there is one. -/
def Machine.violation (prog : Program) (st : InterpState) (m : Machine) : Option String :=
  (if m.frames.isEmpty then some "a machine with no frame" else none) <|>
  cellViolation prog st <|>
  -- Every frame but the innermost waits for the call it made.
  ((m.frames.drop 1).findSome? fun fr =>
    if fr.pending.isSome then none else some s!"f{fr.func}: a caller waiting for no call") <|>
  -- A caller waiting to define a value from a call waits for one of the value's type.
  ((m.frames.zip (m.frames.drop 1)).findSome? fun (callee, caller) =>
    match caller.pending with
    | some ⟨.define result, _⟩ =>
      match caller.body.values[result]?, prog.funcs[callee.func]? with
      | some info, some f =>
        let r := BodyCtx.funcResult f
        if info.ty == r || kind? prog r == some .never then none
        else some s!"f{caller.func}: v{result} waits for a call of another result type"
      | _, _ => some s!"f{caller.func}: v{result} waits for no function's result"
    | _ => none) <|>
  (m.frames.zipIdx.findSome? fun (fr, i) => frameShapeViolation (i == 0) fr) <|>
  m.frames.findSome? (frameViolation prog st)

mutual

/-- A frame's body, and every suspended frame's, is the body of its function. -/
def Frame.ofProgram (prog : Program) : Frame → Prop
  | fr@{ sessions := ⟨sessions⟩, .. } =>
    (∃ f owner projection dropImpl result, prog.funcs[fr.func]? = some f ∧
      f.kind = .body owner projection dropImpl result fr.body) ∧
    Frame.sessionsOfProgram prog sessions

/-- Every frame suspended in these sessions runs a body of the program. -/
def Frame.sessionsOfProgram (prog : Program) : List (ValueId × Frame × Array LaneCopy) → Prop
  | [] => True
  | (_, suspended, _) :: rest => Frame.ofProgram prog suspended ∧ Frame.sessionsOfProgram prog rest

end

/-- The typing invariant: no ill-typed value, and every frame runs a body of the program. -/
def Machine.Invariant (prog : Program) (st : InterpState) (m : Machine) : Prop :=
  m.violation prog st = none ∧ ∀ fr ∈ m.frames, Frame.ofProgram prog fr

end Fe.Sem
