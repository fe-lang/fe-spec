import Fe.IR.Verify

/-!
# A well-formedness checker

`Program.check` decides statically some of what the interpreter otherwise reports as
`malformed` when it reaches it:

* every index is in range: types (of values, roots, places, constants, type table entries),
  functions (callees, constant references, drop impls, entry locations, the entry plan),
  blocks, values, roots, fields and variants of the steps a path takes;
* each value has one definition, and the definition its `ValueInfo` records is where it is:
  an entry parameter, a block's parameter at its index, or the result of the define statement at
  its block and index;
* a successor passes as many arguments as its block has parameters; a call of a body passes as
  many arguments as the body's `paramCount`, a call of an intrinsic as many as its parameters;
* the entry plan's functions are bodies of the kind its semantics assume (`init`, recv arms),
  and the fields of arms' messages and of `init`'s arguments exist.

* every use of a value is defined on every path to it (`checkDefinedBeforeUse`).

* every `Drop` that can run has drop elaboration, and a body that cannot return reaches no
  `Return` (`checkExecutable`).

* the typing rules of `verify.rs` (`BodyCtx.typing`, `Fe/IR/Verify.lean`), and what the
  interpreter relies on beyond them (`checkTypeTable`, `BodyCtx.checkWellFormed`): integer
  widths, no type containing itself, constants of their types, drop elaborations in range,
  matches covering their enum, `Yield` only in projections, entry parameters as inputs, the
  arities of entry locations and codecs, and the entry plan's fields and effects.
-/

namespace Fe.IR

section

variable (prog : Program)

def checkTy (where_ : String) (ty : TypeId) : CheckM Unit :=
  checkThat (ty < prog.types.size) fun _ => s!"{where_}: no type {ty}"

def checkFunc (where_ : String) (f : FuncId) : CheckM Unit :=
  checkThat (f < prog.funcs.size) fun _ => s!"{where_}: no function {f}"

def checkTypeInfo (index : Nat) (info : TypeInfo) : CheckM Unit := do
  let w := s!"type {index} ({info.name})"
  match info.kind with
  | .capability _ target => checkTy prog w target
  | .ptr pointee _ => checkTy prog w pointee
  | .array elem _ => checkTy prog w elem
  | .tuple fields | .closure fields => fields.forM (checkTy prog w)
  | .struct fields => fields.forM (checkTy prog w ·.ty)
  | .enum variants => variants.forM fun v => v.fields.forM (checkTy prog w)
  | _ => pure ()
  if let some f := info.dropImpl then checkFunc prog w f

end

def checkBody (prog : Program) (name : String) (body : Body) : CheckM Unit := do
  let value := fun (v : ValueId) =>
    checkThat (v < body.values.size) fun _ => s!"{name}: no value v{v}"
  let root := fun (r : RootId) =>
    checkThat (r < body.roots.size) fun _ => s!"{name}: no root r{r}"
  let block := fun (b : BlockId) =>
    checkThat (b < body.blocks.size) fun _ => s!"{name}: no block {b}"
  let operand := fun (o : Operand) => value o.value
  let index : Index → CheckM Unit
    | .const _ => pure ()
    | .value v => value v
  let step : Step → CheckM Unit
    | .index i => index i
    | .entry k => value k
    | _ => pure ()
  let place := fun (p : Place) => do
    match p.base with
    | .root r => root r
    | .capabilityTarget c => value c
    | .deref ptr => value ptr
    p.path.forM step
    checkTy prog name p.ty
  let successor := fun (s : Successor) => do
    block s.block
    s.args.forM operand
    match body.blocks[s.block]? with
    | some target => checkThat (target.params.size == s.args.size) fun _ =>
        s!"{name}: block {s.block} takes {target.params.size} arguments, given {s.args.size}"
    | none => pure ()
  block body.entry
  body.values.forM fun info => checkTy prog name info.ty
  -- Each value is defined once, where its `ValueInfo` says.
  let mut defs : Array Nat := Array.replicate body.values.size 0
  for (info, v) in body.values.zipIdx do
    match info.definition with
    | .entryParam _ => defs := defs.modify v (· + 1)
    | .blockParam b i =>
      checkThat ((body.blocks[b]? >>= (·.params[i]?)) == some v) fun _ =>
        s!"{name}: v{v} is no parameter {i} of block {b}"
    | .statement b i =>
      let defines := match body.blocks[b]? >>= (·.statements[i]?) with
        | some { kind := .define result _, .. } => result == v
        | _ => false
      checkThat defines fun _ => s!"{name}: v{v} is defined by no statement {i} of block {b}"
  for b in body.blocks do
    for p in b.params do
      value p
      defs := defs.modify p (· + 1)
    for s in b.statements do
      if let .define result _ := s.kind then
        value result
        defs := defs.modify result (· + 1)
  for (n, v) in defs.zipIdx do
    checkThat (n == 1) fun _ => s!"{name}: v{v} has {n} definitions"
  body.roots.forM fun info => do
    checkTy prog name info.ty
    match info.kind with
    | .temporary v | .capabilityRepresentation v => value v
    | .provider binding =>
      checkTy prog name binding.ty
      if let .contractField f := binding.source then
        checkThat (f < prog.contract.fields.size) fun _ => s!"{name}: no contract field {f}"
    | _ => pure ()
  body.inputs.forM fun input => do
    match input.target with
    | .value v => value v
    | .root r => root r
    if let .param i _ _ := input.input then
      checkThat (i < body.paramCount) fun _ => s!"{name}: argument {i} of {body.paramCount}"
  for b in body.blocks do
    for s in b.statements do
      match s.kind with
      | .define _ expr =>
        match expr with
        | .forward o | .projectValue o _ | .unary _ o | .pointerCast o _ | .scalarCast o _
        | .arrayRepeat _ o | .getEnumTag o | .isEnumVariant o _ | .structuralRepack o _ =>
          operand o
        | .binary _ l r => do operand l; operand r
        | .load p _ | .borrow p _ _ | .makeView p _ => place p
        | .aggregateMake ty fs | .enumMake ty _ fs => do checkTy prog name ty; fs.forM operand
        | .const (.ref f ty _) => do checkFunc prog name f; checkTy prog name ty
        | .call _ callee args effects => do
          checkFunc prog name callee
          args.forM operand
          effects.forM (place ·.place)
          match prog.arity callee with
          | some n => checkThat (n == args.size) fun _ =>
              s!"{name}: f{callee} takes {n} arguments, given {args.size}"
          | none => pure ()
        | _ => pure ()
      | .store d v => do place d; operand v
      | .end a => value a
      | .checkIndex i ty => do index i; checkTy prog name ty
      | .drop target => do
        match target with
        | .value v => value v
        | .place p => place p
    match b.terminator with
    | .goto t => successor t
    | .branch c t e => do operand c; successor t; successor e
    | .matchEnum v ty cases d => do
      operand v; checkTy prog name ty
      cases.forM (successor ·.target)
      if let some d := d then successor d
    | .return (some v) => operand v
    | .yield v r => do operand v; successor r
    | _ => pure ()
  body.entries.forM fun e => do
    checkTy prog name e.collection; checkTy prog name e.entryTy; checkFunc prog name e.locate
    if let some c := e.codec then
      checkFunc prog name c.get; checkFunc prog name c.set

/-- The values an operation of a block uses: its expression's or statement's operands, place
    bases (a temporary's value and a capability representation's carrier among them,
    `NormalizedBody::place_values`) and path indices. -/
def statementUses (roots : Array RootInfo) (s : Statement) : List ValueId :=
  let index : Index → List ValueId
    | .const _ => []
    | .value v => [v]
  let step : Step → List ValueId
    | .index i => index i
    | .entry k => [k]
    | _ => []
  let place := fun (p : Place) =>
    (match p.base with
      | .root r => match roots[r]?.map (·.kind) with
        | some (RootKind.temporary v) | some (RootKind.capabilityRepresentation v) => [v]
        | _ => []
      | .capabilityTarget c => [c]
      | .deref ptr => [ptr]) ++ p.path.toList.flatMap step
  match s.kind with
  | .define _ expr =>
    match expr with
    | .forward o | .unary _ o | .pointerCast o _ | .scalarCast o _
    | .arrayRepeat _ o | .getEnumTag o | .isEnumVariant o _ | .structuralRepack o _ => [o.value]
    | .projectValue o path => o.value :: path.toList.flatMap step
    | .binary _ l r => [l.value, r.value]
    | .load p _ | .borrow p _ _ | .makeView p _ => place p
    | .aggregateMake _ fs | .enumMake _ _ fs => fs.toList.map (·.value)
    | .call _ _ args effects =>
      args.toList.map (·.value) ++ effects.toList.flatMap (place ·.place)
    | _ => []
  | .store d v => v.value :: place d
  | .end a => [a]
  | .checkIndex i _ => index i
  | .drop (.value v) => [v]
  | .drop (.place p) => place p

def terminatorUses : Terminator → List ValueId
  | .goto t => t.args.toList.map (·.value)
  | .branch c t e => c.value :: (t.args ++ e.args).toList.map (·.value)
  | .matchEnum v _ cases d =>
    v.value :: (cases.toList.flatMap (·.target.args.toList) ++
      (d.map (·.args.toList)).getD []).map (·.value)
  | .return (some v) => [v.value]
  | .yield v r => v.value :: r.args.toList.map (·.value)
  | _ => []

def successors : Terminator → List BlockId
  | .goto t => [t.block]
  | .branch _ t e => [t.block, e.block]
  | .matchEnum _ _ cases d => cases.toList.map (·.target.block) ++ (d.map (·.block)).toList
  | .yield _ r => [r.block]
  | _ => []

/-- Every use of a value is defined on every path to it: a forward dataflow of the values
    defined at each block's start (entry parameters at the entry block; the intersection over
    predecessors elsewhere, a block's parameters added), iterated to its fixed point.  Uses that
    reach no block are not checked.  It is what the no-`malformed` theorem needs of
    `Frame.value`: a value read is defined in the frame's environment. -/
def checkDefinedBeforeUse (name : String) (body : Body) : CheckM Unit := do
  let n := body.values.size
  let entryDefs := (List.range n).filter fun v =>
    match body.values[v]? with
    | some { definition := .entryParam _, .. } => true
    | _ => false
  -- `enter` binds no parameters of the entry block, so it takes none (`verify.rs` would allow
  -- them; the normalizer makes none).
  checkThat (body.blocks[body.entry]?.all (·.params.isEmpty)) fun _ =>
    s!"{name}: the entry block takes parameters"
  -- `ins[b]`: the values defined on every path to `b`'s start (none for an unreached block).
  let mut ins : Array (Option (List ValueId)) := Array.replicate body.blocks.size none
  ins := ins.set! body.entry (some entryDefs)
  -- Rounds of a monotone dataflow: each block's set starts unset, is set once and then only
  -- shrinks, so a fixed point comes within a bounded number of rounds (`blocks.size + 2`
  -- suffices: a path witnessing a missing definition can be taken simple). The result is
  -- checked to be a fixed point, so the bound is never trusted (a `for` over a range, unlike
  -- `while`, is total).
  let mut changed := true
  for _ in [0:body.blocks.size + 2] do
    if changed then
      changed := false
      for (b, i) in body.blocks.zipIdx do
        let some start := ins[i]! | continue
        let defined := start ++ b.params.toList ++ b.statements.toList.filterMap fun s =>
          match s.kind with
          | .define r _ => some r
          | _ => none
        for succ in successors b.terminator do
          let params := (body.blocks[succ]?.map (·.params.toList)).getD []
          let incoming := defined ++ params
          let next := match ins[succ]? with
            | some (some old) => old.filter (incoming.contains ·)
            | _ => incoming.eraseDups
          if ins[succ]? != some (some next) then
            ins := ins.set! succ (some next)
            changed := true
  checkThat (!changed) fun _ => s!"{name}: the definedness dataflow did not settle"
  for (b, i) in body.blocks.zipIdx do
    let some start := ins[i]! | continue
    let mut defined := start ++ b.params.toList
    for s in b.statements do
      for v in statementUses body.roots s do
        checkThat (defined.contains v) fun _ => s!"{name}: v{v} used in block {i} before it is defined"
      if let .define r _ := s.kind then defined := r :: defined
    for v in terminatorUses b.terminator do
      checkThat (defined.contains v) fun _ => s!"{name}: v{v} used in block {i} before it is defined"

/-- The statement at which block `b` calls a callee that cannot return (`divergence` of the
    access analysis, `check.rs`): its later statements and terminator never run. -/
def divergence (prog : Program) (b : Block) : Option Nat :=
  b.statements.findIdx? fun s => match s.kind with
    | .define _ (.call _ callee _ _) => prog.funcs[callee]?.map (·.mayReturn) == some false
    | _ => false

/-- The blocks that can run: those reached from the entry along successors of blocks that do not
    diverge (`executable_flow`, `control.rs`). -/
def reachedBlocks (prog : Program) (body : Body) : Array Bool := Id.run do
  let mut reached := (Array.replicate body.blocks.size false).set! body.entry true
  let mut stack := [body.entry]
  for _ in [0:body.blocks.size] do
    let mut next := []
    for b in stack do
      let some block := body.blocks[b]? | continue
      if (divergence prog block).isSome then continue
      for succ in successors block.terminator do
        if !reached[succ]! then
          reached := reached.set! succ true
          next := succ :: next
    stack := next
  reached

/-- What the drop elaboration and `mayReturn` promise of the blocks that can run.  The
    elaboration (`drop_elaboration`, `check.rs`) covers the statements of reached blocks up to a
    diverging call, so every `Drop` among them has its parts; a body whose `mayReturn` is false
    reaches no `Return` or `Yield` (`semantic_may_return`, `control.rs`).  `mayReturn` of an
    intrinsic is taken as given. -/
def checkExecutable (prog : Program) (f : Func) (body : Body) : CheckM Unit := do
  let reached := reachedBlocks prog body
  for (b, i) in body.blocks.zipIdx do
    unless reached[i]! do continue
    let cut := divergence prog b
    for (s, j) in b.statements.zipIdx do
      if cut.all (j ≤ ·) && s.kind matches .drop _ then
        checkThat (body.drops.any (·.drops.any (·.statement == s.id))) fun _ =>
          s!"{f.name}: the drop at statement {s.id} of block {i} has no drop elaboration"
    if cut.isNone && !f.mayReturn && b.terminator matches .return _ | .yield .. then
      throw s!"{f.name}: block {i} returns from a body that cannot return"

/-- Whether function `f` is a body of owner `owner`. -/
def Program.isBody (prog : Program) (f : FuncId) (owner : Owner) : Bool :=
  match prog.funcs[f]? with
  | some { kind := .body o .., .. } => o == owner
  | _ => false

/-- Check the program (see the module's documentation for what it checks). -/
def Program.check (prog : Program) : CheckM Unit := do
  for (info, i) in prog.types.zipIdx do
    checkTypeInfo prog i info
  checkTypeTable prog
  for f in prog.funcs do
    match f.kind with
    | .intrinsic _ params result tyArgs => do
      params.forM (checkTy prog f.name); checkTy prog f.name result
      tyArgs.forM (checkTy prog f.name)
    | .body _ _ _ result body => do
      checkTy prog f.name result
      checkBody prog f.name body
      checkDefinedBeforeUse f.name body
      checkExecutable prog f body
      (BodyCtx.mk prog f.name f body).typing
      (BodyCtx.mk prog f.name f body).checkWellFormed
  let c := prog.contract
  c.fields.forM fun field => checkTy prog s!"field {field.name}" field.ty
  checkThat (prog.isBody c.init.func .init) fun _ => "the entry plan's init is no init body"
  checkTy prog "init" c.init.argsTy
  -- The decoded arguments' fields an entry passes exist (`armEntry`, `initEntry`), as do the
  -- contract fields of its effects, which come from contract fields or the root provider.
  let fieldCount := fun (ty : TypeId) => (productFields prog ty).map (·.size)
  let entryEffects := fun (w : String) (effects : Array EntryEffect) => effects.forM fun e => do
    checkTy prog w e.ty
    match e.source with
    | .contractField f => checkThat (f < c.fields.size) fun _ => s!"{w}: no contract field {f}"
    | .rootProvider => pure ()
    | .usesParam _ => throw s!"{w}: an entry effect from a uses parameter"
  checkThat (prog.arity c.init.func == some c.init.argFields.size) fun _ =>
    s!"init takes other than {c.init.argFields.size} arguments"
  checkThat (c.init.argFields.all fun f => (fieldCount c.init.argsTy).any (f < ·)) fun _ =>
    "init: an argument field its arguments' type lacks"
  entryEffects "init" c.init.effects
  if let some d := c.init.decode then
    checkFunc prog "init" d.decoderNew; checkFunc prog "init" d.decodePayload
    checkTy prog "init" d.spanTy
  if let some ty := c.runtime.rootProvider then checkTy prog "runtime" ty
  for arm in c.runtime.arms do
    checkThat (prog.isBody arm.func .recv) fun _ => s!"{arm.name} is no recv arm body"
    checkTy prog arm.name arm.argsTy
    if let some d := arm.decode then checkFunc prog arm.name d
    if let some r := arm.returnValue then checkFunc prog arm.name r
    if let some n := prog.arity arm.func then
      checkThat (n == arm.argFields.size) fun _ =>
        s!"{arm.name} takes {n} arguments, its message gives {arm.argFields.size}"
    checkThat (arm.argFields.all fun f => (fieldCount arm.argsTy).any (f < ·)) fun _ =>
      s!"{arm.name}: an argument field its message lacks"
    if let some ty := arm.retTy then checkTy prog arm.name ty
    entryEffects arm.name arm.effects

end Fe.IR
