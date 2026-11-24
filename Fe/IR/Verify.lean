import Fe.IR.Program

/-!
# The typing rules of normalized bodies

`checkTyping` checks a body against the rules of the compiler's verifier of normalized bodies
(`crates/hir/src/analysis/semantic/normalized/verify.rs`), rule by rule, each citing the
function it follows; type identity is the type table's (the exporter gives each normalized type
one entry).  `checkWellFormed` adds what the interpreter relies on beyond them: constants of
their types, drop elaborations in range, matches that cover their enum, `Yield` only in
projections, and the entry facts' arities.
-/

namespace Fe.IR

abbrev CheckM := Except String

def checkThat (ok : Bool) (what : Unit → String) : CheckM Unit :=
  if ok then pure () else throw (what ())

section
variable (prog : Program) (name : String)

def kindOf (ty : TypeId) : CheckM TyKind :=
  match prog.types[ty]? with
  | some info => pure info.kind
  | none => throw s!"{name}: no type {ty}"

def kind? (ty : TypeId) : Option TyKind := prog.types[ty]?.map (·.kind)

def tyName (ty : TypeId) : String := ((prog.types[ty]?).map (·.name)).getD s!"type {ty}"

/-- The target of a capability type, or the type itself (`capability_target_ty`). -/
def capTarget (ty : TypeId) : TypeId :=
  match prog.types[ty]? with
  | some { kind := .capability _ target, .. } => target
  | _ => ty

def isBool (ty : TypeId) : Bool := kind? prog ty == some .bool
def isInt (ty : TypeId) : Bool := (kind? prog ty matches some (.int ..))
def isString (ty : TypeId) : Bool := (kind? prog ty matches some (.string _))
def isUnit (ty : TypeId) : Bool := kind? prog ty == some (.tuple #[])

/-- The fields of a product type. -/
def productFields (ty : TypeId) : Option (Array TypeId) :=
  match kind? prog ty with
  | some (.tuple fields) | some (.closure fields) => some fields
  | some (.struct fields) => some (fields.map (·.ty))
  | _ => none

/-- Whether a type holds a capability anywhere in its value (`contains_capability`). -/
def hasCapability : Nat → TypeId → Bool
  | 0, _ => true
  | fuel + 1, ty =>
    match kind? prog ty with
    | some (.capability ..) => true
    | some (.array elem _) => hasCapability fuel elem
    | some (.tuple fs) | some (.closure fs) => fs.any (hasCapability fuel)
    | some (.struct fs) => fs.any (hasCapability fuel ·.ty)
    | some (.enum vs) => vs.any (·.fields.any (hasCapability fuel))
    | _ => false

/-- A scalar: an integer, `bool` or `String<N>`, under one-field products (`ty_has_scalar_repr`),
    with no capability (`verify_scalar_ty`, `verify_scalar_result`). -/
def isScalar : Nat → TypeId → Bool
  | 0, _ => false
  | fuel + 1, ty =>
    match (productFields prog ty).map (·.toList) with
    | some [field] => isScalar fuel field
    | some _ => false
    | none => isInt prog ty || isBool prog ty || isString prog ty

end

/-- What a body's rules look up. -/
structure BodyCtx where
  prog : Program
  name : String
  func : Func
  body : Body

namespace BodyCtx
variable (c : BodyCtx)

def fuel : Nat := c.prog.types.size + 1

def valueTy (v : ValueId) : CheckM TypeId :=
  match c.body.values[v]? with
  | some info => pure info.ty
  | none => throw s!"{c.name}: no value v{v}"

def operandTy (o : Operand) : CheckM TypeId := c.valueTy o.value

def fail {α : Type} (what : String) : CheckM α := throw s!"{c.name}: {what}"

/-- The type one step of a path reaches (`project_path_ty_indexing`). -/
def stepTy (ty : TypeId) : Step → CheckM TypeId
  | .field i => do
    match productFields c.prog ty with
    | some fields => match fields[i]? with
      | some f => pure f
      | none => c.fail s!"no field {i} of {tyName c.prog ty}"
    | none => c.fail s!"field {i} of {tyName c.prog ty}, which is no product"
  | .variantField v i => do
    let .enum variants ← kindOf c.prog c.name ty | c.fail s!"variant field of {tyName c.prog ty}"
    match variants[v]? >>= (·.fields[i]?) with
    | some f => pure f
    | none => c.fail s!"no field {i} of variant {v} of {tyName c.prog ty}"
  | .index index => do
    let .array elem len ← kindOf c.prog c.name ty | c.fail s!"index of {tyName c.prog ty}"
    match index with
    | .const i => checkThat (i < len) fun _ => s!"{c.name}: index {i} of {tyName c.prog ty}"
    | .value v => do
      let ity ← c.valueTy v
      checkThat (kind? c.prog ity == some (.int c.prog.target.usizeBits false)) fun _ =>
        s!"{c.name}: index v{v} is no usize"
    pure elem
  | .entry key => do
    let some entry := c.body.entries.find? (·.collection == ty)
      | c.fail s!"entry of {tyName c.prog ty}, which has no entry location"
    checkThat ((← c.valueTy key) == entry.keyTy) fun _ => s!"{c.name}: key v{key} of {tyName c.prog ty}"
    pure entry.entryTy

def pathTy (ty : TypeId) (path : List Step) : CheckM TypeId := path.foldlM c.stepTy ty

/-- The type of a place's base (`NormalizedBody::place_base_ty`). -/
def baseTy : PlaceBase → CheckM TypeId
  | .root r => match c.body.roots[r]? with
    | some info => pure info.ty
    | none => c.fail s!"no root r{r}"
  | .capabilityTarget carrier => do
    let .capability _ target ← kindOf c.prog c.name (← c.valueTy carrier)
      | c.fail s!"capability target of v{carrier}, which is no capability"
    pure target
  | .deref pointer => do
    let .ptr pointee _ ← kindOf c.prog c.name (← c.valueTy pointer)
      | c.fail s!"deref of v{pointer}, which is no pointer"
    pure pointee

/-- `verify_place`: the path from the base reaches the place's type. -/
def place (p : Place) : CheckM Unit := do
  let ty ← c.pathTy (← c.baseTy p.base) p.path.toList
  checkThat (ty == p.ty) fun _ =>
    s!"{c.name}: a place of type {tyName c.prog p.ty} whose path reaches {tyName c.prog ty}"

/-- `value_has_mutable_view_origin`: a mutable view, or a value forwarded, projected or loaded
    from one. -/
def mutableViewOrigin : Nat → ValueId → Bool
  | 0, _ => false
  | fuel + 1, v =>
    match c.body.values[v]? with
    | none => false
    | some info =>
      (info.mutable && (kind? c.prog info.ty matches some (.capability .view _))) ||
      match info.definition with
      | .statement b i =>
        match c.body.blocks[b]? >>= (·.statements[i]?) with
        | some { kind := .define _ expr, .. } =>
          match expr with
          | .forward src | .structuralRepack src _ | .projectValue src _ => mutableViewOrigin fuel src.value
          | .load p _ | .borrow p _ _ | .makeView p _ =>
            match p.base with
            | .capabilityTarget carrier => mutableViewOrigin fuel carrier
            | _ => false
          | _ => false
        | _ => false
      | _ => false

/-- `verify_mutation`: a place written or borrowed `mut` is a mutable root (or, for an
    initializing store, a local slot itself), the target of a `mut` capability or of a mutable
    view (`carrier_has_mutable_view_authority`), or memory behind a pointer. -/
def mutation (p : Place) (allowInit : Bool) : CheckM Unit := do
  let ok ← match p.base with
    | .root r => do
      let some root := c.body.roots[r]? | c.fail s!"no root r{r}"
      pure (root.mutable || allowInit && p.path.isEmpty && root.kind matches .localSlot _)
    | .capabilityTarget carrier => do
      let ty ← c.valueTy carrier
      let mutCap := (kind? c.prog ty matches some (.capability .mut _))
      let viewAuthority := (c.body.values[carrier]?.map (·.mutable)).getD false &&
        c.mutableViewOrigin (c.body.values.size + 1) carrier
      pure (mutCap || viewAuthority)
    -- `verify.rs` admits every `Deref`; calldata and code are read-only (the interpreter's
    -- `storeRef` has no store into them), so a pointer into either is not mutated.
    | .deref ptr => do
      match kind? c.prog (← c.valueTy ptr) with
      | some (.ptr _ space) => pure (space != .calldata && space != .code)
      | _ => pure true
  checkThat ok fun _ => s!"{c.name}: a mutation of an immutable place {repr p.base}"

/-- `verify_successor`: as many arguments as the block has parameters, each of its type. -/
def successor (s : Successor) : CheckM Unit := do
  let some block := c.body.blocks[s.block]? | c.fail s!"no block {s.block}"
  checkThat (block.params.size == s.args.size) fun _ =>
    s!"{c.name}: block {s.block} takes {block.params.size} arguments, given {s.args.size}"
  for (param, arg) in block.params.zip s.args do
    checkThat ((← c.valueTy param) == (← c.operandTy arg)) fun _ =>
      s!"{c.name}: an argument of block {s.block} of another type than its parameter"

/-- `common::layout::enum_tag_bits` (`Fe.Sem.enumTagBits`). -/
def tagBits (count : Nat) : Nat :=
  let max := count - 1
  if max < 2 ^ 8 then 8 else if max < 2 ^ 16 then 16 else if max < 2 ^ 32 then 32 else 64

/-- The type of a constant (`sem_const_ty`). -/
def constTy : ConstValue → Option TypeId
  | .unit => none
  | .bool ty _ | .int ty _ | .bytes ty _ | .tuple ty _ | .struct ty _ | .array ty _
  | .enum ty _ _ => some ty

/-- `type_is_boundary_compatible`: equal, or a view (or a capability of a `Copy` target) of a
    compatible type where a value is expected, or capabilities of one kind of compatible types. -/
def boundaryCompatible : Nat → TypeId → TypeId → Bool
  | 0, _, _ => false
  | fuel + 1, actual, expected =>
    actual == expected ||
    match kind? c.prog actual, kind? c.prog expected with
    | some (.capability _ a), some (.capability _ e) =>
      (kind? c.prog actual).bind (fun | .capability k _ => some k | _ => none) ==
        (kind? c.prog expected).bind (fun | .capability k _ => some k | _ => none) &&
      boundaryCompatible fuel a e
    | some (.capability _ a), _ => boundaryCompatible fuel a expected
    | _, _ => false

/-- Whether every value of `a` is a value of `b` of the same layout: the types are equal, or of
    one shape with parts of the same shape (`structural_repack_mapping`: the types a
    `StructuralRepack` relates differ only in type arguments that do not change their values,
    such as zero-sized markers). -/
def sameShape : Nat → TypeId → TypeId → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    let all := fun (xs ys : Array TypeId) =>
      xs.size == ys.size && (xs.zip ys).all fun (x, y) => sameShape fuel x y
    a == b ||
    match kind? c.prog a, kind? c.prog b with
    | some (.int x s), some (.int y t) => x == y && s == t
    | some .bool, some .bool | some .item, some .item => true
    | some (.string n), some (.string m) => n == m
    | some (.ptr _ s), some (.ptr _ t) => s == t
    | some (.array e n), some (.array f m) => n == m && sameShape fuel e f
    | some (.tuple xs), some (.tuple ys) | some (.closure xs), some (.closure ys) => all xs ys
    | some (.struct xs), some (.struct ys) => all (xs.map (·.ty)) (ys.map (·.ty))
    | some (.enum xs), some (.enum ys) =>
      xs.size == ys.size && (xs.zip ys).all fun (x, y) => all x.fields y.fields
    -- An access reaches a place of one type: references are typed by the type of what they reach.
    | some (.capability k x), some (.capability l y) => k == l && x == y
    | _, _ => false

/-- `call_arg_type_is_compatible`: a capability of at least the expected rank of the same target,
    a value of the target of an expected capability (materialized at run time), or the expected
    type. -/
def callArgCompatible (actual expected : TypeId) : Bool :=
  let rank : CapabilityKind → Nat
    | .view => 0
    | .ref => 1
    | .mut => 2
  match kind? c.prog actual, kind? c.prog expected with
  | some (.capability ak at_), some (.capability ek et) => rank ak ≥ rank ek && at_ == et
  | _, some (.capability _ et) => actual == et
  | _, _ => actual == expected

/-- The parameter types of a callee: an intrinsic's, or the types of a body's parameter inputs
    in order (`input_bindings`); `none` for a parameter the body does not bind (`_`), which has no
    input and whose type the IR does not give. -/
def paramTys (callee : Func) : Array (Option TypeId) :=
  match callee.kind with
  | .intrinsic _ params _ _ => params.map some
  | .body _ _ _ _ body =>
    let params := body.inputs.filterMap fun input => match input.input with
      | .param i _ _ => some (i, match input.target with
        | .value v => (body.values[v]?.map (·.ty)).getD 0
        | .root r => (body.roots[r]?.map (·.ty)).getD 0)
      | .effect _ => none
    (List.range body.paramCount).toArray.map fun i => (params.find? (·.1 == i)).map (·.2)

def funcResult (callee : Func) : TypeId :=
  match callee.kind with
  | .intrinsic _ _ result _ | .body _ _ _ result _ => result

/-- `verify_expr`. -/
def expr (result : ValueId) (e : Expr) : CheckM Unit := do
  let resultTy ← c.valueTy result
  let scalarOperand := fun (o : Operand) => do
    let ty ← c.operandTy o
    checkThat (!hasCapability c.prog c.fuel ty && isScalar c.prog c.fuel ty) fun _ =>
      s!"{c.name}: operand v{o.value} is no scalar"
  let scalarResult := checkThat (!hasCapability c.prog c.fuel resultTy && isScalar c.prog c.fuel resultTy)
    fun _ => s!"{c.name}: v{result} is no scalar"
  let typed := fun (ok : Bool) => checkThat ok fun _ => s!"{c.name}: v{result} := {repr e} is ill-typed"
  match e with
  | .forward src => typed ((← c.operandTy src) == resultTy)
  | .projectValue v path => typed ((← c.pathTy (← c.operandTy v) path.toList) == resultTy)
  | .load p _ => do c.place p; typed (p.ty == resultTy)
  | .borrow p kind _ => do
    c.place p
    let expected : CapabilityKind := match kind with
      | .mut => .mut
      | .ref => .ref
    typed (kind? c.prog resultTy == some (.capability expected p.ty))
    if kind matches .mut then c.mutation p false
  | .makeView p _ => do
    c.place p
    typed (kind? c.prog resultTy == some (.capability .view p.ty))
  | .unary op v => do
    scalarOperand v; scalarResult
    let ty ← c.operandTy v
    typed (match op with
      | .neg _ => ty == resultTy && (kind? c.prog ty matches some (.int _ true))
      | .bitNot => ty == resultTy && isInt c.prog ty
      | .not => isBool c.prog ty && isBool c.prog resultTy)
  | .binary op l r => do
    scalarOperand l; scalarOperand r; scalarResult
    let lt ← c.operandTy l
    let rt ← c.operandTy r
    typed (match op with
      | .comp _ => lt == rt && isBool c.prog resultTy &&
          (isInt c.prog lt || isBool c.prog lt || isString c.prog lt)
      | op => lt == rt && lt == resultTy && (isInt c.prog lt ||
          isBool c.prog lt && (op matches .bitAnd | .bitOr | .bitXor)))
  | .pointerCast v to => do
    let from_ ← c.operandTy v
    let valid := match kind? c.prog from_, kind? c.prog to with
      | some (.ptr _ fs), some (.ptr _ ts) => fs == ts
      | some (.ptr ..), _ => isInt c.prog to
      | _, some (.ptr ..) => isInt c.prog from_
      | _, _ => false
    typed (valid && to == resultTy)
  | .scalarCast v to => do scalarOperand v; typed (to == resultTy); scalarResult
  | .const k => do
    let valueTy := match k with
      | .value v | .description v | .evidence v => constTy v
      | .ref _ ty _ => some ty
      | .invalid => none
    let isMut := fun (ty : TypeId) => (kind? c.prog ty matches some (.capability .mut _))
    typed (!isMut resultTy && valueTy.all (!isMut ·))
    -- No constant of a type with a capability, but a `DynString` literal's allocation
    -- (`verify.rs` 239-246, `is_literal_allocation`).
    let literalAllocation := match k with
      | .value (.bytes ty _) => ty == resultTy && ((c.prog.types[ty]?.map (·.dynString)).getD false)
      | _ => false
    typed (!hasCapability c.prog c.fuel resultTy || literalAllocation)
    -- `evalExpr` evaluates these constants and no others.
    typed (k matches .value _ | .description _ | .evidence _ | .ref _ _ (some _))
    if let some ty := valueTy then
      typed (c.boundaryCompatible c.fuel (capTarget c.prog ty) (capTarget c.prog resultTy) ||
        -- `unit` and its tuple: `sem_const_ty` of `()` is the unit type.
        isUnit c.prog ty && isUnit c.prog resultTy)
    -- The unit constant is of the unit type (review 5 C2.2).
    if k matches .value .unit | .description .unit | .evidence .unit then
      typed (isUnit c.prog resultTy)
  | .getEnumTag v => do
    let .enum variants ← kindOf c.prog c.name (capTarget c.prog (← c.operandTy v)) | typed false
    -- `enum_tag_ty`: the unsigned integer of `enum_tag_bits` of the variant count.
    typed (kind? c.prog resultTy == some (.int (tagBits variants.size) false))
  | .isEnumVariant v variant => do
    let .enum variants ← kindOf c.prog c.name (capTarget c.prog (← c.operandTy v)) | typed false
    typed (isBool c.prog resultTy && variant < variants.size)
  | .codeRegionOffset _ | .codeRegionLen _ => typed (kind? c.prog resultTy == some (.int 256 false))
  | .codeRegionRef _ => typed (!hasCapability c.prog c.fuel resultTy)
  | .call _ calleeId args effectArgs => do
    let some callee := c.prog.funcs[calleeId]? | c.fail s!"no function f{calleeId}"
    let params := paramTys callee
    checkThat (params.size == args.size) fun _ =>
      s!"{c.name}: {callee.name} takes {params.size} arguments, given {args.size}"
    for (arg, param?) in args.zip params do
      let argTy ← c.operandTy arg
      let some param := param? | continue
      checkThat (c.callArgCompatible argTy param) fun _ =>
        s!"{c.name}: argument v{arg.value} of {callee.name} of type {tyName c.prog argTy} for {tyName c.prog param}"
    -- Effect arguments, in the callee's binding order, one for each effect it requires
    -- (`call_effect_requirements`), of its mutability.
    let required := match callee.kind with
      | .body _ _ _ _ body => body.requirements
      | .intrinsic .. => #[]
    checkThat ((effectArgs.map (·.bindingIdx)).toList.Pairwise (· < ·)) fun _ =>
      s!"{c.name}: effect arguments out of order"
    for arg in effectArgs do
      let some requirement := required.find? (·.binding == arg.bindingIdx)
        | c.fail s!"{callee.name} requires no effect {arg.bindingIdx}"
      checkThat (requirement.mutable == arg.requiredMut) fun _ =>
        s!"{c.name}: effect {arg.bindingIdx} of {callee.name} of another mutability"
      c.place arg.place
      if arg.requiredMut then c.mutation arg.place false
    checkThat (effectArgs.size == required.size) fun _ =>
      s!"{c.name}: {callee.name} requires {required.size} effects, given {effectArgs.size}"
    let expected := funcResult callee
    -- The result is of the callee's result type: `Return` defines the caller's value with the
    -- callee's value as it is (no coercion at return).
    typed (kind? c.prog expected == some .never || resultTy == expected)
  -- `verify_repack` checks the mapping against the types' leaves; the interpreter forwards the
  -- value (as MIR does), which needs the types to be of one shape.
  | .structuralRepack v _ => typed (c.sameShape c.fuel (← c.operandTy v) resultTy)
  | .arrayRepeat ty v => do
    let .array elem _ ← kindOf c.prog c.name ty | typed false
    typed (ty == resultTy && elem == (← c.operandTy v))
  | .aggregateMake ty fields => do
    let tys ← fields.mapM c.operandTy
    let ok := match kind? c.prog ty with
      | some (.array elem len) => len == fields.size && tys.all (· == elem)
      | _ => productFields c.prog ty == some tys
    typed (ty == resultTy && ok)
  | .enumMake ty variant fields => do
    let .enum variants ← kindOf c.prog c.name ty | typed false
    let some info := variants[variant]? | typed false
    typed (ty == resultTy && info.fields == (← fields.mapM c.operandTy))

/-- `verify_terminator`. -/
def terminator : Terminator → CheckM Unit
  | .goto t => c.successor t
  | .branch cond t e => do
    checkThat (isBool c.prog (← c.operandTy cond)) fun _ => s!"{c.name}: branch on no bool"
    c.successor t; c.successor e
  | .matchEnum v enumTy cases default => do
    let .enum variants ← kindOf c.prog c.name enumTy | c.fail "match on no enum type"
    checkThat (capTarget c.prog (← c.operandTy v) == enumTy) fun _ =>
      s!"{c.name}: a match of v{v.value} as {tyName c.prog enumTy}"
    let seen := cases.map (·.variant)
    checkThat (seen.toList.Nodup && seen.all (· < variants.size)) fun _ =>
      s!"{c.name}: match cases repeated or out of range"
    cases.forM (c.successor ·.target)
    if let some d := default then c.successor d
  | .return (some v) => do
    checkThat ((← c.operandTy v) == funcResult c.func) fun _ =>
      s!"{c.name}: returns v{v.value} of another type than its result"
  | .yield v resume => do
    checkThat ((← c.operandTy v) == funcResult c.func) fun _ =>
      s!"{c.name}: yields v{v.value} of another type than its result"
    c.successor resume
  | .return none =>
    -- A projection's slide completes without a value.
    let projection := c.func.kind matches .body _ true _ _ _
    checkThat (projection || isUnit c.prog (funcResult c.func)) fun _ =>
      s!"{c.name}: returns no value from a body of a result"
  | .fail _ | .unreachable => pure ()

/-- `verify_normalized_body`, but for dominance (`checkDefinedBeforeUse` checks the weaker
    property the interpreter needs). -/
def typing : CheckM Unit := do
  -- Statement ids are distinct and below the number of statements.
  let ids := c.body.blocks.toList.flatMap (·.statements.toList.map (·.id))
  checkThat (ids.Nodup && ids.all (· < ids.length)) fun _ => s!"{c.name}: statement ids"
  -- Entry parameters are distinct.
  let params := c.body.values.toList.filterMap fun info => match info.definition with
    | .entryParam p => some p
    | _ => none
  checkThat params.Nodup fun _ => s!"{c.name}: an entry parameter defined twice"
  -- A temporary is of its value's type; a capability representation of its carrier's.
  for (root, r) in c.body.roots.zipIdx do
    match root.kind with
    | .temporary v => checkThat ((← c.valueTy v) == root.ty) fun _ => s!"{c.name}: root r{r}"
    | .capabilityRepresentation v =>
      checkThat ((← c.valueTy v) == root.ty &&
          (kind? c.prog root.ty matches some (.capability ..))) fun _ =>
        s!"{c.name}: root r{r}"
    | _ => pure ()
  for block in c.body.blocks do
    for s in block.statements do
      match s.kind with
      | .define result e => c.expr result e
      | .store d v => do
        c.place d
        checkThat ((← c.operandTy v) == d.ty) fun _ => s!"{c.name}: a store of v{v.value} into a place of another type"
        c.mutation d true
      | .end a => discard (c.valueTy a)
      | .drop (.value v) => discard (c.valueTy v)
      | .drop (.place p) => c.place p
      | .checkIndex index array => discard (c.stepTy array (.index index))
    c.terminator block.terminator

end BodyCtx
/-- The arguments a call of function `f` passes. -/
def Program.arity (prog : Program) (f : FuncId) : Option Nat :=
  match prog.funcs[f]? with
  | some { kind := .body _ _ _ _ body, .. } => some body.paramCount
  | some { kind := .intrinsic _ params _ _, .. } => some params.size
  | none => none

/-! ## What the interpreter relies on beyond `verify.rs`

Each rule rules out a `malformed` the interpreter would otherwise reach. -/

section
variable (prog : Program)

/-- The types a value of `ty` holds in place (not behind a pointer or capability). -/
def containedTys (ty : TypeId) : Array TypeId :=
  match kind? prog ty with
  | some (.array elem _) => #[elem]
  | some (.tuple fs) | some (.closure fs) => fs
  | some (.struct fs) => fs.map (·.ty)
  | some (.enum vs) => vs.flatMap (·.fields)
  | _ => #[]

/-- The type table: integer widths the EVM's are (`IntTy` needs a bit), and no type contains
    itself (the codecs recurse over types with fuel `types.size + 1`). -/
def checkTypeTable : CheckM Unit := do
  for (info, i) in prog.types.zipIdx do
    if let .int bits _ := info.kind then
      checkThat ([8, 16, 32, 64, 128, 256].contains bits) fun _ =>
        s!"type {i} ({info.name}): an integer of {bits} bits"
  -- Depth by depth: a type at depth `types.size` lies on a cycle.
  let mut frontier := (List.range prog.types.size).toArray
  for _ in [0:prog.types.size] do
    frontier := (frontier.flatMap (containedTys prog)).toList.eraseDups.toArray
  checkThat frontier.isEmpty fun _ =>
    s!"types that contain themselves: {frontier.toList.map (tyName prog)}"

mutual

/-- A constant of its type (`constValue`). -/
def checkConst (name : String) : ConstValue → CheckM Unit
  | .unit => pure ()
  | .bool ty _ => checkThat (isBool prog ty) fun _ => s!"{name}: a bool constant of {tyName prog ty}"
  | .int ty n =>
    match kind? prog ty with
    | some (.int bits signed) =>
      let fits := if signed then -(2 ^ (bits - 1) : Int) ≤ n.val && n.val < 2 ^ (bits - 1)
        else 0 ≤ n.val && n.val < 2 ^ bits
      checkThat fits fun _ => s!"{name}: constant {n.val} out of range"
    | some (.string _) => checkThat (0 ≤ n.val && n.val < 2 ^ 256) fun _ =>
        s!"{name}: string constant {n.val} out of range"
    | _ => throw s!"{name}: an integer constant of {tyName prog ty}"
  | .bytes ty hex => do
    let digits := hex.toList
    -- `hexBytes` reads lowercase digits, as the serializer writes them.
    checkThat (digits.length % 2 == 0 && digits.all fun d => d.isDigit || 'a' ≤ d && d ≤ 'f') fun _ =>
      s!"{name}: byte constant {hex} is no hex"
    let len := digits.length / 2
    match kind? prog ty with
    | some (.string _) => checkThat (len ≤ 32) fun _ => s!"{name}: string constant longer than a word"
    | some (.array elem n) => checkThat (kind? prog elem == some (.int 8 false) && n == len) fun _ =>
        s!"{name}: byte array constant of {len} bytes for {tyName prog ty}"
    | _ => checkThat ((prog.types[ty]?.map (·.dynString)).getD false) fun _ =>
        s!"{name}: byte constant of {tyName prog ty}"
  -- An aggregate constant is of its type's shape, each part of the part's type.
  | .tuple ty ⟨elems⟩ => do
    let some fields := (match kind? prog ty with
        | some (.tuple fs) | some (.closure fs) => some fs
        | _ => none) | throw s!"{name}: a tuple constant of {tyName prog ty}"
    checkThat (fields.size == elems.length) fun _ => s!"{name}: a tuple constant of the wrong size"
    checkConsts name fields.toList elems
  | .struct ty ⟨elems⟩ => do
    let some (.struct fields) := kind? prog ty | throw s!"{name}: a struct constant of {tyName prog ty}"
    checkThat (fields.size == elems.length) fun _ => s!"{name}: a struct constant of the wrong size"
    checkConsts name (fields.toList.map (·.ty)) elems
  | .array ty ⟨elems⟩ => do
    let some (.array elem len) := kind? prog ty | throw s!"{name}: an array constant of {tyName prog ty}"
    checkThat (len == elems.length) fun _ => s!"{name}: an array constant of the wrong length"
    checkConsts name (List.replicate len elem) elems
  | .enum ty variant ⟨fields⟩ => do
    let some (.enum variants) := kind? prog ty | throw s!"{name}: an enum constant of {tyName prog ty}"
    let some info := variants[variant]? | throw s!"{name}: no variant {variant} of {tyName prog ty}"
    checkThat (info.fields.size == fields.length) fun _ => s!"{name}: a variant constant of the wrong size"
    checkConsts name info.fields.toList fields


/-- The parts of an aggregate constant, each of its type (`sem_const_ty`; the unit constant of a
    unit type) and checked. -/
def checkConsts (name : String) : List TypeId → List ConstValue → CheckM Unit
  | t :: ts, e :: es => do
    checkThat (match BodyCtx.constTy e with
      | some et => et == t
      | none => isUnit prog t) fun _ => s!"{name}: a constant part of another type than {tyName prog t}"
    checkConst name e
    checkConsts name ts es
  | _, _ => pure ()

end
end

namespace BodyCtx
variable (c : BodyCtx)

/-- The drop elaboration in range: flags, the points of their updates, the drop statements it
    describes, and the parts' paths (`Frame.applyFlags`, `Item.dropParts`). -/
def checkDrops : CheckM Unit := do
  let some drops := c.body.drops | pure ()
  let statements := c.body.blocks.toList.flatMap (·.statements.toList)
  let flag := fun (f : Nat) => checkThat (f < drops.flags.size) fun _ => s!"{c.name}: no drop flag {f}"
  for update in drops.updates do
    flag update.flag
    checkThat (match update.«at» with
      | .after s => statements.any (·.id == s)
      | .blockStart b | .beforeTerminator b => b < c.body.blocks.size) fun _ =>
      s!"{c.name}: a drop flag update at no point"
  for d in drops.drops do
    let some s := statements.find? (·.id == d.statement)
      | c.fail s!"drop elaboration of no statement {d.statement}"
    let ty ← match s.kind with
      | .drop (.value v) => c.valueTy v
      | .drop (.place p) => pure p.ty
      | _ => c.fail s!"drop elaboration of statement {d.statement}, which is no drop"
    for part in d.parts do
      part.flags.forM flag
      discard <| c.pathTy ty (part.path.toList.map fun
        | .field f => .field f
        | .variant v f => .variantField v f
        | .index i => .index (.const i))

def checkWellFormed : CheckM Unit := do
  c.checkDrops
  let projection := c.func.kind matches .body _ true _ _ _
  for block in c.body.blocks do
    for s in block.statements do
      if let .define _ (.const (.value v)) := s.kind then checkConst c.prog c.name v
      if let .define _ (.const (.description v)) := s.kind then checkConst c.prog c.name v
      if let .define _ (.const (.evidence v)) := s.kind then checkConst c.prog c.name v
      if let .define _ (.const (.ref _ _ (some v))) := s.kind then checkConst c.prog c.name v
    -- A match without a default need not list every variant (`verify.rs` 566-594: earlier
    -- control flow may rule some out); `execTerminator` fails on a variant it lists no case for.
    match block.terminator with
    | .yield .. => checkThat projection fun _ => s!"{c.name}: a yield in no projection"
    | _ => pure ()
  -- Entry parameters are inputs, and inputs are where `enter` puts them.
  for (info, v) in c.body.values.zipIdx do
    if info.definition matches .entryParam _ then
      checkThat (c.body.inputs.any (·.target == .value v)) fun _ =>
        s!"{c.name}: entry parameter v{v} is no input"
  for input in c.body.inputs do
    if let .root r := input.target then
      let some root := c.body.roots[r]? | c.fail s!"no root r{r}"
      checkThat (root.kind matches .localSlot _ | .paramPlace _) fun _ =>
        s!"{c.name}: an input into root r{r}, which holds no input"
  -- Entry locations: `locate(self, root, key)`, `get(word, offset)`, `set(word, offset, value)`.
  for e in c.body.entries do
    discard (kindOf c.prog c.name e.keyTy)
    let arity := fun (f : FuncId) (n : Nat) => checkThat (c.prog.arity f == some n) fun _ =>
      s!"{c.name}: f{f} of an entry location takes no {n} arguments"
    arity e.locate 3
    if let some codec := e.codec then
      arity codec.get 2; arity codec.set 3

end BodyCtx

end Fe.IR
