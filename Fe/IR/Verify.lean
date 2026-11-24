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
    match productFields prog ty with
    | some #[field] => isScalar fuel field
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
      checkThat (tyName c.prog ity == "usize") fun _ => s!"{c.name}: index v{v} is no usize"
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
    | .deref _ => pure true
  checkThat ok fun _ => s!"{c.name}: a mutation of an immutable place {repr p.base}"

/-- `verify_successor`: as many arguments as the block has parameters, each of its type. -/
def successor (s : Successor) : CheckM Unit := do
  let some block := c.body.blocks[s.block]? | c.fail s!"no block {s.block}"
  checkThat (block.params.size == s.args.size) fun _ =>
    s!"{c.name}: block {s.block} takes {block.params.size} arguments, given {s.args.size}"
  for (param, arg) in block.params.zip s.args do
    checkThat ((← c.valueTy param) == (← c.operandTy arg)) fun _ =>
      s!"{c.name}: an argument of block {s.block} of another type than its parameter"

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
    in order (`input_bindings`). -/
def paramTys (callee : Func) : Option (Array TypeId) :=
  match callee.kind with
  | .intrinsic _ params _ _ => some params
  | .body _ _ _ _ body =>
    let params := body.inputs.filterMap fun input => match input.input with
      | .param i _ _ => some (i, match input.target with
        | .value v => (body.values[v]?.map (·.ty)).getD 0
        | .root r => (body.roots[r]?.map (·.ty)).getD 0)
      | .effect _ => none
    (List.range body.paramCount).toArray.mapM fun i => (params.find? (·.1 == i)).map (·.2)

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
    if let some ty := valueTy then
      typed (c.boundaryCompatible c.fuel (capTarget c.prog ty) (capTarget c.prog resultTy) ||
        -- `unit` and its tuple: `sem_const_ty` of `()` is the unit type.
        isUnit c.prog ty && isUnit c.prog resultTy)
  | .getEnumTag v => do
    let .enum _ ← kindOf c.prog c.name (capTarget c.prog (← c.operandTy v)) | typed false
    typed ((kind? c.prog resultTy matches some (.int _ false)))
  | .isEnumVariant v variant => do
    let .enum variants ← kindOf c.prog c.name (capTarget c.prog (← c.operandTy v)) | typed false
    typed (isBool c.prog resultTy && variant < variants.size)
  | .codeRegionOffset _ | .codeRegionLen _ => typed (tyName c.prog resultTy == "u256")
  | .codeRegionRef _ => typed (!hasCapability c.prog c.fuel resultTy)
  | .call _ calleeId args effectArgs => do
    let some callee := c.prog.funcs[calleeId]? | c.fail s!"no function f{calleeId}"
    let some params := paramTys callee | c.fail s!"{callee.name}: parameters out of order"
    checkThat (params.size == args.size) fun _ =>
      s!"{c.name}: {callee.name} takes {params.size} arguments, given {args.size}"
    for (arg, param) in args.zip params do
      let argTy ← c.operandTy arg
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
    typed (kind? c.prog expected == some .never ||
      c.boundaryCompatible c.fuel resultTy expected)
  | .structuralRepack .. => pure ()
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
end Fe.IR
