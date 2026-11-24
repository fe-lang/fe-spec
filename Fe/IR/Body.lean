import Fe.IR.Types

/-!
# Normalized bodies

The syntax of `crates/hir/src/analysis/semantic/normalized/ir.rs`, constructor for constructor,
with the compiler's interned objects resolved into the program's tables: a `TypeId` names a type
of `Program.types`, a `FuncId` an entry of `Program.funcs`.  Source origins are left out; names
the source gives values and slots are kept as diagnostics only.
-/

namespace Fe.IR

/-- An integer literal of any size (serialized as a decimal string). -/
structure IntLit where
  val : Int
  deriving Repr, BEq, Inhabited

/-- `Overflow`: what an operation does when its exact result is out of range. -/
inductive Overflow where
  | checked
  | wrapping
  deriving Repr, BEq, DecidableEq, Inhabited

inductive CompOp where
  | eq
  | notEq
  | lt
  | ltEq
  | gt
  | gtEq
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `BinaryOp`. -/
inductive BinOp where
  | add (overflow : Overflow)
  | sub (overflow : Overflow)
  | mul (overflow : Overflow)
  | div (overflow : Overflow)
  | rem
  | pow (overflow : Overflow)
  | shl
  | shr
  | bitAnd
  | bitOr
  | bitXor
  | comp (op : CompOp)
  deriving Repr, BEq, Inhabited

/-- `UnaryOp`. -/
inductive UnOp where
  | neg (overflow : Overflow)
  | not
  | bitNot
  deriving Repr, BEq, Inhabited

inductive ReadMode where
  | copy
  | read
  | move
  deriving Repr, BEq, Inhabited

/-- `NIndex`. -/
inductive Index where
  | «const» (index : Nat)
  | value (value : ValueId)
  deriving Repr, BEq, Inhabited

/-- `NDataProjection`. -/
inductive Step where
  | field (index : Nat)
  | variantField (variant : Nat) (field : Nat)
  | index (index : Index)
  | entry (key : ValueId)
  deriving Repr, BEq, Inhabited

abbrev Path := Array Step

/-- `NPlaceBase`. -/
inductive PlaceBase where
  | root (root : RootId)
  | capabilityTarget (carrier : ValueId)
  | deref (pointer : ValueId)
  deriving Repr, BEq, Inhabited

/-- `NPlace`: a place below `base` along `path`, of type `ty`. -/
structure Place where
  base : PlaceBase
  path : Path
  ty : TypeId
  deriving Repr, BEq, Inhabited

structure Operand where
  value : ValueId
  mode : ReadMode
  deriving Repr, BEq, Inhabited

inductive BorrowKind where
  | «ref»
  | «mut»
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ViewAccess where
  | read
  deriving Repr, BEq, Inhabited

structure RepackField where
  target : Path
  source : Path
  deriving Repr, BEq, Inhabited

/-- `SemConstValue`, the value the compiler evaluates a constant to. -/
inductive ConstValue where
  | unit
  | bool (ty : TypeId) (value : Bool)
  | int (ty : TypeId) (value : IntLit)
  /-- Bytes, as lower-case hex. -/
  | bytes (ty : TypeId) (value : String)
  | tuple (ty : TypeId) (elems : Array ConstValue)
  | «struct» (ty : TypeId) (fields : Array ConstValue)
  | array (ty : TypeId) (elems : Array ConstValue)
  | «enum» (ty : TypeId) (variant : Nat) (fields : Array ConstValue)
  deriving Repr, BEq, Inhabited

/-- `SConst`.  A `ref` names the constant's instance and the value the compiler evaluates it
    to, if it evaluates. -/
inductive SConst where
  | value (value : ConstValue)
  | description (value : ConstValue)
  | evidence (value : ConstValue)
  | invalid
  | «ref» (func : FuncId) (ty : TypeId) (value : Option ConstValue)
  deriving Repr, BEq, Inhabited

inductive CodeRegion where
  | manualContractRoot (func : Option String)
  deriving Repr, BEq, Inhabited

inductive CodeRegionTarget where
  | resolved (region : CodeRegion)
  deriving Repr, BEq, Inhabited

/-- `NEffectArg`. -/
structure EffectArg where
  bindingIdx : Nat
  place : Place
  requiredMut : Bool
  providerTargetTy : Option TypeId
  provider : Option AddressSpace
  deriving Repr, BEq, Inhabited

/-- `NExpr`. -/
inductive Expr where
  | forward (src : Operand)
  | projectValue (value : Operand) (path : Path)
  | load (place : Place) (mode : ReadMode)
  | borrow (place : Place) (kind : BorrowKind) (provider : Option AddressSpace)
  | makeView (place : Place) (access : ViewAccess)
  | structuralRepack (value : Operand) (mapping : Array RepackField)
  | codeRegionRef (region : CodeRegion)
  | «const» (constant : SConst)
  | unary (op : UnOp) (value : Operand)
  | binary (op : BinOp) (lhs : Operand) (rhs : Operand)
  | pointerCast (value : Operand) (to : TypeId)
  | scalarCast (value : Operand) (to : TypeId)
  | arrayRepeat (ty : TypeId) (value : Operand)
  | aggregateMake (ty : TypeId) (fields : Array Operand)
  | enumMake (enumTy : TypeId) (variant : Nat) (fields : Array Operand)
  | getEnumTag (value : Operand)
  | isEnumVariant (value : Operand) (variant : Nat)
  | codeRegionOffset (target : CodeRegionTarget)
  | codeRegionLen (target : CodeRegionTarget)
  | call (callSite : String) (callee : FuncId) (args : Array Operand) (effectArgs : Array EffectArg)
  deriving Repr, BEq, Inhabited

/-- `NDropTarget`. -/
inductive DropTarget where
  | value (value : ValueId)
  | place (place : Place)
  deriving Repr, BEq, Inhabited

/-- `NStatementKind`. -/
inductive StatementKind where
  | define (result : ValueId) (expr : Expr)
  | store (destination : Place) (value : Operand)
  | «end» (access : ValueId)
  | checkIndex (index : Index) (array : TypeId)
  | drop (target : DropTarget)
  deriving Repr, BEq, Inhabited

structure Statement where
  id : Nat
  kind : StatementKind
  deriving Repr, BEq, Inhabited

structure Successor where
  block : BlockId
  args : Array Operand
  deriving Repr, BEq, Inhabited

structure MatchCase where
  variant : Nat
  target : Successor
  deriving Repr, BEq, Inhabited

/-- `FailReason`. -/
inductive FailReason where
  | assert (message : Option String)
  deriving Repr, BEq, Inhabited

/-- `NTerminatorKind`. -/
inductive Terminator where
  | goto (target : Successor)
  | branch (cond : Operand) (thenTarget : Successor) (elseTarget : Successor)
  | matchEnum (value : Operand) (enumTy : TypeId) (cases : Array MatchCase)
      («default» : Option Successor)
  | fail (reason : FailReason)
  | unreachable
  | «return» (value : Option Operand)
  | yield (value : Operand) (resume : Successor)
  deriving Repr, BEq, Inhabited

structure Block where
  params : Array ValueId
  statements : Array Statement
  terminator : Terminator
  deriving Repr, BEq, Inhabited

/-- `NValueDefinition`. -/
inductive ValueDef where
  | entryParam (param : Nat)
  | blockParam (block : BlockId) (index : Nat)
  | statement (block : BlockId) (statement : Nat)
  deriving Repr, BEq, Inhabited

structure ValueInfo where
  ty : TypeId
  «mutable» : Bool
  definition : ValueDef
  name : Option String
  deriving Repr, BEq, Inhabited

/-- `ProviderSource`: where the place an effect provider names comes from. -/
inductive ProviderSource where
  /-- A `uses` parameter: the place the caller's effect argument of the same provider names. -/
  | usesParam (requirement : Nat)
  /-- A field of the contract, by its place in `Contract.fields`. -/
  | contractField (field : Nat)
  /-- The root object the contract's code runs under (`Evm`). -/
  | rootProvider
  deriving Repr, BEq, Inhabited

inductive ProviderKind where
  | rootObject
  | place
  deriving Repr, BEq, Inhabited

/-- `ProviderBinding`. -/
structure ProviderBinding where
  provider : Nat
  ty : TypeId
  «mutable» : Bool
  source : ProviderSource
  kind : ProviderKind
  space : AddressSpace
  target : Option TypeId
  deriving Repr, BEq, Inhabited

/-- `NRootKind`. -/
inductive RootKind where
  | localSlot (name : Option String)
  | paramPlace (param : Nat)
  | provider (binding : ProviderBinding)
  | capabilityRepresentation (carrier : ValueId)
  | temporary (value : ValueId)
  deriving Repr, BEq, Inhabited

structure RootInfo where
  kind : RootKind
  ty : TypeId
  space : AddressSpace
  «mutable» : Bool
  deriving Repr, BEq, Inhabited

/-- What a body takes from its caller: an argument, by its place among the arguments, with the
    space the instance puts it in and whether a projection's session holds a copy of it; or an
    effect taken by value, by provider. -/
inductive InputKind where
  | param (index : Nat) (space : AddressSpace) (sessionCopy : Bool)
  | effect (provider : Nat)
  deriving Repr, BEq, Inhabited

/-- Where the body holds an input: an entry value, or a root that starts out holding it. -/
inductive InputTarget where
  | value (value : ValueId)
  | root (root : RootId)
  deriving Repr, BEq, Inhabited

structure Input where
  input : InputKind
  target : InputTarget
  deriving Repr, BEq, Inhabited

/-- `DropStep`. -/
inductive DropStep where
  | field (field : Nat)
  | variant (variant : Nat) (field : Nat)
  | index (index : Nat)
  deriving Repr, BEq, Inhabited

structure DropPart where
  path : Array DropStep
  flags : Array Nat
  deriving Repr, BEq, Inhabited

structure StatementDrops where
  statement : Nat
  parts : Array DropPart
  deriving Repr, BEq, Inhabited

/-- `DropFlagPoint`. -/
inductive DropPoint where
  | after (statement : Nat)
  | blockStart (block : BlockId)
  | beforeTerminator (block : BlockId)
  deriving Repr, BEq, Inhabited

structure FlagUpdate where
  «at» : DropPoint
  flag : Nat
  initialized : Bool
  deriving Repr, BEq, Inhabited

/-- `DropElaboration`: what each `Drop` destroys, and the drop flags. -/
structure Drops where
  drops : Array StatementDrops
  flags : Array Bool
  updates : Array FlagUpdate
  deriving Repr, BEq, Inhabited

structure Codec where
  get : FuncId
  set : FuncId
  deriving Repr, BEq, Inhabited

/-- How the body reaches an entry of a collection of type `collection` (`entry_locate`). -/
structure EntryLocate where
  collection : TypeId
  locate : FuncId
  keyTy : TypeId
  entryTy : TypeId
  space : Option AddressSpace
  codec : Option Codec
  deriving Repr, BEq, Inhabited

/-- An effect a caller must give (`EffectRequirement` of `call_effect_requirements`): its
    binding, and whether it is `mut`. -/
structure EffectRequirement where
  binding : Nat
  «mutable» : Bool
  deriving Repr, BEq, Inhabited

/-- `NormalizedBody`, with its inputs, the effects a caller gives, and the drop and entry facts
    it needs. -/
structure Body where
  /-- The number of arguments a caller passes: a recv arm one for each of its bindings. -/
  paramCount : Nat
  inputs : Array Input
  values : Array ValueInfo
  roots : Array RootInfo
  blocks : Array Block
  entry : BlockId
  unsafeSplits : Array (Array ValueId)
  drops : Option Drops
  entries : Array EntryLocate
  requirements : Array EffectRequirement
  deriving Repr, BEq, Inhabited

end Fe.IR
