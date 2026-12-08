import Fe.IR.Body

/-!
# Programs

A serialized program: the type table, the function table (bodies, and the callees without a
body by what the compiler knows them as), the contract's fields, and the plan of the code the
compiler synthesizes around `init` and the recv arms.
-/

namespace Fe.IR

/-- `hir::analysis::ty::corelib::RuntimeBuiltinFuncKind`, by its Rust name. -/
inductive Builtin where
  | Malloc | TryMalloc | Free | Realloc | TryRealloc | Forget | NeedsDrop | PtrOffsetBytes | PtrEq
  | Mload | Mstore | Mstore8 | Mcopy | ZeroMem | ReadPaddedWord | Msize
  | Sload | Sstore | SloadHashed | SstoreHashed
  | CallDataLoad | CallDataCopy | CallDataSize | ReturnDataCopy | ReturnDataSize
  | CodeCopy | CodeSize | ExtCodeCopy | ExtCodeSize | ExtCodeHash
  | Keccak256 | AddMod | MulMod | LeadingZeros | TrailingZeros
  | ToBigEndian | FromBigEndian | ToLittleEndian | FromLittleEndian | SwapBytes | BlackBox
  | Sha256Compress | Byte | SignExtend
  | Address | Caller | CallValue | Origin | GasPrice | CoinBase | Balance | Timestamp | Number
  | PrevRandao | GasLimit | ChainId | BaseFee | SelfBalance | BlockHash | BlobHash | BlobBaseFee
  | Gas | Call | StaticCall | StaticCallPrecompile | DelegateCall | Create | Create2
  | Log0 | Log1 | Log2 | Log3 | Log4
  | Revert | RevertEmpty | ReturnData | ReturnWord | SelfDestruct | Stop
  | Panic | PanicWithValue | PanicCode | Todo
  | IntrinsicKeccak256 | IntrinsicKeccakWords | Clear
  deriving Repr, BEq, DecidableEq, Inhabited

inductive SaturatingOp where
  | add
  | sub
  | mul
  deriving Repr, BEq, Inhabited

/-- A numeric intrinsic of `core::num` (`NumericExternIntrinsic`), as the operation it is. -/
inductive NumericOp where
  | binary (op : BinOp)
  | saturating (op : SaturatingOp)
  | unary (op : UnOp)
  | unknown (op : String)
  deriving Repr, BEq, Inhabited

inductive MetadataKind where
  | initCodeOffset
  | initCodeLen
  deriving Repr, BEq, Inhabited

/-- A callee without a body. -/
inductive IntrinsicKind where
  | builtin (name : Builtin)
  | numeric (op : NumericOp)
  /-- `core::num::__bitcast<From, To>`. -/
  | bitcast
  | contractMetadata (kind : MetadataKind) (contract : Option String)
  deriving Repr, BEq, Inhabited

inductive Owner where
  | func
  | closure
  | «const»
  | init
  | recv
  deriving Repr, BEq, Inhabited

inductive FuncKind where
  /-- A callee the compiler implements, with its parameter and result types and the instance's
      type arguments. -/
  | intrinsic (kind : IntrinsicKind) (params : Array TypeId) (result : TypeId)
      (tyArgs : Array TypeId)
  /-- A function, closure, constant, `init` or recv arm with a body.  `dropImpl`: a method of
      `Drop`, whose destruction of its own `self` destroys `self`'s fields. -/
  | body (owner : Owner) (projection : Bool) (dropImpl : Bool) (result : TypeId) (body : Body)
  deriving Repr, BEq, Inhabited

structure Func where
  name : String
  /-- `semantic_may_return`: whether a call can return.  `false` when every path through the
      body ends in a call that cannot, or the callee is a halting intrinsic.  `Program.check`
      checks it of bodies. -/
  mayReturn : Bool
  kind : FuncKind
  deriving Repr, BEq, Inhabited

structure FieldLane where
  offset : Nat
  width : Nat
  shared : Bool
  «partial» : Bool
  deriving Repr, BEq, Inhabited

/-- A contract field (`FieldStorageLayout`): its first slot, or for a code field its first
    word. -/
structure ContractField where
  name : String
  ty : TypeId
  space : AddressSpace
  «mutable» : Bool
  slot : IntLit
  slotCount : Nat
  lane : Option FieldLane
  deriving Repr, BEq, Inhabited

/-- An effect the entry code passes an arm or `init`, by provider: a contract field (where it
    lies) or the root object. -/
structure EntryEffect where
  provider : Nat
  /-- The provider's type. -/
  ty : TypeId
  source : ProviderSource
  deriving Repr, BEq, Inhabited

structure InitDecode where
  decoderNew : FuncId
  decodePayload : FuncId
  spanTy : TypeId
  deriving Repr, BEq, Inhabited

structure InitPlan where
  func : FuncId
  payable : Bool
  argsTy : TypeId
  /-- The field of the decoded tuple each of `init`'s arguments takes. -/
  argFields : Array Nat
  decode : Option InitDecode
  effects : Array EntryEffect
  deriving Repr, BEq, Inhabited

/-- One recv arm: its body, its selector, the decoder of its arguments, and the field of the
    decoded message each of the body's arguments takes. -/
structure ArmPlan where
  name : String
  func : FuncId
  payable : Bool
  fallback : Bool
  selector : Option Nat
  signature : Option String
  argsTy : TypeId
  argFields : Array Nat
  decode : Option FuncId
  retTy : Option TypeId
  returnValue : Option FuncId
  effects : Array EntryEffect
  deriving Repr, BEq, Inhabited

structure RuntimePlan where
  rootProvider : Option TypeId
  arms : Array ArmPlan
  deriving Repr, BEq, Inhabited

structure Contract where
  name : Option String
  fields : Array ContractField
  codeSlotCount : Nat
  init : InitPlan
  runtime : RuntimePlan
  deriving Repr, BEq, Inhabited

structure Target where
  name : String
  usizeBits : Nat
  deriving Repr, BEq, Inhabited

structure Program where
  version : Nat
  target : Target
  types : Array TypeInfo
  funcs : Array Func
  contract : Contract
  deriving Repr, BEq, Inhabited

end Fe.IR
