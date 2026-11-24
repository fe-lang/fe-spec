/-!
# The type table

Every type a serialized program mentions is an entry of `Program.types`, named by its index.
An entry gives the type's shape and the layout facts the compiler computes for it: its bytes in
memory and where its parts lie there, and how it lies in storage.  These are compiler facts
(`crates/lean-export/src/ir.rs`, `IrExport::type_entry`); what a load or store does with them
is the interpreter's (`Fe/Sem/Layout.lean`).
-/

namespace Fe.IR

abbrev TypeId := Nat
abbrev FuncId := Nat
abbrev ValueId := Nat
abbrev RootId := Nat
abbrev BlockId := Nat

/-- `hir::analysis::ty::AddressSpace`. -/
inductive AddressSpace where
  | memory
  | storage
  | transient
  | calldata
  | code
  deriving Repr, DecidableEq, Inhabited

/-- `CapabilityKind`: the kind of an access. -/
inductive CapabilityKind where
  | «mut»
  | «ref»
  | view
  deriving Repr, DecidableEq, Inhabited

structure FieldInfo where
  name : Option String
  ty : TypeId
  deriving Repr, DecidableEq, Inhabited

structure VariantInfo where
  name : Option String
  fields : Array TypeId
  deriving Repr, DecidableEq, Inhabited

/-- The shape of a type.  `item` is a zero-sized function or contract item; `constArg` a type
    argument that is a value, such as an array length, which only appears as a type argument;
    `string` is a fixed `String<capacity>` (the capacity where the compiler has evaluated it). -/
inductive TyKind where
  | never
  | bool
  | string (capacity : Option Nat)
  | item
  | constArg
  | int (bits : Nat) (signed : Bool)
  | capability (kind : CapabilityKind) (target : TypeId)
  | ptr (pointee : TypeId) (space : AddressSpace)
  | array (elem : TypeId) (len : Nat)
  | tuple (fields : Array TypeId)
  | closure (captures : Array TypeId)
  | «struct» (fields : Array FieldInfo)
  | «enum» (variants : Array VariantInfo)
  deriving Repr, DecidableEq, Inhabited

/-- Where the parts of a value lie in memory, as byte offsets from its address: each field of a
    product, or an enum's tag (of `tagBytes` bytes at offset 0) and each variant's fields from the
    payload offset.  `none` where a part has no layout. -/
inductive MemOffsets where
  | product (fields : Option (Array Nat))
  | «enum» (tagBytes : Nat) (payload : Nat) (variants : Option (Array (Array Nat)))
  deriving Repr, BEq, Inhabited

structure MemLayout where
  size : Nat
  offsets : Option MemOffsets
  deriving Repr, BEq, Inhabited

/-- `common::layout::StorageLane`: `width` bytes from byte `offset`, counted from the low end. -/
structure StorageLane where
  offset : Nat
  width : Nat
  deriving Repr, BEq, Inhabited

/-- `common::layout::StorageFieldPlacement` of one field, with `partial_lane().is_some()`. -/
structure Placement where
  slot : Nat
  lane : Option StorageLane
  shared : Bool
  narrowed : Bool
  «partial» : Bool
  deriving Repr, BEq, Inhabited

/-- How a value lies in storage: `storage_slot_span`, `storage_field_placements` (a struct's or
    tuple's), `storage_lane_bytes` and `storage_field_lanes`. -/
structure StorageLayout where
  slots : Nat
  fields : Option (Array Placement)
  laneBytes : Option Nat
  fieldLanes : Array Bool
  deriving Repr, BEq, Inhabited

structure TypeInfo where
  name : String
  kind : TyKind
  memory : Option MemLayout
  storage : Option StorageLayout
  /-- The state space the type is pinned to (`core::marker::Pinned`). -/
  pinned : Option AddressSpace
  dynString : Bool
  dropGlue : Bool
  /-- Whether destroying a value of the type does anything on the target: the compiler's
      `runtime_needs_drop`, which `core::mem::needs_drop` is. -/
  needsDrop : Bool
  /-- The `Drop::drop` instance that destroys a value of the type, if it implements `Drop`. -/
  dropImpl : Option FuncId
  deriving Repr, BEq, Inhabited

end Fe.IR
