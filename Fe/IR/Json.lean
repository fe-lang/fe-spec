import Lean.Data.Json
import Fe.IR.Program

/-!
# Reading a program from JSON

The serializer (`crates/lean-export/src/ir.rs`) writes each constructor as Lean's derived
`FromJson` reads it: `{"ctor": {"arg": …}}`, or `"ctor"` for one without arguments.  An integer
literal is a decimal string.
-/

namespace Fe.IR

open Lean

instance : FromJson IntLit where
  fromJson? json := do
    let text ← json.getStr?
    match text.toInt? with
    | some val => pure ⟨val⟩
    | none => throw s!"not an integer: {text}"

deriving instance FromJson for AddressSpace, CapabilityKind, FieldInfo, VariantInfo, TyKind,
  MemOffsets, MemLayout, StorageLane, Placement, StorageLayout, TypeInfo

deriving instance FromJson for Overflow, CompOp, BinOp, UnOp, ReadMode, Index, Step, PlaceBase,
  Place, Operand, BorrowKind, ViewAccess, RepackField, ConstValue, SConst, CodeRegion,
  CodeRegionTarget, EffectArg, Expr, DropTarget, StatementKind, Statement, Successor, MatchCase,
  FailReason, Terminator, Block, ValueDef, ValueInfo, ProviderSource, ProviderKind,
  ProviderBinding, RootKind, RootInfo, InputKind, InputTarget, Input, DropStep, DropPart,
  StatementDrops, DropPoint, FlagUpdate, Drops, Codec, EntryLocate, EffectRequirement, Body

deriving instance FromJson for Builtin, SaturatingOp, NumericOp, MetadataKind, IntrinsicKind,
  Owner, FuncKind, Func, FieldLane, ContractField, EntryEffect, InitDecode, InitPlan, ArmPlan, RuntimePlan,
  Contract, Target, Program

/-- The version of the serialized format this reader reads (`IR_VERSION` of the serializer). -/
def irVersion : Nat := 1

/-- Parse a serialized program. -/
def Program.ofJson (text : String) : Except String Program := do
  let json ← Json.parse text
  let program : Program ← fromJson? json
  if program.version != irVersion then
    throw s!"IR version {program.version}, this reader reads {irVersion}"
  pure program

end Fe.IR
