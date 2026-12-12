import Lean.Data.Json
import Fe.IR.Library

/-!
# Reading a program from JSON

The serializer (`crates/spec-ir/src/ir.rs`) writes each constructor as Lean's derived
`FromJson` reads it: `{"ctor": {"arg": …}}`, or `"ctor"` for one without arguments.  An integer
literal is a decimal string.  Each type and function is an entry with a `key`, and a reference to
one is `{"$ty": key}` or `{"$fn": key}`.  A contract's file holds its own entries, its library's
file the others; `Program.link` lays out the two as one program and replaces each reference by
the index of the entry it names, before the derived `FromJson` reads the result.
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
def irVersion : Nat := 3

namespace Link

/-- `json` with each reference `{"$ty": key}` or `{"$fn": key}` replaced by the index `types` or
    `funcs` gives `key`. -/
partial def resolve (types funcs : Std.HashMap String Nat) : Json → Except String Json
  | .arr elems => .arr <$> elems.mapM (resolve types funcs)
  | .obj fields =>
    match fields.toList with
    | [("$ty", .str key)] => match types[key]? with
      | some i => pure (.num i)
      | none => throw s!"no type `{key}`"
    | [("$fn", .str key)] => match funcs[key]? with
      | some i => pure (.num i)
      | none => throw s!"no function `{key}`"
    | fields => Json.mkObj <$> fields.mapM fun (field, value) =>
      return (field, ← resolve types funcs value)
  | json => pure json

/-- The entries of the table `table` of the file `file`. -/
def table (file : Json) (table : String) : Except String (Array Json) :=
  file.getObjValAs? (Array Json) table

/-- The key of each entry, and the index of each key. -/
def index (entries : Array Json) : Except String (Array String × Std.HashMap String Nat) := do
  let keys ← entries.mapM (·.getObjValAs? String "key")
  let mut ids : Std.HashMap String Nat := {}
  for h : i in [0:keys.size] do
    if ids.contains keys[i] then throw s!"two entries under the key `{keys[i]}`"
    ids := ids.insert keys[i] i
  pure (keys, ids)

/-- The contract's entries `own` the library (`library`, by key `ids`) does not have.  An entry
    of the contract's own ingot can be a library entry of another contract (a function of a
    workspace member another member calls), so a library can have it: it must be the library's
    entry as serialized, and is then the library's. -/
def shared (what : String) (library : Array Json) (ids : Std.HashMap String Nat)
    (own : Array Json) : Except String (Array Json) :=
  own.filterM fun entry => do
    let key ← entry.getObjValAs? String "key"
    match ids[key]? with
    | none => pure true
    | some i =>
      unless library[i]? == some entry do
        throw s!"the contract's {what} `{key}` differs from the library's"
      pure false

def checkVersion (what : String) (file : Json) : Except String Unit := do
  let version ← file.getObjValAs? Nat "version"
  if version != irVersion then
    throw s!"{what}: IR version {version}, this reader reads {irVersion}"

end Link

open Link

/-- A library file read: its tables, the key of each entry, and its provenance (`null` if it
    records none). -/
structure LibraryFile where
  library : Library
  typeKeys : Array String
  funcKeys : Array String
  provenance : Json

/-- Read a library file: its references resolve to its own entries. -/
def Library.ofJson (text : String) : Except String LibraryFile := do
  let file ← Json.parse text
  checkVersion "library" file
  let (typeKeys, types) ← index (← table file "types")
  let (funcKeys, funcs) ← index (← table file "funcs")
  let tys ← (← table file "types").mapM (resolve types funcs)
  let fns ← (← table file "funcs").mapM (resolve types funcs)
  let library : Library := {
    target := ← fromJson? (file.getObjValD "target"), types := ← tys.mapM fromJson?,
    funcs := ← fns.mapM fromJson? }
  pure { library, typeKeys, funcKeys, provenance := file.getObjValD "provenance" }

/-- A contract file linked against its library: the program, the key of each of its types and
    functions by index (the library's first), and the contract file's provenance (`null` if it
    records none). -/
structure Linked where
  program : Program
  typeKeys : Array String
  funcKeys : Array String
  /-- The number of the library's types and functions, which come first. -/
  libraryTypes : Nat
  libraryFuncs : Nat
  provenance : Json

/-- The library a contract file was serialized with, as it records it (`recorded`: the
    compiler and each library ingot), is in the library with the provenance `library`: the same
    compiler, and each recorded ingot the library's.  Neither may record a provenance without the
    other. -/
def checkLibraryProvenance (recorded library : Json) : Except String Unit := do
  match recorded, library with
  | .null, .null => pure ()
  | .null, _ | _, .null =>
    throw "one of the contract and the library records its provenance, the other none"
  | _, _ =>
    let compiler ← recorded.getObjVal? "compiler"
    let libCompiler ← library.getObjVal? "compiler"
    discard <| compiler.getObj?
    discard <| libCompiler.getObj?
    unless compiler == libCompiler do
      throw s!"the contract was serialized by the compiler {compiler.compress}, the library by \
        {libCompiler.compress}"
    let ingots ← (← recorded.getObjVal? "ingots").getObj?
    let libIngots ← (← library.getObjVal? "ingots").getObj?
    for (name, ingot) in ingots.toList do
      match libIngots.get? name with
      | none => throw s!"the contract was serialized with an ingot `{name}` the library lacks"
      | some libIngot =>
        unless libIngot == ingot do
          throw s!"the contract was serialized with an ingot `{name}` that differs from the \
            library's"

/-- Link the contract file `contract` against the library file `library`: the program's tables
    are the library's entries, in the library file's order, followed by the contract's that the
    library does not have, and each reference by key is the index of the entry with that key (a
    library entry's among the library's).  A contract entry the library has must be the
    library's entry as serialized, and is the library's (`shared`); any other key twice is an
    error.  The two must be of this version and for one target, and the library must have the
    library ingots the contract file records (`checkLibraryProvenance`). -/
def Program.link (library contract : String) : Except String Linked := do
  let lib ← Json.parse library
  let file ← Json.parse contract
  checkVersion "library" lib
  checkVersion "contract" file
  unless lib.getObjValD "target" == file.getObjValD "target" do
    throw "the contract and the library are for different targets"
  checkLibraryProvenance ((file.getObjValD "provenance").getObjValD "library")
    (lib.getObjValD "provenance")
  let (libTypes, libFuncs) := (← table lib "types", ← table lib "funcs")
  -- The library's entries refer to the library's only: resolved against its own tables, which
  -- come first, so that their indices are the program's.
  let (_, libTypeIds) ← index libTypes
  let (_, libFuncIds) ← index libFuncs
  -- A key twice in the contract's own tables is an error, also when the library has it.
  let (fileTypes, fileFuncs) := (← table file "types", ← table file "funcs")
  discard <| index fileTypes
  discard <| index fileFuncs
  let ownTypes ← shared "type" libTypes libTypeIds fileTypes
  let ownFuncs ← shared "function" libFuncs libFuncIds fileFuncs
  let (typeKeys, typeIds) ← index (libTypes ++ ownTypes)
  let (funcKeys, funcIds) ← index (libFuncs ++ ownFuncs)
  let resolveLib := fun (entries : Array Json) => entries.mapM (resolve libTypeIds libFuncIds)
  let resolveOwn := fun (entries : Array Json) => entries.mapM (resolve typeIds funcIds)
  let resolved := Json.mkObj [
    ("version", file.getObjValD "version"),
    ("target", file.getObjValD "target"),
    ("types", .arr ((← resolveLib libTypes) ++ (← resolveOwn ownTypes))),
    ("funcs", .arr ((← resolveLib libFuncs) ++ (← resolveOwn ownFuncs))),
    ("contract", ← resolve typeIds funcIds (← file.getObjVal? "contract"))]
  let program : Program ← fromJson? resolved
  pure {
    program, typeKeys, funcKeys, libraryTypes := libTypes.size, libraryFuncs := libFuncs.size,
    provenance := file.getObjValD "provenance" }

/-- Read a serialized program: the contract file `contract` linked against the library file
    `library` (`Program.link`). -/
def Program.ofJson (library contract : String) : Except String Program :=
  (·.program) <$> Program.link library contract


/-- A source file a serialized file is from: its path, and the keccak256 of its contents. -/
structure SourceHash where
  path : String
  keccak256 : ByteArray

/-- The `provenance` the compiler records in a serialized file (`fe build --emit spec-ir`): the
    compiler, and the sources the file is from; for a contract file, also the settings that
    determine its bytecode (`--emit metadata`'s `settings`, with the backend), as JSON, and the
    keccak256 of the creation and runtime code the same run compiled.  It is not part of the
    program: it says where the file came from, not what the program means. -/
structure Provenance where
  compilerVersion : String
  compilerCommit : Option String
  sources : Array SourceHash
  settings : Option String
  creation : Option ByteArray
  runtime : Option ByteArray

/-- The bytes of the hex string `text`, with or without a `0x` prefix. -/
def hexBytes (text : String) : Except String ByteArray := do
  let digits := (text.dropPrefix "0x").toString.toList
  let nibble := fun (c : Char) =>
    if '0' ≤ c ∧ c ≤ '9' then pure (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c ∧ c ≤ 'F' then pure (c.toNat - 'A'.toNat + 10)
    else throw s!"not a hex digit in {text}"
  let rec go : List Char → ByteArray → Except String ByteArray
    | hi :: lo :: rest, acc => do
      let (hi, lo) ← (Prod.mk <$> nibble hi <*> nibble lo)
      go rest (acc.push (hi * 16 + lo).toUInt8)
    | [], acc => pure acc
    | [_], _ => throw s!"odd number of hex digits in {text}"
  go digits .empty

/-- The source hashes of `sources`, a map from path to hex hash, each path after `prefix`. -/
def sourceHashes (pathPrefix : String) (sources : Json) : Except String (Array SourceHash) := do
  (← sources.getObj?).toArray.mapM fun (path, hash) => do
    pure { path := pathPrefix ++ path, keccak256 := ← hexBytes (← hash.getStr?) : SourceHash }

/-- Read a file's `provenance`: a contract file's sources, or each of a library's ingots'
    sources, the path after the ingot's name (`core/src/abi.fe`). -/
def Provenance.ofJson (json : Json) : Except String Provenance := do
  let compiler ← json.getObjVal? "compiler"
  let sources ← match json.getObjValD "ingots" with
    | .null => sourceHashes "" (← json.getObjVal? "sources")
    | ingots => do
      let ingots ← ingots.getObj?
      pure (← ingots.toArray.mapM fun (name, ingot) => do
        sourceHashes s!"{name}/" (← ingot.getObjVal? "sources")).flatten
  let bytecode := json.getObjValD "bytecode"
  let hash := fun (field : String) => match bytecode.getObjValD field with
    | .null => pure none
    | value => do pure (some (← hexBytes (← value.getStr?)))
  pure {
    compilerVersion := ← compiler.getObjValAs? String "version"
    compilerCommit := (compiler.getObjValAs? String "commit").toOption
    sources
    settings := match json.getObjValD "settings" with
      | .null => none
      | settings => some settings.compress
    creation := ← hash "creation"
    runtime := ← hash "runtime" }

end Fe.IR
