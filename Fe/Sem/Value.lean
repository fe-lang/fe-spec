import Fe.IR.Program

/-!
# Values and references

A value is a typed mathematical value: an integer is the integer itself, in the range of its
static type (signed types hold negative `Int`s), an aggregate is the tuple of its fields, an
enum value is its variant and that variant's fields.  Machine words appear only at host
boundaries (`Fe/Sem/Layout.lean`, `Fe/Sem/Builtins.lean`).

An access (`mut T`, `ref T`, `view T`) is a first-class value, a `Ref`, and may sit inside
aggregates, enum payloads and closure captures.
-/

namespace Fe.Sem

open Fe.IR

/-- The bytes of a storage slot a packed value lies in (`StorageLane`), whether other values
    share the slot, and whether the lane is read and written apart from the rest of its slot
    (`StorageFieldPlacement::partial_lane`), so that a `mut` access to it is a copy. -/
structure Lane where
  offset : Nat
  width : Nat
  shared : Bool
  «partial» : Bool
  deriving Repr, BEq, Inhabited

/-- A step from a value held in a cell to a part of it. -/
inductive CellStep where
  | field (index : Nat)
  | variant (variant : Nat) (field : Nat)
  | index (index : Nat)
  deriving Repr, BEq, Inhabited

/-- What an access reaches.
    * `cell`: a part of a frame-local cell (a local slot, an owned parameter, a temporary, the
      copy of a packed lane), which the language keeps abstract;
    * `host`: a location of the host: a slot of storage or transient storage (with the lane of
      the slot for a packed value), or a byte address of memory, calldata or code;
    * `entryLane`: an element of a collection that packs its elements into lanes. -/
inductive Ref where
  | cell (id : Nat) (path : List CellStep)
  | host (space : AddressSpace) (addr : Nat) (lane : Option Lane)
  /-- An element a collection packs into a lane: the word at `slot` of `space`, read with the
      collection's `LaneCodec::get` and written with its `set` at bit `offset`; the element is
      of type `ty`, and the reference reaches its part at `path`. -/
  | entryLane (space : AddressSpace) (slot : Nat) (offset : Nat) (get : FuncId) (set : FuncId)
      (ty : TypeId) (path : List CellStep)
  deriving Repr, BEq, Inhabited

inductive Value where
  | int (i : Int)
  | bool (b : Bool)
  /-- A fixed `String<N>`: the compiler's 256-bit word of its bytes. -/
  | word (w : Nat)
  /-- A struct, tuple, closure or array: its parts in order.  The unit value is `agg #[]`. -/
  | agg (fields : Array Value)
  | variant (idx : Nat) (fields : Array Value)
  /-- A raw pointer: its address in its address space (a slot number in contract state). -/
  | ptr (addr : Nat)
  | ref (r : Ref)
  /-- A function or contract item, which holds no data. -/
  | item
  deriving Repr, BEq, Inhabited

/-- What the frontend guarantees of a program beyond what `Program.check` checks (the analyses
    that discharge each are in `docs/design.md`, "Frontend obligations"): a run that breaks one
    stops with `SpecError.obligation`. -/
inductive Obligation where
  /-- A read of a local slot before any store to it, or a store into a part of one. -/
  | uninitializedRead
  /-- A field read through a variant the value is not. -/
  | wrongVariant
  /-- An index out of range with no dominating `CheckIndex`. -/
  | indexOutOfRange
  /-- A borrow or session opened while one for the same value is open, or a `Return` with one
      open. -/
  | accessDiscipline
  /-- A `MatchEnum` without a default and without a case for the value's variant. -/
  | inexhaustiveMatch
  /-- An `Unreachable` terminator reached. -/
  | unreachable
  deriving Repr, BEq, Inhabited

namespace Value

def unit : Value := .agg #[]

/-- The part of `v` at `path`. -/
def get : Value → List CellStep → Except String Value
  | v, [] => pure v
  | .agg fields, .field i :: rest | .agg fields, .index i :: rest =>
    match fields[i]? with
    | some f => get f rest
    | none => throw s!"no part {i}"
  | .variant idx fields, .variant v i :: rest =>
    if idx == v then
      match fields[i]? with
      | some f => get f rest
      | none => throw s!"no field {i} of variant {v}"
    else throw s!"a value of variant {idx} read as variant {v}"
  | v, step :: _ => throw s!"step {repr step} of {repr v}"

/-- Why a path does not reach a part of `v`, when the reason is a frontend obligation: an
    index out of range, or a step into a variant the value is not. -/
def pathFault : Value → List CellStep → Option Obligation
  | _, [] => none
  | .agg fields, .field i :: rest => (fields[i]?).bind (pathFault · rest)
  | .agg elems, .index i :: rest => match elems[i]? with
    | some e => pathFault e rest
    | none => some .indexOutOfRange
  | .variant idx fields, .variant v i :: rest =>
    if idx == v then (fields[i]?).bind (pathFault · rest) else some .wrongVariant
  | _, _ :: _ => none

/-- `v` with its part at `path` replaced by `x`. -/
def set : Value → List CellStep → Value → Except String Value
  | _, [], x => pure x
  | .agg fields, .field i :: rest, x | .agg fields, .index i :: rest, x =>
    match fields[i]? with
    | some f => do pure (.agg (fields.set! i (← set f rest x)))
    | none => throw s!"no part {i}"
  | .variant idx fields, .variant v i :: rest, x =>
    if idx == v then
      match fields[i]? with
      | some f => do pure (.variant idx (fields.set! i (← set f rest x)))
      | none => throw s!"no field {i} of variant {v}"
    else throw s!"a value of variant {idx} written as variant {v}"
  | v, step :: _, _ => throw s!"step {repr step} of {repr v}"

end Value

end Fe.Sem
