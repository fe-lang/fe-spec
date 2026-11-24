import Fe.Sem.Layout

/-!
# The abstract machine

A run is a machine state stepped by `step`, a total function that does one statement or one
terminator, until the outermost frame returns.  `run` is the one recursive definition, by
`partial_fixpoint`: a run that never ends is the bottom of `Fe.M`, `none`.  `runFuel` runs the
same `step` a bounded number of times.

A frame is a call in progress: its function, the statement it is at, its SSA values, and the
location each of its roots names.  A caller's frame records the value the call it waits on
defines, and the copies of packed lanes that call holds.

## Packed lanes

A `mut` access to a packed storage lane (a lane read and written apart from the rest of its
slot) is copy-in, copy-out, as `docs/language/effects.md` states and MIR implements
(`crates/mir/src/runtime/lower/body.rs`, `lower_call` and `end_lane_extent`): a `mut` effect
argument whose place is such a lane passes a cell holding the lane's value, stored back
unconditionally when the call returns; a `mut` borrow of one is a cell stored back at the
borrow's `End`.  A successful halt stores back every copy held on the call stack first,
innermost frame first (`crates/mir/src/runtime/lower/halts.rs`).  A plain `Store` to a lane
writes storage at that statement.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- A copy of a packed lane: the cell, the lane it copies, and the type of the value. -/
structure LaneCopy where
  cell : Nat
  loc : Ref
  ty : TypeId
  deriving Repr, Inhabited

/-- What the value a call returns is for: the value its statement defines, nothing (a
    projection's slide), or the statement in progress, which made the call while it located an
    entry, read or wrote a packed entry, or destroyed a value (`Frame.callResults`). -/
inductive PendingKind where
  | define (result : ValueId)
  | slide
  | inner
  deriving Repr, Inhabited

/-- The call a frame waits on, and the lane copies it holds. -/
structure Pending where
  kind : PendingKind
  copies : Array LaneCopy
  deriving Repr, Inhabited

structure Frame where
  func : FuncId
  body : Body
  block : BlockId
  stmt : Nat
  env : Array (Option Value)
  roots : Array (Option Ref)
  /-- The open `mut` borrows of packed lanes, by the value each defines. -/
  borrows : Array (ValueId × LaneCopy)
  pending : Option Pending
  /-- The open sessions of projections this frame called, by the value each call defines: the
      projection's frame, suspended at its yield and set to resume its slide, and the lane
      copies the call holds until the session ends. -/
  sessions : Array (ValueId × Frame × Array LaneCopy)
  /-- The values the calls the statement in progress made have returned, in order.  The
      statement is done again from its start with them when each returns (`ResM`). -/
  callResults : Array Value := #[]
  /-- The drop flags: whether each path the drop elaboration tracks is initialized. -/
  flags : Array Bool := #[]
  deriving Inhabited

structure Machine where
  /-- The frames, innermost first. -/
  frames : List Frame
  deriving Inhabited

namespace Frame

def value (fr : Frame) (v : ValueId) : InterpM ρ σ Value :=
  match fr.env[v]? with
  | some (some x) => pure x
  | some none => malformed s!"value v{v} used before it is defined"
  | none => malformed s!"no value v{v}"

def valueTy (fr : Frame) (v : ValueId) : InterpM ρ σ TypeId :=
  (·.ty) <$> expectSome s!"no value v{v}" fr.body.values[v]?

/-- The frame with `v` defined as `x`.  A temporary or a capability's representation made for
    `v` is made anew where its place is next named: MIR writes the value into the root's slot at
    every definition of `v`. -/
def define (fr : Frame) (v : ValueId) (x : Value) : InterpM ρ σ Frame :=
  if h : v < fr.env.size then
    let roots := (fr.roots.zip fr.body.roots).map fun (r, info) =>
      match info.kind with
      | .temporary source | .capabilityRepresentation source => if source == v then none else r
      | _ => r
    pure { fr with env := fr.env.set v (some x) h, roots }
  else malformed s!"definition of v{v}, which the body does not have"

def setRoot (fr : Frame) (root : RootId) (r : Ref) : InterpM ρ σ Frame :=
  if h : root < fr.roots.size then pure { fr with roots := fr.roots.set root (some r) h }
  else malformed s!"no root r{root}"

/-- The frame with the flag updates at `point` applied. -/
def applyFlags (fr : Frame) (point : DropPoint) : InterpM ρ σ Frame :=
  match fr.body.drops with
  | none => pure fr
  | some drops => do
    let flags ← drops.updates.foldlM (init := fr.flags) fun flags update =>
      if update.«at» == point then
        if h : update.flag < flags.size then pure (flags.set update.flag update.initialized h)
        else malformed s!"no drop flag {update.flag}"
      else pure flags
    pure { fr with flags }

/-- The frame after the statement it is at. -/
def next (fr : Frame) : InterpM ρ σ Frame := do
  let statement ← expectSome "no statement to finish"
    (fr.body.blocks[fr.block]? >>= (·.statements[fr.stmt]?))
  let fr ← fr.applyFlags (.after statement.id)
  pure { fr with stmt := fr.stmt + 1, callResults := #[] }

end Frame

def unitValue : Value := .agg #[]

/-- The value of a type that holds no data, such as the root object `Evm`. -/
def emptyValue (prog : Program) : Nat → TypeId → InterpM ρ σ Value
  | 0, _ => malformed "type nesting"
  | fuel + 1, ty => do
    let info ← typeInfo prog ty
    match info.kind with
    | .item => pure .item
    | .tuple fields | .closure fields =>
      .agg <$> fields.mapM (emptyValue prog fuel)
    | .struct fields => .agg <$> fields.mapM (emptyValue prog fuel ·.ty)
    | _ => unsupported s!"a value of {info.name} that holds no data"

/-- `v` where a value of `ty` is expected: an access is a reference, so a value passed for an
    access is put in a fresh cell (the IR passes a scalar by value where its callee takes a
    view of it). -/
def materialize (prog : Program) (ty : TypeId) (v : Value) : InterpM ρ σ Value := do
  match (← typeInfo prog ty).kind, v with
  | .capability .., .ref _ => pure v
  | .capability .., v => pure (.ref (.cell (← newCell (some v)) []))
  | _, v => pure v

/-- The part `step` reaches of the value `v`. -/
def projectValue (fr : Frame) (v : Value) (step : Step) : InterpM ρ σ Value := do
  match v, step with
  | .agg fields, .field i => expectSome s!"no field {i}" fields[i]?
  | .variant idx fields, .variantField variant i =>
    if idx == variant then expectSome s!"no field {i} of variant {variant}" fields[i]?
    else malformed s!"a value of variant {idx} projected as variant {variant}"
  | .agg elems, .index index => do
    let i ← indexValue index
    expectSome s!"no element {i}" elems[i]?
  | _, .entry _ => unsupported "entry of a value"
  | v, step => malformed s!"step {repr step} of {repr v}"
where
  indexValue : Index → InterpM ρ σ Nat
    | .const i => pure i
    | .value v => do
      match ← fr.value v with
      | .int n => if n ≥ 0 then pure n.toNat else malformed "negative index"
      | _ => malformed "index of no integer"

def indexNat (fr : Frame) : Index → InterpM ρ σ Nat
  | .const i => pure i
  | .value v => do
    match ← fr.value v with
    | .int n => if n ≥ 0 then pure n.toNat else malformed "negative index"
    | _ => malformed "index of no integer"

/-- A host reference re-rooted in the state space values of `ty` are pinned to. -/
def pinRef (prog : Program) (ty : TypeId) : Ref → Ref
  | .host space addr lane => .host (pinnedSpace prog ty space) addr lane
  | r => r

/-- The reference to the part `step` reaches of a value of `ty` at `r`, and the part's type. -/
def refStep (prog : Program) (fr : Frame) (r : Ref) (ty : TypeId) (step : Step) :
    InterpM ρ σ (Ref × TypeId) := do
  let part ← stepTy prog ty step
  let info ← typeInfo prog ty
  let r' ← match r with
    | .cell id path =>
      let cellStep ← match step with
        | .field i => pure (CellStep.field i)
        | .variantField v i => pure (CellStep.variant v i)
        | .index index => CellStep.index <$> indexNat fr index
        | .entry _ => unsupported "entry of a cell"
      pure (Ref.cell id (path ++ [cellStep]))
    | .host space addr lane =>
      match space with
      | .storage | .transient =>
        match step with
        | .field i =>
          match newtype? info with
          -- The field of a newtype lies where the newtype does: in the newtype's lane if that
          -- is partial, and otherwise in its own (`mir::runtime::place::field_path_lane`).
          | some (width, _) =>
            let own : Lane := ⟨0, width, false,
              (info.storage.map (·.fieldLanes)) == some #[true]⟩
            pure (Ref.host space addr (some (match lane with
              | some l => if l.partial then l else own
              | none => own)))
          | none => do
            let placements ← expectSome s!"storage placements of {info.name}"
              (info.storage.bind (·.fields))
            let p ← expectSome s!"no field {i} of {info.name}" placements[i]?
            pure (Ref.host space ((addr + p.slot) % wordMod) (placementLane p))
        | .variantField v i => do
          let .enum variants := info.kind | malformed s!"variant of {info.name}"
          let variant ← expectSome s!"no variant {v}" variants[v]?
          let slot ← (variant.fields.extract 0 i).foldlM (init := 1) fun slot fieldTy => do
            pure (slot + (← expectSome "storage layout" ((← typeInfo prog fieldTy).storage)).slots)
          pure (Ref.host space ((addr + slot) % wordMod) none)
        | .index index => do
          let n ← indexNat fr index
          let stride := (← expectSome "storage layout" ((← typeInfo prog part).storage)).slots
          pure (Ref.host space ((addr + n * stride) % wordMod) none)
        | .entry _ => malformed "an entry step outside `walkPlace`"
      | _ =>
        let layout ← memLayout info
        match step, layout.offsets with
        | .field i, some (.product (some offsets)) => do
          let off ← expectSome s!"no field {i} of {info.name}" offsets[i]?
          pure (Ref.host space ((addr + off) % wordMod) none)
        | .variantField v i, some (.enum _ payload (some offsets)) => do
          let off ← expectSome s!"no field {i} of variant {v}" (offsets[v]?.bind (·[i]?))
          pure (Ref.host space ((addr + payload + off) % wordMod) none)
        | .index index, _ => do
          let n ← indexNat fr index
          let stride := (← memLayout (← typeInfo prog part)).size
          pure (Ref.host space ((addr + n * stride) % wordMod) none)
        | _, _ => unsupported s!"step {repr step} of {info.name} in {repr space}"
    | .entryLane space slot offset get set elementTy path => do
      let cellStep ← match step with
        | .field i => pure (CellStep.field i)
        | .variantField v i => pure (CellStep.variant v i)
        | .index index => CellStep.index <$> indexNat fr index
        | .entry _ => malformed "an entry step outside `walkPlace`"
      pure (Ref.entryLane space slot offset get set elementTy (path ++ [cellStep]))
  pure (pinRef prog part r', part)

/-- The value the next call of the statement in progress returns: a statement that locates an
    entry of a collection, reads or writes an element a collection packs into a lane, or
    destroys a value makes calls in the middle of its work.  The frame holds the results of the
    calls the statement has made; a call it has not made yet stops the statement
    (`SpecError.pendingCall`), the machine makes it, and the statement is done again from its
    start, with the interpreter's state as it was before.  Everything a statement does before
    its last call is a read, so doing it again changes nothing. -/
def callFor (fr : Frame) (func : FuncId) (args : Array Value) : InterpM ρ σ Value := do
  let s ← get
  set { s with calls := s.calls + 1 }
  match fr.callResults[s.calls]? with
  | some v => pure v
  | none => throwThe SpecError (.pendingCall func args)

/-- Below a capability target whose carrier holds several accesses, the first steps select one
    of them: the access, its type, and the steps left. -/
def selectAccess (prog : Program) (fr : Frame) :
    Value → TypeId → List Step → InterpM ρ σ (Value × TypeId × List Step)
  | v, ty, [] => pure (v, ty, [])
  | v, ty, step :: more => do
    match (← typeInfo prog ty).kind with
    | .capability .. => pure (v, ty, step :: more)
    | _ => selectAccess prog fr (← projectValue fr v step) (← stepTy prog ty step) more

/-- The element at `key` of the collection of type `ty` at `r`: where the collection's
    `StateIndex::locate`, called with the collection, its own slot and the key, puts it, in the
    space the collection keeps its elements in (MIR's `lower_entry`). -/
def entryRef (prog : Program) (fr : Frame) (r : Ref) (ty : TypeId) (key : ValueId) :
    InterpM ρ σ (Ref × TypeId) := do
  let entry ← expectSome s!"f{fr.func}: no entry location for type {ty}"
    (fr.body.entries.find? (·.collection == ty))
  let .host space slot _ := r | malformed "an entry of a collection outside contract state"
  let location ← callFor fr entry.locate #[.ref r, .int slot, ← fr.value key]
  let .agg #[.int at_, .int offset] := location | malformed "a location of no slot and offset"
  let space := entry.space.getD space
  let r := match entry.codec with
    | some codec => Ref.entryLane space at_.toNat offset.toNat codec.get codec.set entry.entryTy []
    | none => Ref.host space at_.toNat none
  pure (pinRef prog entry.entryTy r, entry.entryTy)

def walkPlace (prog : Program) (fr : Frame) : Ref → TypeId → List Step → InterpM ρ σ (Ref × TypeId)
  | r, ty, [] => pure (r, ty)
  | r, ty, .entry key :: more => do
    let (r, ty) ← entryRef prog fr r ty key
    walkPlace prog fr r ty more
  | r, ty, step :: more => do
    let (r, ty) ← refStep prog fr r ty step
    walkPlace prog fr r ty more

/-- The location `place` names, and the frame with any root it initializes. -/
def resolvePlace (prog : Program) (fr : Frame) (place : Place) : InterpM ρ σ (Ref × Frame) := do
  let (base, ty, fr, rest) ← match place.base with
    | .root root => do
      let info ← expectSome s!"no root r{root}" fr.body.roots[root]?
      match fr.roots[root]? with
      | some (some r) => pure (pinRef prog info.ty r, info.ty, fr, place.path.toList)
      | some none =>
        -- A temporary, or a capability's representation: addressable storage initialized,
        -- where the body first names it, from the value it is made for.
        let source ← match info.kind with
          | .temporary value | .capabilityRepresentation value => pure value
          | _ => malformed s!"root r{root} names no location"
        let cell ← newCell (some (← fr.value source))
        let r := Ref.cell cell []
        pure (r, info.ty, ← fr.setRoot root r, place.path.toList)
      | none => malformed s!"no root r{root}"
    | .capabilityTarget carrier => do
      let (v, ty, rest) ← selectAccess prog fr (← fr.value carrier) (← fr.valueTy carrier)
        place.path.toList
      let .capability _ target := (← typeInfo prog ty).kind
        | malformed "capability target of no access"
      let .ref r := v | malformed s!"access that is no reference: {repr v}"
      pure (pinRef prog target r, target, fr, rest)
    | .deref pointer => do
      let .ptr addr ← fr.value pointer | malformed "deref of no pointer"
      let .ptr pointee space := (← typeInfo prog (← fr.valueTy pointer)).kind
        | malformed "deref of a value of no pointer type"
      pure (Ref.host space addr none, pointee, fr, place.path.toList)
  let (r, _) ← walkPlace prog fr base ty rest
  pure (r, fr)

/-- The value of type `ty` at `r`; an element a collection packs is its codec's `get` of the
    word it lies in. -/
def loadAt (prog : Program) (host : Host ρ σ) (fr : Frame) (r : Ref) (ty : TypeId) :
    InterpM ρ σ Value :=
  match r with
  | .entryLane space slot offset get _ _ path => do
    let element ← callFor fr get #[.int (← stateRead host space slot), .int offset]
    expect (element.get path)
  | r => loadRef prog host r ty

/-- Store `v` of type `ty` at `r`; an element a collection packs is stored as the word its
    codec's `set` returns. -/
def storeAt (prog : Program) (host : Host ρ σ) (fr : Frame) (r : Ref) (ty : TypeId) (v : Value) :
    InterpM ρ σ Unit :=
  match r with
  | .entryLane space slot offset get set _ path => do
    let word := ← stateRead host space slot
    -- A part of the element is written into the element as it is.
    let element ← if path.isEmpty then pure v else do
      let element ← callFor fr get #[.int word, .int offset]
      expect (element.set path v)
    let .int word ← callFor fr set #[.int word, .int offset, element]
      | malformed "a lane codec's `set` returned no word"
    stateWrite host space slot word.toNat
  | r => storeRef prog host r ty v

/-- A lane a `mut` access to which is a copy. -/
def packedLane? : Ref → Bool
  | .host .storage _ (some l) | .host .transient _ (some l) => l.partial
  | _ => false

def storeBack (prog : Program) (host : Host ρ σ) (copy : LaneCopy) : InterpM ρ σ Unit := do
  storeRef prog host copy.loc copy.ty (← readCell copy.cell [])

/-- The lane copies a frame holds: those of the call it waits on, of its sessions and the frames
    suspended in them, and of its borrows. -/
def frameCopies : Nat → Frame → InterpM ρ σ (Array LaneCopy)
  | 0, _ => malformed "sessions nested deeper than the call stack's bound"
  | fuel + 1, fr => do
    let sessions ← fr.sessions.foldlM (init := #[]) fun acc (_, suspended, copies) => do
      pure (acc ++ (← frameCopies fuel suspended) ++ copies)
    pure (((fr.pending.map (·.copies)).getD #[]) ++ sessions ++ fr.borrows.map (·.2))

/-- Store back every lane copy held on the call stack, innermost frame first, and within a
    frame (with the sessions it holds, which MIR inlines into it) in the order the copies were
    made (`halts.rs` collects a body's held copies by local, in creation order): what a
    successful halt does before it halts.  A session's slide does not run. -/
def storeBackAll (prog : Program) (host : Host ρ σ) (m : Machine) : InterpM ρ σ Unit := do
  m.frames.forM fun fr => do
    let copies ← frameCopies (m.frames.length + 1024) fr
    (copies.qsort (·.cell < ·.cell)).forM (storeBack prog host)

/-- A value of `ty` with the one-field products around a scalar peeled off: the scalar's type
    and value. -/
def peelScalar (prog : Program) : Nat → TypeId → Value → InterpM ρ σ (TypeId × Value)
  | 0, _, _ => malformed "type nesting"
  | fuel + 1, ty, v => do
    let info ← typeInfo prog ty
    match fieldTys info, v with
    | some #[field], .agg #[x] => peelScalar prog fuel field x
    | _, v => pure (ty, v)

/-- A scalar of type `ty` as a host word: its bit pattern at 256 bits (a signed integer
    sign-extended); a one-field product as its field. -/
def toWord (prog : Program) (ty : TypeId) (v : Value) : InterpM ρ σ Nat := do
  match ← peelScalar prog (prog.types.size + 1) ty v with
  | (_, .int n) => pure (n % (wordMod : Int)).toNat
  | (_, .bool b) => pure (if b then 1 else 0)
  | (_, .ptr p) => pure p
  | (_, .word w) => pure w
  | (_, v) => malformed s!"word of {repr v}"

/-- A host word as a value of `ty`. -/
def ofWord (prog : Program) (ty : TypeId) (w : Nat) : InterpM ρ σ Value := do
  let info ← typeInfo prog ty
  match info.kind with
  | .int bits signed => pure (.int ((⟨bits, signed⟩ : IntTy).ofPattern w))
  | .bool => pure (.bool (w != 0))
  | .ptr .. => pure (.ptr w)
  | .string _ => pure (.word w)
  | _ =>
    match fieldTys info with
    | some #[field] => do pure (.agg #[← ofWord' field])
    | _ => malformed s!"word as {info.name}"
where
  ofWord' (field : TypeId) : InterpM ρ σ Value := do
    match (← typeInfo prog field).kind with
    | .int bits signed => pure (.int ((⟨bits, signed⟩ : IntTy).ofPattern w))
    | _ => malformed s!"word as a newtype of {field}"

/-- A scalar cast: an integer is kept if the target has it and wrapped otherwise; a `bool` is 0
    or 1, and an integer cast to `bool` is whether it is nonzero.  A one-field product casts as
    its field. -/
def castValue (prog : Program) : Nat → TypeId → TypeId → Value → InterpM ρ σ Value
  | 0, _, _, _ => malformed "type nesting"
  | fuel + 1, from_, to, v => do
    let fromInfo ← typeInfo prog from_
    let toInfo ← typeInfo prog to
    match fromInfo.kind, toInfo.kind, v with
    | .int .., .int bits signed, .int n => pure (.int ((⟨bits, signed⟩ : IntTy).wrap n))
    | .bool, .int .., .bool b => pure (.int (if b then 1 else 0))
    | .int .., .bool, .int n => pure (.bool (n != 0))
    | .bool, .bool, v => pure v
    | .string _, .int bits signed, .word w => pure (.int ((⟨bits, signed⟩ : IntTy).wrap w))
    | .int .., .string _, .int n => pure (.word (n % (wordMod : Int)).toNat)
    | .string _, .string _, v => pure v
    | _, _, .agg #[x] =>
      match fieldTys fromInfo with
      | some #[field] => castValue prog fuel field to x
      | _ => unsupported s!"cast from {fromInfo.name} to {toInfo.name} of {repr v}"
    | _, _, v =>
      match fieldTys toInfo with
      | some #[field] => do pure (.agg #[← castValue prog fuel from_ field v])
      | _ => unsupported s!"cast from {fromInfo.name} to {toInfo.name} of {repr v}"

/-- The zero of a type: the value a cleared place holds (`Clearable`). -/
def zeroValue (prog : Program) : Nat → TypeId → InterpM ρ σ Value
  | 0, _ => malformed "type nesting"
  | fuel + 1, ty => do
    let info ← typeInfo prog ty
    match info.kind with
    | .int .. => pure (.int 0)
    | .bool => pure (.bool false)
    | .ptr .. => pure (.ptr 0)
    | .string _ => pure (.word 0)
    | .item => pure .item
    | .array elem len => do pure (.agg (Array.replicate len (← zeroValue prog fuel elem)))
    | .tuple fields | .closure fields => .agg <$> fields.mapM (zeroValue prog fuel)
    | .struct fields => .agg <$> fields.mapM (zeroValue prog fuel ·.ty)
    | .enum variants => do
      let variant ← expectSome s!"an enum of no variants, {info.name}" variants[0]?
      .variant 0 <$> variant.fields.mapM (zeroValue prog fuel)
    | _ => malformed s!"zero of {info.name}"

/-- A reference as a borrow or view hands it out: a lane read and written with the rest of its
    slot is the whole slot (`lower_runtime.rs`'s `AddrOf` keeps only a partial lane). -/
def wholeRef : Ref → Ref
  | .host space addr (some l) => if l.partial then .host space addr (some l) else .host space addr none
  | r => r

/-- The bytes a byte constant's lower-case hex is. -/
def hexBytes (hex : String) : InterpM ρ σ (List Nat) := do
  let digit := fun (c : Char) =>
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
  let digits ← expectSome s!"byte constant `{hex}` is no hex" (hex.toList.mapM digit)
  if digits.length % 2 != 0 then malformed s!"byte constant `{hex}` has an odd length"
  let rec pairs : List Nat → List Nat
    | hi :: lo :: rest => (hi * 16 + lo) :: pairs rest
    | _ => []
  pure (pairs digits)

/-- A `DynString` literal: fresh memory holding its length word, then its bytes, padded to whole
    words; the string is its pointer, length and allocation size (MIR's
    `lower_dyn_string_literal`). -/
def dynStringLiteral (host : Host ρ σ) (bytes : List Nat) : InterpM ρ σ Value := do
  let size := 32 + (bytes.length + 31) / 32 * 32
  let ptr ← liftHost (host.alloc size)
  liftHost (host.memWrite ptr (natBytes bytes.length 32))
  if !bytes.isEmpty then
    liftHost (host.memWrite (ptr + 32) ⟨(bytes.map (·.toUInt8)).toArray⟩)
  pure (.agg #[.ptr ptr, .int bytes.length, .int size])

/-- The value of a constant. -/
def constValue (prog : Program) : ConstValue → InterpM ρ σ Value
  | .unit => pure unitValue
  | .bool _ b => pure (.bool b)
  | .int ty n => do
    match intTy? prog ty with
    | some t => if t.fits n.val then pure (.int n.val) else malformed s!"constant {n.val} out of range"
    | none =>
      match (← typeInfo prog ty).kind with
      | .string _ => pure (.word n.val.toNat)
      | _ => malformed "integer constant of no integer type"
  | .bytes ty hex => do
    let info ← typeInfo prog ty
    let bytes ← hexBytes hex
    match info.kind with
    | .string _ =>
      if bytes.length ≤ 32 then pure (.word (bytes.foldl (fun w b => w * 256 + b) 0))
      else malformed "string constant longer than a word"
    -- A byte array constant: one `u8` per byte.
    | .array _ len =>
      if bytes.length == len then pure (.agg (bytes.map fun (b : Nat) => Value.int (b : Int)).toArray)
      else malformed s!"byte array constant of {bytes.length} bytes for {info.name}"
    | _ => unsupported s!"byte constant of type {info.name}"
  | .tuple _ elems | .struct _ elems | .array _ elems => do
    pure (.agg (← elems.attach.mapM fun ⟨e, _⟩ => constValue prog e))
  | .enum _ variant fields => do
    pure (.variant variant (← fields.attach.mapM fun ⟨e, _⟩ => constValue prog e))

def enumValue (prog : Program) (host : Host ρ σ) (fr : Frame) (operand : Operand) :
    InterpM ρ σ Value := do
  let v ← fr.value operand.value
  match (← typeInfo prog (← fr.valueTy operand.value)).kind, v with
  | .capability _ target, .ref r => loadRef prog host r target
  | _, v => pure v

def binaryValue (prog : Program) (ty : TypeId) (op : BinOp) (a b : Value) :
    InterpM ρ σ Value := do
  match a, b, op with
  | .int x, .int y, .comp c => pure (.bool (IntTy.compare c x y))
  | .int x, .int y, op => .int <$> liftOp ((← intTyOf prog ty).arith op x y)
  | .bool x, .bool y, .bitAnd => pure (.bool (x && y))
  | .bool x, .bool y, .bitOr => pure (.bool (x || y))
  | .bool x, .bool y, .bitXor | .bool x, .bool y, .comp .notEq => pure (.bool (x != y))
  | .bool x, .bool y, .comp .eq => pure (.bool (x == y))
  | .word x, .word y, .comp c => pure (.bool (IntTy.compare c x y))
  | a, b, op => unsupported s!"operator {repr op} on {repr a} and {repr b}"

def unaryValue (prog : Program) (ty : TypeId) (op : UnOp) (a : Value) : InterpM ρ σ Value := do
  match op, a with
  | .not, .bool b => pure (.bool !b)
  | .neg mode, .int n => .int <$> liftOp ((← intTyOf prog ty).neg mode n)
  | .bitNot, .int n => pure (.int ((← intTyOf prog ty).bitNot n))
  | op, a => unsupported s!"operator {repr op} on {repr a}"

/-- The return data of a failed `assert!` with a message: Solidity's `Error(string)`. -/
def assertData (msg : String) : ByteArray :=
  let bytes := msg.toUTF8
  ⟨#[0x08, 0xc3, 0x79, 0xa0]⟩ ++ natBytes 32 32 ++ natBytes bytes.size 32 ++ bytes
    ++ ⟨Array.replicate ((32 - bytes.size % 32) % 32) 0⟩

/-- A call of a callee without a body. -/
def intrinsic (prog : Program) (host : Host ρ σ) (m : Machine) (kind : IntrinsicKind)
    (params : Array TypeId) (result : TypeId) (tyArgs : Array TypeId) (args : Array Value) :
    InterpM ρ σ Value := do
  if params.size != args.size then
    malformed s!"a callee without a body of {params.size} parameters given {args.size} arguments"
  let accessArgs := args
  -- A callee the compiler implements takes a view of a scalar as the scalar.
  let typed ← (params.zip args).mapM fun (param, arg) => do
    match (← typeInfo prog param).kind, arg with
    | .capability _ target, .ref r => pure (target, ← loadRef prog host r target)
    | .capability _ target, arg => pure (target, arg)
    | _, arg => pure (param, arg)
  let (params, args) := (typed.map (·.1), typed.map (·.2))
  let word := fun (i : Nat) => do
    toWord prog (← expectSome "builtin parameter" params[i]?)
      (← expectSome "builtin argument" args[i]?)
  let res := fun (w : Nat) => ofWord prog result w
  let mem := fun (addr len : Nat) => liftHost (host.memRead addr len)
  let param0 ← expectSome "parameter" (params[0]? <|> some result)
  match kind with
  | .bitcast => castValue prog (prog.types.size + 1) param0 result (← expectSome "argument" args[0]?)
  | .numeric op =>
    match op, args with
    | .binary op, #[a, b] => binaryValue prog param0 op a b
    | .unary op, #[a] => unaryValue prog param0 op a
    | .saturating op, #[.int a, .int b] => pure (.int ((← intTyOf prog param0).saturating op a b))
    | op, _ => unsupported s!"numeric intrinsic {repr op}"
  | .contractMetadata kind (some contract) => do
    let (offset, len) ← match ← liftHost (host.initCodeRegion contract) with
      | some region => pure region
      | none => unsupported s!"the creation code of `{contract}` on this host"
    res (match kind with
      | .initCodeOffset => offset
      | .initCodeLen => len)
  | .contractMetadata _ none => malformed "contract metadata of an unnamed contract"
  | .builtin name =>
    match name with
    | .Malloc | .TryMalloc => res (← liftHost (host.alloc (← word 0)))
    -- EVM memory is never reclaimed, and a forgotten value is not destroyed.
    | .Free | .Forget => pure unitValue
    | .Mload => res (bytesNat (← mem (← word 0) 32))
    | .Mstore => do liftHost (host.memWrite (← word 0) (natBytes (← word 1) 32)); pure unitValue
    | .Mstore8 => do liftHost (host.memWrite (← word 0) (natBytes (← word 1) 1)); pure unitValue
    | .Mcopy => do
      let bytes ← mem (← word 1) (← word 2)
      liftHost (host.memWrite (← word 0) bytes); pure unitValue
    | .ZeroMem => do
      liftHost (host.memWrite (← word 0) ⟨Array.replicate (← word 1) 0⟩); pure unitValue
    | .ReadPaddedWord => do
      let bytes ← mem (← word 0) (min (← word 1) 32)
      res (bytesNat (bytes ++ ⟨Array.replicate (32 - bytes.size) 0⟩))
    | .Msize => res (← liftHost (host.ctx .msize))
    | .Sload | .SloadHashed => res (← liftHost (host.sload (← word 0)))
    | .Sstore | .SstoreHashed => do liftHost (host.sstore (← word 0) (← word 1)); pure unitValue
    | .CallDataLoad => res (bytesNat (← liftHost (host.callDataRead (← word 0) 32)))
    | .CallDataSize => res (← liftHost (host.ctx .callDataSize))
    | .CallDataCopy => do
      let bytes ← liftHost (host.callDataRead (← word 1) (← word 2))
      liftHost (host.memWrite (← word 0) bytes); pure unitValue
    | .CodeSize => res (← liftHost (host.ctx .codeSize))
    | .CodeCopy => do
      let bytes ← liftHost (host.codeRead (← word 1) (← word 2))
      liftHost (host.memWrite (← word 0) bytes); pure unitValue
    | .ReturnDataSize => res (← liftHost (host.ctx .returnDataSize))
    | .ReturnDataCopy => do
      let bytes ← liftHost (host.returnDataRead (← word 1) (← word 2))
      liftHost (host.memWrite (← word 0) bytes); pure unitValue
    | .ExtCodeSize => res (← liftHost (host.extCodeSize (← word 0)))
    | .ExtCodeHash => res (← liftHost (host.extCodeHash (← word 0)))
    | .Keccak256 => res (← liftHost (host.keccak256 (← mem (← word 0) (← word 1))))
    | .AddMod => do
      let (a, b, n) := (← word 0, ← word 1, ← word 2)
      res (if n = 0 then 0 else (a + b) % n)
    | .MulMod => do
      let (a, b, n) := (← word 0, ← word 1, ← word 2)
      res (if n = 0 then 0 else (a * b) % n)
    | .Byte => do
      let (i, x) := (← word 0, ← word 1)
      res (if i < 32 then x / 256 ^ (31 - i) % 256 else 0)
    | .SignExtend => do
      let b ← word 0
      let x ← word 1
      if b < 31 then
        let bits := 8 * (b + 1)
        let low := x % 2 ^ bits
        res (if low ≥ 2 ^ (bits - 1) then wordMod - 2 ^ bits + low else low)
      else res x
    -- EVM memory is big-endian, so an integer is its own big-endian representation.
    | .BlackBox => expectSome "argument" args[0]?
    | .ToBigEndian | .FromBigEndian =>
      if prog.target.name == "evm" then expectSome "argument" args[0]?
      else unsupported s!"byte order on target {prog.target.name}"
    | .ToLittleEndian | .FromLittleEndian =>
      if prog.target.name == "evm" then do
        let .int n ← expectSome "argument" args[0]? | malformed "swap of no integer"
        pure (.int ((← intTyOf prog param0).swapBytes n))
      else unsupported s!"byte order on target {prog.target.name}"
    | .SwapBytes => do
      let .int n ← expectSome "argument" args[0]? | malformed "swap of no integer"
      pure (.int ((← intTyOf prog param0).swapBytes n))
    | .LeadingZeros => do
      let .int n ← expectSome "argument" args[0]? | malformed "bits of no integer"
      res ((← intTyOf prog param0).leadingZeros n)
    | .TrailingZeros => do
      let .int n ← expectSome "argument" args[0]? | malformed "bits of no integer"
      res ((← intTyOf prog param0).trailingZeros n)
    | .Address => res (← liftHost (host.ctx .address))
    | .Caller => res (← liftHost (host.ctx .caller))
    | .CallValue => res (← liftHost (host.ctx .callValue))
    | .Origin => res (← liftHost (host.ctx .origin))
    | .GasPrice => res (← liftHost (host.ctx .gasPrice))
    | .CoinBase => res (← liftHost (host.ctx .coinBase))
    | .Timestamp => res (← liftHost (host.ctx .timestamp))
    | .Number => res (← liftHost (host.ctx .number))
    | .PrevRandao => res (← liftHost (host.ctx .prevRandao))
    | .GasLimit => res (← liftHost (host.ctx .gasLimit))
    | .ChainId => res (← liftHost (host.ctx .chainId))
    | .BaseFee => res (← liftHost (host.ctx .baseFee))
    | .SelfBalance => res (← liftHost (host.ctx .selfBalance))
    | .BlobBaseFee => res (← liftHost (host.ctx .blobBaseFee))
    | .Gas => res (← liftHost (host.ctx .gas))
    | .Balance => res (← liftHost (host.balance (← word 0)))
    | .BlockHash => res (← liftHost (host.blockHash (← word 0)))
    | .BlobHash => res (← liftHost (host.blobHash (← word 0)))
    | .Log0 | .Log1 | .Log2 | .Log3 | .Log4 => do
      let topics ← (List.range (args.size - 2)).toArray.mapM (word <| · + 2)
      liftHost (host.log topics (← mem (← word 0) (← word 1)))
      pure unitValue
    -- The hash of the words, each as 32 big-endian bytes, in order.
    | .IntrinsicKeccakWords => do
      let .agg words ← expectSome "argument" args[0]? | malformed "keccak of no array of words"
      let bytes ← words.foldlM (init := ByteArray.empty) fun bytes w => do
        let .int n := w | malformed "keccak of a word that is no integer"
        pure (bytes ++ natBytes n.toNat 32)
      res (← liftHost (host.keccak256 bytes))
    -- An implementation-defined constant: whether the target destroys a value of the type.
    | .NeedsDrop => do
      let ty ← expectSome "needs_drop without a type argument" tyArgs[0]?
      pure (.bool (← typeInfo prog ty).needsDrop)
    | .PtrOffsetBytes => res (((← word 0) + (← word 1)) % wordMod)
    | .PtrEq => pure (.bool ((← word 0) == (← word 1)))
    | .Revert => liftHost (Fe.M.revert (← mem (← word 0) (← word 1)))
    | .RevertEmpty => liftHost (Fe.M.revert ByteArray.empty)
    | .ReturnData => do
      let data ← mem (← word 0) (← word 1)
      storeBackAll prog host m
      liftHost (Fe.M.stop data)
    | .Stop => do
      storeBackAll prog host m
      liftHost (Fe.M.stop ByteArray.empty)
    | .Panic | .Todo => liftHost (Fe.M.fail .trap)
    | .Call | .StaticCall | .StaticCallPrecompile | .DelegateCall => do
      let kind : CallKind := match name with
        | .Call => .call
        | .StaticCall => .staticCall
        | .StaticCallPrecompile => .staticCallPrecompile
        | _ => .delegateCall
      let words ← (List.range args.size).toArray.mapM word
      match ← liftHost (host.messageCall kind words) with
      | some success => res success
      | none => unsupported s!"message calls on this host"
    | .Create | .Create2 => do
      let kind : CreateKind := if name == .Create then .create else .create2
      let words ← (List.range args.size).toArray.mapM word
      match ← liftHost (host.createAccount kind words) with
      | some address => res address
      | none => unsupported s!"creation on this host"
    | .SelfDestruct => do
      match ← liftHost (host.selfDestruct (← word 0)) with
      | some () =>
        storeBackAll prog host m
        liftHost (Fe.M.stop ByteArray.empty)
      | none => unsupported s!"self-destruct on this host"
    | .ExtCodeCopy => do
      let bytes ← liftHost (host.extCodeRead (← word 0) (← word 2) (← word 3))
      liftHost (host.memWrite (← word 1) bytes); pure unitValue
    -- EVM memory is never reclaimed, so a resize is a fresh allocation and a copy of the
    -- bytes in use.
    -- `clear` zeroes a place: its slots, its lane, its bytes, or the value a cell holds.
    | .Clear => do
      let (.ref r, some param) := (accessArgs[0]?.getD unitValue, params[0]?)
        | malformed "clear of no access"
      let zero ← zeroValue prog (prog.types.size + 1) param
      match r with
      | .host space slot none =>
        match space with
        | .storage | .transient => do
          let slots := (← expectSome "storage layout" (← typeInfo prog param).storage).slots
          (List.range slots).forM fun i => stateWrite host space ((slot + i) % wordMod) 0
        | .memory => do
          let size := (← memLayout (← typeInfo prog param)).size
          liftHost (host.memWrite slot ⟨Array.replicate size 0⟩)
        | space => malformed s!"clear of a place in {repr space}"
      | .entryLane .. => unsupported "clear of an element a collection packs into a lane"
      | r => storeRef prog host r param zero
      pure unitValue
    | .Realloc | .TryRealloc => do
      let ptr ← liftHost (host.alloc (← word 2))
      liftHost (host.memWrite ptr (← mem (← word 0) (← word 1)))
      res ptr
    | .PanicCode => liftHost (Fe.M.panic (← word 0))
    | name => unsupported s!"builtin {repr name} (type arguments {tyArgs})"

/-- The value an expression other than a call defines, and the frame after it. -/
def evalExpr (prog : Program) (host : Host ρ σ) (fr : Frame) (result : ValueId) (expr : Expr) :
    InterpM ρ σ (Value × Frame) := do
  match expr with
  | .forward src => pure (← fr.value src.value, fr)
  | .projectValue value path => do
    let v ← path.foldlM (projectValue fr) (← fr.value value.value)
    pure (v, fr)
  | .load place _ => do
    let (r, fr) ← resolvePlace prog fr place
    pure (← loadAt prog host fr r place.ty, fr)
  | .borrow place kind _ => do
    let (r, fr) ← resolvePlace prog fr place
    if kind == .mut && packedLane? r then
      let cell ← newCell (some (← loadRef prog host r place.ty))
      let copy : LaneCopy := ⟨cell, r, place.ty⟩
      pure (.ref (.cell cell []), { fr with borrows := fr.borrows.push (result, copy) })
    else pure (.ref (wholeRef r), fr)
  | .makeView place _ => do
    let (r, fr) ← resolvePlace prog fr place
    pure (.ref (wholeRef r), fr)
  | .const constant =>
    match constant with
    | .value (.bytes ty hex) | .description (.bytes ty hex) | .evidence (.bytes ty hex) => do
      if (← typeInfo prog ty).dynString then pure (← dynStringLiteral host (← hexBytes hex), fr)
      else pure (← constValue prog (.bytes ty hex), fr)
    | .value v | .description v | .evidence v => pure (← constValue prog v, fr)
    -- A constant is the value the compiler evaluates it to.
    | .ref _ _ (some v) => pure (← constValue prog v, fr)
    | .ref func _ none => unsupported s!"constant f{func} the compiler does not evaluate"
    | _ => unsupported s!"constant {repr constant}"
  | .unary op value =>
    pure (← unaryValue prog (← fr.valueTy value.value) op (← fr.value value.value), fr)
  | .binary op lhs rhs => do
    let v ← binaryValue prog (← fr.valueTy lhs.value) op (← fr.value lhs.value)
      (← fr.value rhs.value)
    pure (v, fr)
  | .pointerCast value to => do
    let v ← fr.value value.value
    match v, (← typeInfo prog to).kind with
    | .ptr p, .ptr .. => pure (.ptr p, fr)
    | .ptr p, .int bits signed => pure (.int ((⟨bits, signed⟩ : IntTy).wrap p), fr)
    | .int n, .ptr .. => pure (.ptr (n % (wordMod : Int)).toNat, fr)
    | v, _ => malformed s!"pointer cast of {repr v}"
  | .scalarCast value to => do
    let v ← castValue prog (prog.types.size + 1) (← fr.valueTy value.value) to
      (← fr.value value.value)
    pure (v, fr)
  | .arrayRepeat ty value => do
    let .array _ len := (← typeInfo prog ty).kind | malformed "array repeat of no array"
    pure (.agg (Array.replicate len (← fr.value value.value)), fr)
  | .aggregateMake _ fields => pure (.agg (← fields.mapM (fr.value ·.value)), fr)
  | .enumMake _ variant fields => pure (.variant variant (← fields.mapM (fr.value ·.value)), fr)
  | .getEnumTag value => do
    let .variant tag _ ← enumValue prog host fr value | malformed "tag of no enum value"
    pure (.int tag, fr)
  | .isEnumVariant value variant => do
    let .variant tag _ ← enumValue prog host fr value | malformed "variant of no enum value"
    pure (.bool (tag == variant), fr)
  | .structuralRepack .. => unsupported "structural repack"
  | .codeRegionRef _ | .codeRegionOffset _ | .codeRegionLen _ => unsupported "code region"
  | .call .. => malformed "a call evaluated as an expression"

/-- Where contract field `field` lies: its slot, and its lane if that is partial, in storage or
    transient storage; at run time, an immutable field's word in the code's tail. -/
def fieldRef (prog : Program) (host : Host ρ σ) (field : Nat) : InterpM ρ σ Ref := do
  let field ← expectSome s!"no contract field {field}" prog.contract.fields[field]?
  match field.space with
  | .storage | .transient =>
    let lane := field.lane.bind fun lane =>
      if lane.partial then some ⟨lane.offset, lane.width, lane.shared, true⟩ else none
    pure (Ref.host field.space field.slot.val.toNat lane)
  | .code => do
    let size ← liftHost (host.ctx .codeSize)
    let at_ := (size + wordMod - (prog.contract.codeSlotCount - field.slot.val.toNat) * 32) % wordMod
    pure (Ref.host .code at_ none)
  | space => unsupported s!"contract field {field.name} in {repr space}"

/-- The frame of a call of the body of `func` on `args`, with `effects` the places of the
    caller's effect arguments by provider. -/
def enter (prog : Program) (host : Host ρ σ) (func : FuncId) (args : Array Value)
    (effects : Array (Nat × Ref)) : InterpM ρ σ Frame := do
  let f ← expectSome s!"no function f{func}" prog.funcs[func]?
  let .body _ _ _ _ body := f.kind | malformed s!"{f.name} has no body"
  if body.paramCount != args.size then
    malformed s!"{f.name} takes {body.paramCount} arguments, given {args.size}"
  let effect := fun (provider : Nat) =>
    expectSome s!"{f.name}: no effect argument for provider {provider}"
      ((effects.find? (·.1 == provider)).map (·.2))
  -- An effect is the place the caller's effect argument names, whatever the provider's source:
  -- MIR passes every effect as a reference (a copy, for a packed lane a `mut` effect takes).
  -- The verifier makes a call give every effect its callee requires, and the entry code gives
  -- the contract fields an arm or `init` provides (`entryEffects`).
  let roots ← body.roots.mapM fun root => do
    match root.kind with
    | .localSlot _ | .paramPlace _ => some <$> (Ref.cell · []) <$> newCell none
    | .provider binding =>
      match binding.source with
      | .usesParam _ | .contractField _ => some <$> effect binding.provider
      -- The root object holds no data: the caller's, or a fresh one.
      | .rootProvider =>
        match effects.find? (·.1 == binding.provider) with
        | some (_, r) => pure (some r)
        | none => some <$> (Ref.cell · []) <$>
            newCell (some (← emptyValue prog (prog.types.size + 1) root.ty))
    | .temporary _ | .capabilityRepresentation _ => pure none
  let fr : Frame := {
    func, body, block := body.entry, stmt := 0,
    env := Array.replicate body.values.size none, roots, borrows := #[], pending := none,
    sessions := #[], flags := (body.drops.map (·.flags)).getD #[] }
  let fr ← fr.applyFlags (.blockStart body.entry)
  body.inputs.foldlM (init := fr) fun fr input => do
    let ty ← match input.target with
      | .value v => fr.valueTy v
      | .root r => (·.ty) <$> expectSome "root" body.roots[r]?
    let v ← match input.input with
      | .param index _ sessionCopy => do
        let arg ← expectSome s!"{f.name}: no argument {index}" args[index]?
        -- A projection holds a copy of a snapshot view parameter for its session
        -- (`binding_is_session_copy`), unless the argument lies in code or calldata, which
        -- nothing writes.
        match arg, sessionCopy with
        | .ref (.host .code ..), _ | .ref (.host .calldata ..), _ => pure arg
        | .ref r, true => do
          let .capability _ target := (← typeInfo prog ty).kind
            | malformed "session copy of no view"
          pure (.ref (.cell (← newCell (some (← loadRef prog host r target))) []))
        | arg, _ => pure arg
      | .effect provider => loadRef prog host (← effect provider) ty
    match input.target with
    | .value value => fr.define value (← materialize prog ty v)
    | .root root => do
      let some (some (Ref.cell cell [])) := fr.roots[root]? | malformed "input root with no cell"
      writeCell cell [] (← materialize prog ty v)
      pure fr

/-- Jump to `target`, passing the successor's arguments as the block's parameters. -/
def jump (fr : Frame) (target : Successor) : InterpM ρ σ Frame := do
  let block ← expectSome s!"no block {target.block}" fr.body.blocks[target.block]?
  if block.params.size != target.args.size then
    malformed s!"block {target.block} takes {block.params.size} arguments, given {target.args.size}"
  let args ← target.args.mapM (fr.value ·.value)
  let fr ← (block.params.zip args).foldlM (init := fr) fun fr (param, arg) => fr.define param arg
  ({ fr with block := target.block, stmt := 0, callResults := #[] } : Frame).applyFlags
    (.blockStart target.block)

/-- Destroy `v` of type `ty`: nothing if the type has no drop glue; a call of its `Drop::drop`
    if it implements `Drop`, unless `fieldWise` (the destruction of a `Drop::drop`'s own `self`,
    whose `drop` is already running); otherwise each field of the struct or tuple, or of the
    variant the enum value is, in order. -/
def destroy (prog : Program) (fr : Frame) : Nat → TypeId → Value → Bool → InterpM ρ σ Unit
  | 0, _, _, _ => malformed "type nesting"
  | fuel + 1, ty, v, fieldWise => do
    let info ← typeInfo prog ty
    if !info.dropGlue then return
    match info.dropImpl, fieldWise with
    | some drop, false => do
      let _ ← callFor fr drop #[v]
    | _, _ =>
      match info.kind, v with
      | .enum variants, .variant tag fields => do
        let variant ← expectSome s!"no variant {tag} of {info.name}" variants[tag]?
        (← zipExact info.name variant.fields fields).forM fun (fieldTy, x) =>
          destroy prog fr fuel fieldTy x false
      | _, .agg xs => do
        let tys ← expectSome s!"drop of {info.name}" (fieldTys info)
        (← zipExact info.name tys xs).forM fun (fieldTy, x) =>
          destroy prog fr fuel fieldTy x false
      | _, _ => unsupported s!"drop of {info.name}"

/-- Whether a part of a value of `ty` along `path` has drop glue, and its type. -/
def partTy (prog : Program) (ty : TypeId) (path : Array DropStep) : InterpM ρ σ TypeId :=
  path.foldlM (init := ty) fun ty step => stepTy prog ty (match step with
    | .field f => .field f
    | .variant v f => .variantField v f
    | .index i => .index (.const i))

/-- The part of `v` along `path`, if `v` holds it: a variant's field is in a value of that
    variant only. -/
def dropPart (v : Value) : List DropStep → Option Value
  | [] => some v
  | .field f :: rest => match v with
    | .agg xs => xs[f]? >>= (dropPart · rest)
    | _ => none
  | .variant var f :: rest => match v with
    | .variant tag xs => if tag == var then xs[f]? >>= (dropPart · rest) else none
    | _ => none
  | .index i :: rest => match v with
    | .agg xs => xs[i]? >>= (dropPart · rest)
    | _ => none

/-- The work of one statement of the innermost frame. -/
def statementWork (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (statement : Statement) : InterpM ρ σ Machine := do
  match statement.kind with
  | .define result (.call _ callee args effectArgs) => do
    let f ← expectSome s!"no function f{callee}" prog.funcs[callee]?
    let argValues ← args.mapM (fr.value ·.value)
    match f.kind with
    | .intrinsic kind params resultTy tyArgs =>
      let v ← intrinsic prog host m kind params resultTy tyArgs argValues
      pure { m with frames := (← (← fr.define result v).next) :: rest }
    | .body .. => do
      -- Each effect argument is the place it names, all of them located first; a `mut` one on a
      -- packed lane is a copy of the lane, one for each place.
      let (refs, fr) ← effectArgs.foldlM (init := (#[], fr)) fun (refs, fr) arg => do
        let (r, fr) ← resolvePlace prog fr arg.place
        pure (refs.push r, fr)
      let (effects, copies) ← (effectArgs.zip refs).foldlM (init := (#[], #[]))
        fun ((effects : Array (Nat × Ref)), (copies : Array LaneCopy)) (arg, r) => do
          if arg.requiredMut && packedLane? r then
            match copies.find? (·.loc == r) with
            | some copy => pure (effects.push (arg.bindingIdx, Ref.cell copy.cell []), copies)
            | none =>
              let cell ← newCell (some (← loadRef prog host r arg.place.ty))
              pure (effects.push (arg.bindingIdx, Ref.cell cell []),
                copies.push ⟨cell, r, arg.place.ty⟩)
          else pure (effects.push (arg.bindingIdx, wholeRef r), copies)
      let callee ← enter prog host callee argValues effects
      let caller := { fr with pending := some ⟨.define result, copies⟩ }
      pure { m with frames := callee :: caller :: rest }
  | .define result expr => do
    let (v, fr) ← evalExpr prog host fr result expr
    pure { m with frames := (← (← fr.define result v).next) :: rest }
  | .store destination value => do
    let (r, fr) ← resolvePlace prog fr destination
    storeAt prog host fr r destination.ty (← fr.value value.value)
    pure { m with frames := (← fr.next) :: rest }
  | .end access =>
    match fr.sessions.find? (·.1 == access), fr.borrows.find? (·.1 == access) with
    -- The end of a session runs the projection's slide.
    | some (_, suspended, copies), _ =>
      let caller := { fr with
        sessions := fr.sessions.filter (·.1 != access), pending := some ⟨.slide, copies⟩ }
      pure { m with frames := suspended :: caller :: rest }
    | none, some (_, copy) => do
      storeBack prog host copy
      pure { m with frames := (← { fr with borrows := fr.borrows.filter (·.1 != access) }.next) :: rest }
    | none, none => pure { m with frames := (← fr.next) :: rest }
  | .checkIndex index array => do
    let n ← indexNat fr index
    let .array _ len := (← typeInfo prog array).kind | malformed "index check of no array"
    if n < len then pure { m with frames := (← fr.next) :: rest }
    else liftHost (Fe.M.panic 0x32)
  | .drop target => do
    let drops ← expectSome s!"f{fr.func}: a drop in a body without drop elaboration" fr.body.drops
    let parts ← (·.parts) <$> expectSome s!"f{fr.func}: no drop elaboration of statement {statement.id}"
      (drops.drops.find? (·.statement == statement.id))
    let ty ← match target with
      | .value v => fr.valueTy v
      | .place place => pure place.ty
    -- A part is destroyed if its type has drop glue and its flags say it is initialized.
    let live ← parts.filterM fun part => do
      let flagged ← part.flags.allM fun flag => expectSome s!"no drop flag {flag}" fr.flags[flag]?
      pure (flagged && (← typeInfo prog (← partTy prog ty part.path)).dropGlue)
    if live.isEmpty then return { m with frames := (← fr.next) :: rest }
    -- The value, read from its place if it lies in one.
    let (v, fr) ← match target with
      | .value v => do pure (← fr.value v, fr)
      | .place place => do
        let (r, fr) ← resolvePlace prog fr place
        pure (← loadAt prog host fr r place.ty, fr)
    -- Inside `Drop::drop`, destroying `self` whole destroys its fields.
    let ownSelf := match target with
      | .value v => fr.body.values[v]?.map (·.definition) == some (.entryParam 0)
      | .place place => place.path.isEmpty && match place.base with
        | .root root => fr.body.roots[root]?.map (·.kind) == some (.paramPlace 0)
        | _ => false
    let inDrop := match prog.funcs[fr.func]? with
      | some { kind := .body _ _ dropImpl _ _, .. } => dropImpl
      | _ => false
    live.forM fun part => do
      match dropPart v part.path.toList with
      | some x =>
        destroy prog fr (prog.types.size + 1) (← partTy prog ty part.path) x
          (ownSelf && inDrop && part.path.isEmpty)
      | none => pure ()
    pure { m with frames := (← fr.next) :: rest }

/-- Do one statement of the innermost frame.  If it needs a call's result it does not hold yet,
    make the call: the statement is done again when it returns. -/
def execStatement (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (statement : Statement) : InterpM ρ σ Machine := do
  modify fun s => { s with calls := 0 }
  tryCatchThe SpecError (statementWork prog host m fr rest statement) fun
  | .pendingCall func args => do
    let f ← expectSome s!"no function f{func}" prog.funcs[func]?
    match f.kind with
    | .intrinsic kind params resultTy tyArgs =>
      let v ← intrinsic prog host m kind params resultTy tyArgs args
      pure { m with frames := { fr with callResults := fr.callResults.push v } :: rest }
    | .body .. => do
      let callee ← enter prog host func args #[]
      pure { m with frames := callee :: { fr with pending := some ⟨.inner, #[]⟩ } :: rest }
  | e => throwThe SpecError e

/-- Do one terminator of the innermost frame: the machine after it, or the value the outermost
    frame returns. -/
def execTerminator (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (terminator : Terminator) : InterpM ρ σ (Machine ⊕ Value) := do
  match terminator with
  | .goto target => pure (.inl { m with frames := (← jump fr target) :: rest })
  | .branch cond thenTarget elseTarget => do
    let .bool b ← fr.value cond.value | malformed "branch on no bool"
    pure (.inl { m with frames := (← jump fr (if b then thenTarget else elseTarget)) :: rest })
  | .matchEnum value _ cases default => do
    let .variant tag _ ← enumValue prog host fr value | malformed "match on no enum value"
    let target ← expectSome s!"no case for variant {tag}"
      ((cases.find? (·.variant == tag)).map (·.target) <|> default)
    pure (.inl { m with frames := (← jump fr target) :: rest })
  | .fail (.assert (some msg)) => liftHost (Fe.M.revert (assertData msg))
  | .fail (.assert none) => liftHost (Fe.M.panic 0x01)
  | .unreachable => malformed s!"f{fr.func} reached a block end marked unreachable"
  -- A projection grants `value` to its caller and suspends until the caller ends the session.
  -- The session it opens is the call's: a session of the same call still open would be one the
  -- caller never ended (`End` comes after the last use on every path).
  | .yield value resume => do
    let v ← fr.value value.value
    match rest with
    | [] => malformed "a yield of the outermost frame"
    | caller :: rest =>
      let some ⟨.define result, copies⟩ := caller.pending
        | malformed "a yield to a frame that made no call"
      if caller.sessions.any (·.1 == result) then
        malformed s!"f{caller.func}: a session of v{result} opened while one is open"
      let suspended ← jump fr resume
      let caller := { caller with
        pending := none, sessions := caller.sessions.push (result, suspended, copies) }
      pure (.inl { m with frames := (← (← caller.define result v).next) :: rest })
  -- Every access a body opens ends before it returns (`End` after the last use on each path).
  | .return value => do
    if !fr.sessions.isEmpty || !fr.borrows.isEmpty then
      malformed s!"f{fr.func} returns with an access still open"
    let v ← match value with
      | some operand => fr.value operand.value
      | none => pure unitValue
    match rest with
    | [] => pure (.inr v)
    | caller :: rest =>
      let some pending := caller.pending | malformed "return to a frame that made no call"
      pending.copies.forM (storeBack prog host)
      let caller := { caller with pending := none }
      match pending.kind with
      | .define result => pure (.inl { m with frames := (← (← caller.define result v).next) :: rest })
      | .slide => pure (.inl { m with frames := (← caller.next) :: rest })
      | .inner =>
        pure (.inl { m with frames := { caller with callResults := caller.callResults.push v } :: rest })

/-- One step of the machine. -/
def step (prog : Program) (host : Host ρ σ) (m : Machine) : InterpM ρ σ (Machine ⊕ Value) := do
  match m.frames with
  | [] => malformed "a machine with no frame"
  | fr :: rest =>
    let block ← expectSome s!"no block {fr.block}" fr.body.blocks[fr.block]?
    match block.statements[fr.stmt]? with
    | some statement => .inl <$> execStatement prog host m fr rest statement
    | none =>
      let fr ← fr.applyFlags (.beforeTerminator fr.block)
      execTerminator prog host m fr rest block.terminator

/-- Run the machine until its outermost frame returns. -/
def run (prog : Program) (host : Host ρ σ) (m : Machine) : InterpM ρ σ Value := do
  match ← step prog host m with
  | .inl m => run prog host m
  | .inr v => pure v
partial_fixpoint

/-- Run the machine for at most `fuel` steps: the machine as it then stands if it is still
    running, or the value its outermost frame returns. -/
def runFuel (prog : Program) (host : Host ρ σ) : Nat → Machine → InterpM ρ σ (Machine ⊕ Value)
  | 0, m => pure (.inl m)
  | fuel + 1, m => do
    match ← step prog host m with
    | .inl m => runFuel prog host fuel m
    | .inr v => pure (.inr v)

/-- A bounded run agrees with `run`: running `fuel` steps and then `run` from where the
    machine stopped is `run`. -/
theorem runFuel_run (prog : Program) (host : Host ρ σ) (fuel : Nat) (m : Machine) :
    (runFuel prog host fuel m >>= fun
      | .inl m => run prog host m
      | .inr v => pure v) = run prog host m := by
  induction fuel generalizing m with
  | zero => simp [runFuel]
  | succ fuel ih =>
    rw [run.eq_def]
    simp only [runFuel, bind_assoc]
    congr 1
    funext r
    cases r with
    | inl m' => simpa using ih m'
    | inr v => simp

/-- Call the body of `func` on `args`, with the effect arguments `effects` by provider. -/
def callFunc (prog : Program) (host : Host ρ σ) (func : FuncId) (args : Array Value)
    (effects : Array (Nat × Ref) := #[]) : InterpM ρ σ Value := do
  let m : Machine := { frames := [← enter prog host func args effects] }
  let v ← match (← get).fuel with
    | none => run prog host m
    | some fuel => do
      match ← runFuel prog host fuel m with
      | .inr v => pure v
      | .inl _ => throwThe SpecError .outOfFuel
  pure v

end Fe.Sem
