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

/-- The call a frame waits on: the value it defines (none for a projection's slide, which
    returns nothing), and the lane copies it holds. -/
structure Pending where
  result : Option ValueId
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
  deriving Inhabited

structure Machine where
  /-- The frames, innermost first. -/
  frames : List Frame
  /-- The lane copies the entry code that started the run holds for its call. -/
  held : Array LaneCopy := #[]
  deriving Inhabited

namespace Frame

def value (fr : Frame) (v : ValueId) : InterpM ρ σ Value :=
  match fr.env[v]? with
  | some (some x) => pure x
  | some none => malformed s!"value v{v} used before it is defined"
  | none => malformed s!"no value v{v}"

def valueTy (fr : Frame) (v : ValueId) : InterpM ρ σ TypeId :=
  (·.ty) <$> expectSome s!"no value v{v}" fr.body.values[v]?

def define (fr : Frame) (v : ValueId) (x : Value) : Frame :=
  { fr with env := fr.env.set! v (some x) }

def next (fr : Frame) : Frame := { fr with stmt := fr.stmt + 1 }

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
          let mut slot := 1
          for fieldTy in variant.fields.extract 0 i do
            slot := slot + (← expectSome "storage layout"
              ((← typeInfo prog fieldTy).storage)).slots
          pure (Ref.host space ((addr + slot) % wordMod) none)
        | .index index => do
          let n ← indexNat fr index
          let stride := (← expectSome "storage layout" ((← typeInfo prog part).storage)).slots
          pure (Ref.host space ((addr + n * stride) % wordMod) none)
        | .entry _ => unsupported "entry of a collection"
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
  pure (pinRef prog part r', part)

/-- The location `place` names, and the frame with any root it initializes. -/
def resolvePlace (prog : Program) (fr : Frame) (place : Place) :
    InterpM ρ σ (Ref × Frame) := do
  let (base, ty, fr, rest) ← match place.base with
    | .root root => do
      let info ← expectSome s!"no root r{root}" fr.body.roots[root]?
      match fr.roots[root]? with
      | some (some r) => pure (pinRef prog info.ty r, info.ty, fr, place.path.toList)
      | _ =>
        -- A temporary, or a capability's representation: addressable storage initialized,
        -- where the body first names it, from the value it is made for.
        let source ← match info.kind with
          | .temporary value | .capabilityRepresentation value => pure value
          | _ => malformed s!"root r{root} names no location"
        let cell ← newCell (some (← fr.value source))
        let r := Ref.cell cell []
        pure (r, info.ty, { fr with roots := fr.roots.set! root (some r) }, place.path.toList)
    | .capabilityTarget carrier => do
      -- A value of several accesses holds one for each: the first steps select one of them.
      let mut v ← fr.value carrier
      let mut ty ← fr.valueTy carrier
      let mut rest := place.path.toList
      let mut done := false
      for _ in place.path do
        if done then break
        match (← typeInfo prog ty).kind, rest with
        | .capability .., _ => done := true
        | _, step :: more =>
          v ← projectValue fr v step
          ty ← stepTy prog ty step
          rest := more
        | _, [] => done := true
      let .capability _ target := (← typeInfo prog ty).kind
        | malformed "capability target of no access"
      let .ref r := v | malformed s!"access that is no reference: {repr v}"
      pure (pinRef prog target r, target, fr, rest)
    | .deref pointer => do
      let .ptr addr ← fr.value pointer | malformed "deref of no pointer"
      let .ptr pointee space := (← typeInfo prog (← fr.valueTy pointer)).kind
        | malformed "deref of a value of no pointer type"
      pure (Ref.host space addr none, pointee, fr, place.path.toList)
  let mut r := base
  let mut ty := ty
  for step in rest do
    (r, ty) ← refStep prog fr r ty step
  pure (r, fr)

/-- A lane a `mut` access to which is a copy. -/
def packedLane? : Ref → Bool
  | .host .storage _ (some l) | .host .transient _ (some l) => l.partial
  | _ => false

def storeBack (prog : Program) (host : Host ρ σ) (copy : LaneCopy) : InterpM ρ σ Unit := do
  storeRef prog host copy.loc copy.ty (← readCell copy.cell [])

/-- The lane copies a frame holds: those of the call it waits on, of its sessions and of its
    borrows, and those the frames of its sessions hold. -/
def frameCopies : Nat → Frame → Array LaneCopy
  | 0, _ => #[]
  | fuel + 1, fr =>
    let sessions := fr.sessions.foldl
      (fun acc (_, suspended, copies) => acc ++ frameCopies fuel suspended ++ copies) #[]
    ((fr.pending.map (·.copies)).getD #[]) ++ sessions ++ fr.borrows.map (·.2)

/-- Store back every lane copy held on the call stack, innermost frame first: what a
    successful halt does before it halts.  A session's slide does not run. -/
def storeBackAll (prog : Program) (host : Host ρ σ) (m : Machine) : InterpM ρ σ Unit := do
  for fr in m.frames do
    for copy in frameCopies 1024 fr do
      storeBack prog host copy
  for copy in m.held do
    storeBack prog host copy

/-- A scalar as a host word: its bit pattern at 256 bits (a signed integer sign-extended). -/
def toWord (v : Value) : InterpM ρ σ Nat :=
  match v with
  | .int n => pure (n % (wordMod : Int)).toNat
  | .bool b => pure (if b then 1 else 0)
  | .ptr p => pure p
  | .word w => pure w
  | .agg #[x] => match x with
    | .int n => pure (n % (wordMod : Int)).toNat
    | _ => malformed s!"word of {repr v}"
  | v => malformed s!"word of {repr v}"

/-- A host word as a value of `ty`. -/
def ofWord (prog : Program) (ty : TypeId) (w : Nat) : InterpM ρ σ Value := do
  let info ← typeInfo prog ty
  match info.kind with
  | .int bits signed => pure (.int ((⟨bits, signed⟩ : IntTy).ofPattern w))
  | .bool => pure (.bool (w != 0))
  | .ptr .. => pure (.ptr w)
  | .string => pure (.word w)
  | .tuple #[] => pure unitValue
  | _ => unsupported s!"word as {info.name}"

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
    | .string, .int bits signed, .word w => pure (.int ((⟨bits, signed⟩ : IntTy).wrap w))
    | .int .., .string, .int n => pure (.word (n % (wordMod : Int)).toNat)
    | .string, .string, v => pure v
    | _, _, .agg #[x] =>
      match fieldTys fromInfo with
      | some #[field] => castValue prog fuel field to x
      | _ => unsupported s!"cast from {fromInfo.name} to {toInfo.name} of {repr v}"
    | _, _, v =>
      match fieldTys toInfo with
      | some #[field] => do pure (.agg #[← castValue prog fuel from_ field v])
      | _ => unsupported s!"cast from {fromInfo.name} to {toInfo.name} of {repr v}"

/-- The value of a constant. -/
def constValue (prog : Program) : ConstValue → InterpM ρ σ Value
  | .unit => pure unitValue
  | .bool _ b => pure (.bool b)
  | .int ty n => do
    match intTy? prog ty with
    | some t => if t.fits n.val then pure (.int n.val) else malformed s!"constant {n.val} out of range"
    | none =>
      match (← typeInfo prog ty).kind with
      | .string => pure (.word n.val.toNat)
      | _ => malformed "integer constant of no integer type"
  | .bytes ty hex => do
    let info ← typeInfo prog ty
    let digit := fun (c : Char) => if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
    let chars := hex.toList.toArray
    let bytes := (List.range (chars.size / 2)).map fun i =>
      digit chars[2 * i]! * 16 + digit chars[2 * i + 1]!
    match info.kind with
    | .string =>
      if bytes.length ≤ 32 then pure (.word (bytes.foldl (fun w b => w * 256 + b) 0))
      else unsupported "string constant longer than a word"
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
  -- A callee the compiler implements takes a view of a scalar as the scalar.
  let mut params' := #[]
  let mut args' := #[]
  for (param, arg) in params.zip args do
    match (← typeInfo prog param).kind, arg with
    | .capability _ target, .ref r =>
      params' := params'.push target
      args' := args'.push (← loadRef prog host r target)
    | .capability _ target, arg =>
      params' := params'.push target
      args' := args'.push arg
    | _, arg =>
      params' := params'.push param
      args' := args'.push arg
  let (params, args) := (params', args')
  let words ← args.mapM toWord
  let word := fun (i : Nat) => expectSome "builtin argument" words[i]?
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
  | .contractMetadata .. => unsupported "contract metadata"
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
    | .ToBigEndian | .FromBigEndian | .BlackBox => expectSome "argument" args[0]?
    | .ToLittleEndian | .FromLittleEndian | .SwapBytes => do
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
      liftHost (host.log (words.extract 2 words.size) (← mem (← word 0) (← word 1)))
      pure unitValue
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
    | .PanicCode => liftHost (Fe.M.panic (← word 0))
    | name => unsupported s!"builtin {repr name} (type arguments {tyArgs})"

/-- The value an expression other than a call defines, and the frame after it. -/
def evalExpr (prog : Program) (host : Host ρ σ) (fr : Frame) (result : ValueId) (expr : Expr) :
    InterpM ρ σ (Value × Frame) := do
  let resultTy ← fr.valueTy result
  match expr with
  | .forward src => pure (← fr.value src.value, fr)
  | .projectValue value path => do
    let mut v ← fr.value value.value
    for step in path do
      v ← projectValue fr v step
    pure (v, fr)
  | .load place _ => do
    let (r, fr) ← resolvePlace prog fr place
    pure (← loadRef prog host r place.ty, fr)
  | .borrow place kind _ => do
    let (r, fr) ← resolvePlace prog fr place
    if kind == .mut && packedLane? r then
      let cell ← newCell (some (← loadRef prog host r place.ty))
      let copy : LaneCopy := ⟨cell, r, place.ty⟩
      pure (.ref (.cell cell []), { fr with borrows := fr.borrows.push (result, copy) })
    else pure (.ref r, fr)
  | .makeView place _ => do
    let (r, fr) ← resolvePlace prog fr place
    pure (.ref r, fr)
  | .const constant =>
    match constant with
    | .value v => pure (← constValue prog v, fr)
    -- A constant is the value the compiler evaluates it to.
    | .ref _ _ (some v) => pure (← constValue prog v, fr)
    | .ref func _ none => unsupported s!"constant f{func} the compiler does not evaluate"
    | _ => unsupported s!"constant {repr constant}"
  | .unary op value => pure (← unaryValue prog (← fr.valueTy value.value) op (← fr.value value.value), fr)
  | .binary op lhs rhs => do
    let v ← binaryValue prog (← fr.valueTy lhs.value) op (← fr.value lhs.value) (← fr.value rhs.value)
    pure (v, fr)
  | .pointerCast value to => do
    let v ← fr.value value.value
    match v, (← typeInfo prog to).kind with
    | .ptr p, .ptr .. => pure (.ptr p, fr)
    | .ptr p, .int bits signed => pure (.int ((⟨bits, signed⟩ : IntTy).wrap p), fr)
    | .int n, .ptr .. => pure (.ptr (n % (wordMod : Int)).toNat, fr)
    | v, _ => malformed s!"pointer cast of {repr v}"
  | .scalarCast value to => do
    let v ← castValue prog (prog.types.size + 1) (← fr.valueTy value.value) to (← fr.value value.value)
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
  | .call .. => malformed s!"call evaluated as an expression (type {resultTy})"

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
  let effect := fun (provider : Nat) =>
    expectSome s!"{f.name}: no effect argument for provider {provider}"
      ((effects.find? (·.1 == provider)).map (·.2))
  let mut roots : Array (Option Ref) := #[]
  for root in body.roots do
    let r ← match root.kind with
      | .localSlot _ | .paramPlace _ => some <$> (Ref.cell · []) <$> newCell none
      | .provider binding =>
        match binding.source, effects.find? (·.1 == binding.provider) with
        -- An effect is the place the caller's effect argument names, whatever the provider:
        -- a copy, if that is a packed lane a `mut` effect takes.
        | .usesParam _, _ | .contractField _, some _ => some <$> effect binding.provider
        | .rootProvider, _ =>
          some <$> (Ref.cell · []) <$> newCell (some (← emptyValue prog (prog.types.size + 1) root.ty))
        | .contractField field, none => some <$> fieldRef prog host field
      | .temporary _ | .capabilityRepresentation _ => pure none
    roots := roots.push r
  let mut fr : Frame := {
    func, body, block := body.entry, stmt := 0,
    env := Array.replicate body.values.size none, roots, borrows := #[], pending := none,
    sessions := #[] }
  for input in body.inputs do
    let v ← match input.input with
      | .param index space sessionCopy => do
        let arg ← expectSome s!"{f.name}: no argument {index}" args[index]?
        -- A projection holds a copy of a snapshot view parameter for its session
        -- (`binding_is_session_copy`), unless it lies in code or calldata.
        match arg, sessionCopy && space != .code && space != .calldata with
        | .ref r, true => do
          let ty ← match input.target with
            | .value v => fr.valueTy v
            | .root r => (·.ty) <$> expectSome "root" body.roots[r]?
          let .capability _ target := (← typeInfo prog ty).kind
            | malformed "session copy of no view"
          pure (.ref (.cell (← newCell (some (← loadRef prog host r target))) []))
        | arg, _ => pure arg
      | .effect provider => do
        let ty ← match input.target with
          | .value v => fr.valueTy v
          | .root r => (·.ty) <$> expectSome "root" body.roots[r]?
        loadRef prog host (← effect provider) ty
    match input.target with
    | .value value =>
      fr := fr.define value (← materialize prog (← fr.valueTy value) v)
    | .root root => do
      let info ← expectSome "root" body.roots[root]?
      let some (some (Ref.cell cell [])) := fr.roots[root]? | malformed "input root with no cell"
      writeCell cell [] (← materialize prog info.ty v)
  pure fr

/-- Jump to `target`, passing the successor's arguments as the block's parameters. -/
def jump (fr : Frame) (target : Successor) : InterpM ρ σ Frame := do
  let block ← expectSome s!"no block {target.block}" fr.body.blocks[target.block]?
  let args ← target.args.mapM (fr.value ·.value)
  let mut fr := fr
  for (param, arg) in block.params.zip args do
    fr := fr.define param arg
  pure { fr with block := target.block, stmt := 0 }

/-- Do one statement of the innermost frame. -/
def execStatement (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame)
    (rest : List Frame) (statement : Statement) : InterpM ρ σ Machine := do
  match statement.kind with
  | .define result (.call _ callee args effectArgs) => do
    let f ← expectSome s!"no function f{callee}" prog.funcs[callee]?
    let argValues ← args.mapM (fr.value ·.value)
    match f.kind with
    | .intrinsic kind params resultTy tyArgs =>
      let v ← intrinsic prog host m kind params resultTy tyArgs argValues
      pure { m with frames := (fr.define result v).next :: rest }
    | .body .. => do
      -- Each effect argument is the place it names; a `mut` one on a packed lane is a copy of
      -- the lane, one for each place.
      let mut fr := fr
      let mut effects := #[]
      let mut copies : Array (Place × LaneCopy) := #[]
      for arg in effectArgs do
        let (r, fr') ← resolvePlace prog fr arg.place
        fr := fr'
        if arg.requiredMut && packedLane? r then
          match copies.find? (·.1 == arg.place) with
          | some (_, copy) => effects := effects.push (arg.bindingIdx, Ref.cell copy.cell [])
          | none =>
            let cell ← newCell (some (← loadRef prog host r arg.place.ty))
            copies := copies.push (arg.place, ⟨cell, r, arg.place.ty⟩)
            effects := effects.push (arg.bindingIdx, Ref.cell cell [])
        else effects := effects.push (arg.bindingIdx, r)
      let callee ← enter prog host callee argValues effects
      let caller := { fr with pending := some ⟨some result, copies.map (·.2)⟩ }
      pure { m with frames := callee :: caller :: rest }
  | .define result expr => do
    let (v, fr) ← evalExpr prog host fr result expr
    pure { m with frames := (fr.define result v).next :: rest }
  | .store destination value => do
    let (r, fr) ← resolvePlace prog fr destination
    storeRef prog host r destination.ty (← fr.value value.value)
    pure { m with frames := fr.next :: rest }
  | .end access =>
    match fr.sessions.find? (·.1 == access), fr.borrows.find? (·.1 == access) with
    -- The end of a session runs the projection's slide.
    | some (_, suspended, copies), _ =>
      let caller := { fr with
        sessions := fr.sessions.filter (·.1 != access), pending := some ⟨none, copies⟩ }
      pure { m with frames := suspended :: caller :: rest }
    | none, some (_, copy) => do
      storeBack prog host copy
      pure { m with frames := { fr with borrows := fr.borrows.filter (·.1 != access) }.next :: rest }
    | none, none => pure { m with frames := fr.next :: rest }
  | .checkIndex index array => do
    let n ← indexNat fr index
    let .array _ len := (← typeInfo prog array).kind | malformed "index check of no array"
    if n < len then pure { m with frames := fr.next :: rest } else liftHost (Fe.M.panic 0x32)
  | .drop target => do
    -- Destroying a part whose type has drop glue runs its destructor; without glue a drop
    -- destroys nothing.
    let ty ← match target with
      | .value v => fr.valueTy v
      | .place place => pure place.ty
    let parts : Array DropPart := match fr.body.drops with
      | some drops =>
        ((drops.drops.find? (fun d : StatementDrops => d.statement == statement.id)).map
          (·.parts)).getD #[]
      | none => #[{ path := #[], flags := #[] }]
    for part in parts do
      let mut partTy := ty
      for step in part.path do
        partTy ← stepTy prog partTy (match (step : DropStep) with
          | .field f => .field f
          | .variant v f => .variantField v f
          | .index i => .index (.const i))
      let info ← typeInfo prog partTy
      if info.dropGlue then unsupported s!"drop of {info.name}, which has drop glue"
    pure { m with frames := fr.next :: rest }

/-- Do one terminator of the innermost frame: the machine after it, or the value the outermost
    frame returns. -/
def execTerminator (prog : Program) (host : Host ρ σ) (m : Machine) (fr : Frame) (rest : List Frame)
    (terminator : Terminator) : InterpM ρ σ (Machine ⊕ Value) := do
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
  | .yield value resume => do
    let v ← fr.value value.value
    match rest with
    | [] => malformed "a yield of the outermost frame"
    | caller :: rest =>
      let some ⟨some result, copies⟩ := caller.pending
        | malformed "a yield to a frame that made no call"
      let suspended ← jump fr resume
      let caller := { caller with
        pending := none,
        sessions := (caller.sessions.filter (fun (s : ValueId × Frame × Array LaneCopy) =>
          s.1 != result)).push (result, suspended, copies) }
      pure (.inl { m with frames := (caller.define result v).next :: rest })
  | .return value => do
    let v ← match value with
      | some operand => fr.value operand.value
      | none => pure unitValue
    match rest with
    | [] => pure (.inr v)
    | caller :: rest =>
      let some pending := caller.pending | malformed "return to a frame that made no call"
      for copy in pending.copies do
        storeBack prog host copy
      let caller := { caller with pending := none }
      let caller := match pending.result with
        | some result => caller.define result v
        | none => caller
      pure (.inl { m with frames := caller.next :: rest })

/-- One step of the machine. -/
def step (prog : Program) (host : Host ρ σ) (m : Machine) : InterpM ρ σ (Machine ⊕ Value) := do
  match m.frames with
  | [] => malformed "a machine with no frame"
  | fr :: rest =>
    let block ← expectSome s!"no block {fr.block}" fr.body.blocks[fr.block]?
    match block.statements[fr.stmt]? with
    | some statement => .inl <$> execStatement prog host m fr rest statement
    | none => execTerminator prog host m fr rest block.terminator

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

/-- Call the body of `func` on `args`, with the effect arguments `effects`, from entry code that
    holds the lane copies `held` for the call and stores them back when it returns. -/
def callFunc (prog : Program) (host : Host ρ σ) (func : FuncId) (args : Array Value)
    (effects : Array (Nat × Ref) := #[]) (held : Array LaneCopy := #[]) : InterpM ρ σ Value := do
  let v ← run prog host { frames := [← enter prog host func args effects], held }
  for copy in held do
    storeBack prog host copy
  pure v

end Fe.Sem
