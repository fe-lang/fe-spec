import Fe.Sem.Monad

/-!
# Values at host locations

How a value of a type lies in the host's storage, transient storage, memory, calldata and code,
from the layout facts of the type table.  These are the compiler's rules
(`crates/mir/src/runtime/lower_runtime.rs`; `Fe/EVM/Storage.lean` states the same rules for the
exported models):

* Storage, unpacked (the *word path*): an integer is the low `bits` of its slot's word, stored
  zero-extended whatever its sign; a `bool` is `word ≠ 0`; a pointer or a fixed string is the
  word.
* Storage, in a lane (the *lane path*): the lane's bytes, read at the lane's width with the
  type's signedness.  A store packs the value's bits; a value of a type wider than the lane
  (a narrowed newtype's field) must fit the lane, or the store reverts with no data.  A lane
  that shares its slot keeps the slot's other bytes; one alone in its slot zeroes them.
* A newtype with storage lane bytes lies in its field's lane.
* An enum in storage: the tag is the low `tag_bits` bits of its first slot, then the range check
  (`Panic(0x21)`); each field of the variant takes whole slots after it.
* A struct or tuple in storage: each field at its placement.  A whole store writes the lane
  fields of each slot as one word, which replaces the slot.
* Memory, calldata and code: a scalar is its bytes, big-endian; a `bool` is one byte, true
  unless zero; the parts of an aggregate lie at the offsets the type table gives.  An enum's tag
  out of range is `Panic(0x21)`.

Each function recurses over the type structure with `fuel` (the depth of a type is below the
size of the table), so it is total and lies outside the interpreter's fixpoint.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

def typeInfo (prog : Program) (ty : TypeId) : InterpM ρ σ TypeInfo :=
  expectSome s!"no type {ty}" prog.types[ty]?

def intTy? (prog : Program) (ty : TypeId) : Option IntTy :=
  match prog.types[ty]? with
  | some { kind := .int bits signed, .. } => some ⟨bits, signed⟩
  | _ => none

def intTyOf (prog : Program) (ty : TypeId) : InterpM ρ σ IntTy :=
  expectSome s!"type {ty} is no integer type" (intTy? prog ty)

/-- `common::layout::enum_tag_bits`. -/
def enumTagBits (count : Nat) : Nat :=
  let max := count - 1
  if max < 2 ^ 8 then 8 else if max < 2 ^ 16 then 16 else if max < 2 ^ 32 then 32 else 64

/-- The type of the part `step` reaches of a value of `ty`. -/
def stepTy (prog : Program) (ty : TypeId) (step : Step) : InterpM ρ σ TypeId := do
  let info ← typeInfo prog ty
  match info.kind, step with
  | .tuple fields, .field i | .closure fields, .field i =>
    expectSome s!"no field {i} of {info.name}" fields[i]?
  | .struct fields, .field i =>
    (·.ty) <$> expectSome s!"no field {i} of {info.name}" fields[i]?
  | .enum variants, .variantField v i => do
    let variant ← expectSome s!"no variant {v} of {info.name}" variants[v]?
    expectSome s!"no field {i} of variant {v} of {info.name}" variant.fields[i]?
  | .array elem _, .index _ => pure elem
  | _, .entry _ => unsupported s!"entry of a collection of {info.name}"
  | _, step => malformed s!"step {repr step} of {info.name}"

def fieldTys (info : TypeInfo) : Option (Array TypeId) :=
  match info.kind with
  | .tuple fields | .closure fields => some fields
  | .struct fields => some (fields.map (·.ty))
  | _ => none

/-- The one field of a one-field product.  (Lists, not array literals, are matched here and
    below: Lean generates no equations for a `match` on an array literal.) -/
def oneField (info : TypeInfo) : Option TypeId :=
  match (fieldTys info).map (·.toList) with
  | some [field] => some field
  | _ => none

/-- The one part of an aggregate of one part. -/
def Value.single? : Value → Option Value
  | .agg xs => match xs.toList with
    | [x] => some x
    | _ => none
  | _ => none

/-- A newtype that lies in its field's lane in storage: its lane bytes, and its field. -/
def newtype? (info : TypeInfo) : Option (Nat × TypeId) := do
  let layout ← info.storage
  let width ← layout.laneBytes
  let field ← oneField info
  some (width, field)

/-- Where a value of `ty` lies when its container lies in state space `space`: in the space it
    is pinned to, at the same slot number. -/
def pinnedSpace (prog : Program) (ty : TypeId) (space : AddressSpace) : AddressSpace :=
  match space, prog.types[ty]? with
  | .storage, some { pinned := some p, .. } | .transient, some { pinned := some p, .. } =>
    if p == .storage || p == .transient then p else space
  | _, _ => space

def wordMod : Nat := 2 ^ 256

/-- The big-endian number the bytes are. -/
def bytesNat (bytes : ByteArray) : Nat := bytes.data.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- The low `len` bytes of `n`, big-endian. -/
def natBytes (n len : Nat) : ByteArray :=
  ⟨(List.range len).reverse.map (fun i => UInt8.ofNat (n / 256 ^ i % 256)) |>.toArray⟩

def stateRead (host : Host ρ σ) : AddressSpace → Nat → InterpM ρ σ Nat
  | .storage, slot => liftHost (host.sload slot)
  | .transient, slot => liftHost (host.tload slot)
  | space, _ => malformed s!"slot of {repr space}"

def stateWrite (host : Host ρ σ) : AddressSpace → Nat → Nat → InterpM ρ σ Unit
  | .storage, slot, word => liftHost (host.sstore slot word)
  | .transient, slot, word => liftHost (host.tstore slot word)
  | space, _, _ => malformed s!"slot of {repr space}"

def bytesRead (host : Host ρ σ) : AddressSpace → Nat → Nat → InterpM ρ σ ByteArray
  | .memory, addr, len => liftHost (host.memRead addr len)
  | .calldata, addr, len => liftHost (host.callDataRead addr len)
  | .code, addr, len => liftHost (host.codeRead addr len)
  | space, _, _ => malformed s!"bytes of {repr space}"

namespace Lane

/-- The lane's bits of the word `w`. -/
def get (l : Lane) (w : Nat) : Nat := w / 2 ^ (8 * l.offset) % 2 ^ (8 * l.width)

/-- `w` with the lane's bits replaced by `bits`. -/
def put (l : Lane) (w bits : Nat) : Nat := w - l.get w * 2 ^ (8 * l.offset) + bits * 2 ^ (8 * l.offset)

/-- The integer type of the lane's width with the signedness of `t`. -/
def intTy (l : Lane) (t : IntTy) : IntTy := ⟨8 * l.width, t.signed⟩

/-- The bits that hold `v` of type `t` in the lane; a value the lane lacks reverts with no
    data. -/
def pack (l : Lane) (t : IntTy) (v : Int) : OpResult Nat :=
  let bits := (l.intTy t).pattern v
  if 8 * l.width < t.bits && (l.intTy t).ofPattern bits != v then throw .revertEmpty
  else pure bits

end Lane

def placementLane (p : Placement) : Option Lane :=
  p.lane.map fun lane => ⟨lane.offset, lane.width, p.shared, p.partial⟩

/-- The integer type and value of the scalar a packed field of type `ty` holds: an integer, a
    `bool` (one byte), or a newtype's field. -/
def packedScalar (prog : Program) : Nat → TypeId → Value → InterpM ρ σ (IntTy × Int)
  | fuel, ty, v => do
    let info ← typeInfo prog ty
    match info.kind, v with
    | .int bits signed, .int n => pure (⟨bits, signed⟩, n)
    | .bool, .bool b => pure (⟨8, false⟩, if b then 1 else 0)
    | _, v =>
      match fuel with
      | 0 => malformed "type nesting"
      | fuel + 1 =>
          match v.single?, newtype? info with
          | some field, some (_, fieldTy) => packedScalar prog fuel fieldTy field
          | _, _ => unsupported s!"packed field of {info.name}"

/-- The slots a value of `ty` spans in storage. -/
def slotSpan (prog : Program) (what : String) (ty : TypeId) : InterpM ρ σ Nat := do
  pure (← expectSome what (← typeInfo prog ty).storage).slots

/-- The fields `tys` of a variant, each loaded by `load` at its slot offset from `at_` and the
    next after the slots it spans. -/
def loadVariantFields (prog : Program) (what : String) (load : Nat → TypeId → InterpM ρ σ Value) :
    Nat → List TypeId → InterpM ρ σ (List Value)
  | _, [] => pure []
  | at_, ty :: tys => do
    let x ← load at_ ty
    let span ← slotSpan prog what ty
    pure (x :: (← loadVariantFields prog what load (at_ + span) tys))

/-- Store the fields `xs` of a variant, each by `store` at its slot offset from `at_` and the
    next after the slots it spans. -/
def storeVariantFields (prog : Program) (what : String) (store : Nat → TypeId → Value → InterpM ρ σ Unit) :
    Nat → List (TypeId × Value) → InterpM ρ σ Unit
  | _, [] => pure ()
  | at_, (ty, x) :: rest => do
    store at_ ty x
    let span ← slotSpan prog what ty
    storeVariantFields prog what store (at_ + span) rest

/-- The coalesced word of a slot's lane fields, if one is pending, written to its slot. -/
def flushLanes (write : Nat → Nat → InterpM ρ σ Unit) (slot : Nat) : Option Nat → InterpM ρ σ Unit
  | some w => write slot w
  | none => pure ()

/-- Store the fields of a product: a field with no lane by `store` (if it spans any slot); the
    lane fields of a slot as one word, coalesced in `pending` (the word of the lane fields seen so
    far of slot `pendingSlot`) and written by `write` when a field of another slot or with no
    lane comes, or at the end. -/
def storeProductFields (prog : Program) (what : String) (write : Nat → Nat → InterpM ρ σ Unit)
    (store : TypeId → Placement → Value → InterpM ρ σ Unit)
    (pack : TypeId → Lane → Value → InterpM ρ σ Nat) :
    Nat → Option Nat → List ((TypeId × Placement) × Value) → InterpM ρ σ Unit
  | pendingSlot, pending, [] => flushLanes write pendingSlot pending
  | pendingSlot, pending, ((ty, p), x) :: rest =>
    match placementLane p with
    | none => do
      let span ← slotSpan prog what ty
      if span > 0 then
        flushLanes write pendingSlot pending
        store ty p x
        storeProductFields prog what write store pack pendingSlot none rest
      else storeProductFields prog what write store pack pendingSlot pending rest
    | some l => do
      let (pendingSlot, pending) ← if p.slot != pendingSlot then do
          flushLanes write pendingSlot pending
          pure (p.slot, none)
        else pure (pendingSlot, pending)
      let bits ← pack ty l x
      storeProductFields prog what write store pack pendingSlot
        (some (pending.getD 0 + bits * 2 ^ (8 * l.offset))) rest

/-- The value of type `ty` at slot `slot` of `space`, in `lane` if it has one. -/
def loadState (prog : Program) (host : Host ρ σ) :
    Nat → AddressSpace → Nat → Option Lane → TypeId → InterpM ρ σ Value
  | fuel, space, slot, lane, ty => do
    let info ← typeInfo prog ty
    let slotAt := fun (n : Nat) => (slot + n) % wordMod
    match info.kind with
    | .int bits signed =>
      let w ← stateRead host space slot
      let t : IntTy := ⟨bits, signed⟩
      pure (.int (match lane with
        | none => t.ofPattern (w % 2 ^ bits)
        | some l => (l.intTy t).ofPattern (l.get w)))
    | .bool =>
      let w ← stateRead host space slot
      pure (.bool (match lane with
        | none => w != 0
        | some l => l.get w != 0))
    | .ptr .. => pure (.ptr (← stateRead host space slot))
    | .string _ => pure (.word (← stateRead host space slot))
    | .item => pure .item
    | .array elem len =>
      match fuel with
      | 0 => malformed "type nesting"
      | fuel + 1 => do
          let stride ← (·.slots) <$> expectSome s!"storage layout of {info.name}"
            ((← typeInfo prog elem).storage)
          let elemSpace := pinnedSpace prog elem space
          let elems ← (List.range len).mapM fun i =>
            loadState prog host fuel elemSpace (slotAt (i * stride)) none elem
          pure (.agg elems.toArray)
    | .enum variants =>
      match fuel with
      | 0 => malformed "type nesting"
      | fuel + 1 => do
          let w ← stateRead host space slot
          let tag := w % 2 ^ enumTagBits variants.size
          if h : tag < variants.size then
            let fields ← loadVariantFields prog s!"storage layout of field of {info.name}"
              (fun at_ fieldTy =>
                loadState prog host fuel (pinnedSpace prog fieldTy space) (slotAt at_) none fieldTy)
              1 variants[tag].fields.toList
            pure (.variant tag fields.toArray)
          else liftHost (Fe.M.panic 0x21)
    | .tuple _ | .closure _ | .struct _ =>
      match fuel with
      | 0 => malformed "type nesting"
      | fuel + 1 =>
          match newtype? info with
          | some (width, field) =>
            let own : Lane := ⟨0, width, false, false⟩
            pure (.agg #[← loadState prog host fuel space slot (some (lane.getD own)) field])
          | none => do
            let tys ← expectSome "fields" (fieldTys info)
            let placements ← expectSome s!"storage placements of {info.name}"
              (info.storage.bind (·.fields))
            let fields ← (← zipExact info.name tys placements).toList.mapM fun (fieldTy, p) =>
              loadState prog host fuel (pinnedSpace prog fieldTy space) (slotAt p.slot)
                (placementLane p) fieldTy
            pure (.agg fields.toArray)
    | _ => unsupported s!"{info.name} in contract state"

/-- Store `v` of type `ty` at slot `slot` of `space`, in `lane` if it has one. -/
def storeState (prog : Program) (host : Host ρ σ) :
    Nat → AddressSpace → Nat → Option Lane → TypeId → Value → InterpM ρ σ Unit
  | fuel, space, slot, lane, ty, v => do
    let info ← typeInfo prog ty
    let slotAt := fun (n : Nat) => (slot + n) % wordMod
    let storeInt := fun (t : IntTy) (n : Int) => do
      match lane with
      | none => stateWrite host space slot (t.pattern n)
      | some l =>
        let bits ← liftOp (l.pack t n)
        if l.shared then
          let w ← stateRead host space slot
          stateWrite host space slot (l.put w bits)
        else stateWrite host space slot (bits * 2 ^ (8 * l.offset))
    match info.kind, v with
    | .int bits signed, .int n => storeInt ⟨bits, signed⟩ n
    | .bool, .bool b =>
      match lane with
      | none => stateWrite host space slot (if b then 1 else 0)
      | some _ => storeInt ⟨8, false⟩ (if b then 1 else 0)
    | .ptr .., .ptr addr => stateWrite host space slot addr
    | .string _, .word w => stateWrite host space slot w
    | .item, _ => pure ()
    | .array elem _, .agg elems =>
      match fuel with
      | 0 => malformed "type nesting"
      | fuel + 1 => do
          let stride ← (·.slots) <$> expectSome s!"storage layout of {info.name}"
            ((← typeInfo prog elem).storage)
          let elemSpace := pinnedSpace prog elem space
          elems.toList.zipIdx.forM fun (x, i) =>
            storeState prog host fuel elemSpace (slotAt (i * stride)) none elem x
    | .enum variants, .variant tag fields =>
      match fuel with
      | 0 => malformed "type nesting"
      | fuel + 1 => do
          let variant ← expectSome s!"no variant {tag} of {info.name}" variants[tag]?
          stateWrite host space slot tag
          storeVariantFields prog s!"storage layout of field of {info.name}"
            (fun at_ fieldTy x =>
              storeState prog host fuel (pinnedSpace prog fieldTy space) (slotAt at_) none fieldTy x)
            1 (← zipExact info.name variant.fields fields).toList
    | .tuple _, .agg xs | .closure _, .agg xs | .struct _, .agg xs =>
      match fuel with
      | 0 => malformed "type nesting"
      | fuel + 1 =>
          match newtype? info, xs.toList with
          | some (width, field), [x] =>
            let own : Lane := ⟨0, width, false, false⟩
            storeState prog host fuel space slot (some (lane.getD own)) field x
          | _, _ => do
            let tys ← expectSome "fields" (fieldTys info)
            let placements ← expectSome s!"storage placements of {info.name}"
              (info.storage.bind (·.fields))
            -- The lane fields of one slot are written as one word, which replaces the slot.
            storeProductFields prog s!"storage layout of a field of {info.name}"
              (fun n w => stateWrite host space (slotAt n) w)
              (fun fieldTy p x =>
                storeState prog host fuel (pinnedSpace prog fieldTy space) (slotAt p.slot) none fieldTy x)
              (fun fieldTy l x => do
                let (t, n) ← packedScalar prog fuel fieldTy x
                liftOp (l.pack t n))
              0 none (← zipExact info.name (← zipExact info.name tys placements) xs).toList
    | _, _ => unsupported s!"store of {repr v} as {info.name} in contract state"

def memLayout (info : TypeInfo) : InterpM ρ σ MemLayout :=
  expectSome s!"memory layout of {info.name}" info.memory

/-- The value of type `ty` at byte address `addr` of `space` (memory, calldata or code). -/
def loadBytes (prog : Program) (host : Host ρ σ) :
    Nat → AddressSpace → Nat → TypeId → InterpM ρ σ Value
  | fuel, space, addr, ty => do
    let info ← typeInfo prog ty
    let layout ← memLayout info
    let at_ := fun (n : Nat) => (addr + n) % wordMod
    let scalar := do pure (bytesNat (← bytesRead host space addr layout.size))
    match info.kind with
    | .int bits signed => pure (.int ((⟨bits, signed⟩ : IntTy).ofPattern (← scalar)))
    | .bool => pure (.bool ((← scalar) != 0))
    | .ptr .. => pure (.ptr (← scalar))
    | .string _ => pure (.word (← scalar))
    | .item => pure .item
    | .array elem len =>
      match fuel with
      | 0 => malformed "type nesting"
      | fuel + 1 => do
          let stride := (← memLayout (← typeInfo prog elem)).size
          let elems ← (List.range len).mapM fun i =>
            loadBytes prog host fuel space (at_ (i * stride)) elem
          pure (.agg elems.toArray)
    | .tuple _ | .closure _ | .struct _ =>
      match fuel with
      | 0 => malformed "type nesting"
      | fuel + 1 => do
          let tys ← expectSome "fields" (fieldTys info)
          let offsets ← match layout.offsets with
            | some (.product (some offsets)) => pure offsets
            | _ => unsupported s!"memory offsets of {info.name}"
          let fields ← (← zipExact info.name tys offsets).toList.mapM fun (fieldTy, off) =>
            loadBytes prog host fuel space (at_ off) fieldTy
          pure (.agg fields.toArray)
    | .enum variants =>
      match fuel with
      | 0 => malformed "type nesting"
      | fuel + 1 => do
          let (tagBytes, payload, offsets) ← match layout.offsets with
            | some (.enum tagBytes payload (some offsets)) => pure (tagBytes, payload, offsets)
            | _ => unsupported s!"memory offsets of {info.name}"
          let tag := bytesNat (← bytesRead host space addr tagBytes)
          if h : tag < variants.size then
            let variantOffsets ← expectSome "variant offsets" offsets[tag]?
            let fields ← (← zipExact info.name variants[tag].fields variantOffsets).toList.mapM
              fun (fieldTy, off) => loadBytes prog host fuel space (at_ (payload + off)) fieldTy
            pure (.variant tag fields.toArray)
          else liftHost (Fe.M.panic 0x21)
    | _ => unsupported s!"{info.name} in {repr space}"

/-- Store `v` of type `ty` at byte address `addr` of memory. -/
def storeBytes (prog : Program) (host : Host ρ σ) :
    Nat → Nat → TypeId → Value → InterpM ρ σ Unit
  | fuel, addr, ty, v => do
    let info ← typeInfo prog ty
    let layout ← memLayout info
    let at_ := fun (n : Nat) => (addr + n) % wordMod
    let scalar := fun (n : Nat) => liftHost (host.memWrite addr (natBytes n layout.size))
    match info.kind, v with
    | .int bits signed, .int n => scalar ((⟨bits, signed⟩ : IntTy).pattern n)
    | .bool, .bool b => scalar (if b then 1 else 0)
    | .ptr .., .ptr p => scalar p
    | .string _, .word w => scalar w
    | .item, _ => pure ()
    | .array elem _, .agg elems =>
      match fuel with
      | 0 => malformed "type nesting"
      | fuel + 1 => do
          let stride := (← memLayout (← typeInfo prog elem)).size
          elems.toList.zipIdx.forM fun (x, i) => storeBytes prog host fuel (at_ (i * stride)) elem x
    | .tuple _, .agg xs | .closure _, .agg xs | .struct _, .agg xs =>
      match fuel with
      | 0 => malformed "type nesting"
      | fuel + 1 => do
          let tys ← expectSome "fields" (fieldTys info)
          let offsets ← match layout.offsets with
            | some (.product (some offsets)) => pure offsets
            | _ => unsupported s!"memory offsets of {info.name}"
          (← zipExact info.name (← zipExact info.name tys offsets) xs).toList.forM
            fun ((fieldTy, off), x) => storeBytes prog host fuel (at_ off) fieldTy x
    | .enum variants, .variant tag fields =>
      match fuel with
      | 0 => malformed "type nesting"
      | fuel + 1 => do
          let (tagBytes, payload, offsets) ← match layout.offsets with
            | some (.enum tagBytes payload (some offsets)) => pure (tagBytes, payload, offsets)
            | _ => unsupported s!"memory offsets of {info.name}"
          let variant ← expectSome s!"no variant {tag} of {info.name}" variants[tag]?
          let variantOffsets ← expectSome "variant offsets" offsets[tag]?
          liftHost (host.memWrite addr (natBytes tag tagBytes))
          (← zipExact info.name (← zipExact info.name variant.fields variantOffsets) fields).toList.forM
            fun ((fieldTy, off), x) => storeBytes prog host fuel (at_ (payload + off)) fieldTy x
    | _, _ => unsupported s!"store of {repr v} as {info.name} in memory"

/-- The value of type `ty` that `r` reaches. -/
def loadRef (prog : Program) (host : Host ρ σ) (r : Ref) (ty : TypeId) : InterpM ρ σ Value :=
  match r with
  | .cell id path => readCell id path
  | .host space addr lane =>
    match space with
    | .storage | .transient => loadState prog host (prog.types.size + 1) space addr lane ty
    | _ => loadBytes prog host (prog.types.size + 1) space addr ty
  | .entryLane .. => unsupported "a read of a packed element outside a statement"

/-- Store `v` of type `ty` where `r` reaches. -/
def storeRef (prog : Program) (host : Host ρ σ) (r : Ref) (ty : TypeId) (v : Value) :
    InterpM ρ σ Unit :=
  match r with
  | .cell id path => writeCell id path v
  | .host space addr lane =>
    match space with
    | .storage | .transient => storeState prog host (prog.types.size + 1) space addr lane ty v
    | .memory => storeBytes prog host (prog.types.size + 1) addr ty v
    | _ => malformed s!"store into {repr space}"
  | .entryLane .. => unsupported "a write of a packed element outside a statement"

/-- The variant an enum value is. -/
def Value.tag : Value → InterpM ρ σ Nat
  | .variant tag _ => pure tag
  | v => malformed s!"tag of no enum value: {repr v}"

/-- The variant of the enum value of type `ty` that `r` reaches, read without its payload: the
    tag's word or bytes, which a valid value has below the number of variants (else
    `Panic(0x21)`), as `load_enum_from_ptr` with `EnumLoad::Tag` reads. -/
def loadEnumTag (prog : Program) (host : Host ρ σ) (r : Ref) (ty : TypeId) : InterpM ρ σ Nat := do
  let info ← typeInfo prog ty
  let .enum variants := info.kind | malformed s!"tag of {info.name}, which is no enum"
  let tag ← match r with
    | .cell id path => return ← (← readCell id path).tag
    | .host space addr _ =>
      match space with
      | .storage | .transient => pure ((← stateRead host space addr) % 2 ^ enumTagBits variants.size)
      | _ => do
        let some (.enum tagBytes _ _) := (← memLayout info).offsets
          | unsupported s!"memory offsets of {info.name}"
        pure (bytesNat (← bytesRead host space addr tagBytes))
    | .entryLane .. => unsupported "a read of a packed element outside a statement"
  if tag < variants.size then pure tag else liftHost (Fe.M.panic 0x21)

end Fe.Sem
