import Tests.Support
import Tests.Load
import Fe.Sem.Theory.MemAggregate

/-!
# Tests

`lake test` runs these.  Each check says where its expected value comes from: a hand
computation from the Fe source, the exported model (`FeProofs/ScalarStore/Exported.lean`,
`FeProofs/Lib/Exported.lean` and `Fe/EVM/World.lean` of fe-equivm-proofs-model), the compiler's
lowering, or a published test vector.
-/

open Fe.IR Fe.Sem Fe.Host Tests

structure Results where
  passed : Nat := 0
  failed : Array String := #[]

abbrev TestM := StateT Results IO

def check (name : String) (ok : Bool) (detail : String := "") : TestM Unit := do
  if ok then modify fun r => { r with passed := r.passed + 1 }
  else
    IO.println s!"FAIL {name} {detail}"
    modify fun r => { r with failed := r.failed.push name }

def hex (bytes : ByteArray) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.join (bytes.toList.map fun b =>
    s!"{digits[b.toNat / 16]!}{digits[b.toNat % 16]!}")

instance : BEq (OpResult Int) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

def stopsWith (o : Outcome Empty) (data : ByteArray) : Bool :=
  match o with
  | .exit (.stop out _) => out == data
  | _ => false

def reverts (o : Outcome α) (data : ByteArray) : Bool :=
  match o with
  | .exit (.revert out) => out == data
  | _ => false

def panics (o : Outcome α) (code : Nat) : Bool :=
  match o with
  | .exit (.panic c) => c == code
  | _ => false

def stopWorld : Outcome Empty → Option Reference.World
  | .exit (.stop _ w) => some w
  | _ => none

def describe (o : Outcome α) : String := o.describe fun _ => ""

/-- The Solidity selector of `signature`: the first four bytes of its Keccak-256. -/
def sel (signature : String) : Nat := bytesNat ((Keccak.keccak256 signature.toUTF8).extract 0 4)

/-- The signature of each arm the tests call, as the fixtures' sources write it. -/
def signatures : List (String × String) := [
  ("recv_Get", "get()"), ("recv_Set", "set(uint256)"),
  ("recv_Narrow", "narrow(uint8,uint8)"), ("recv_Signed", "signed(int32,int32)"),
  ("recv_Mixed", "mixed(int256,uint16)"), ("recv_Context", "context()"),
  ("recv_Area", "area(uint256,uint256)"), ("recv_Half", "half(uint256)"),
  ("recv_Grow", "grow(uint256)"), ("recv_Triangle", "triangle(uint256)"),
  ("recv_Collatz", "collatz(uint256,uint256)"), ("recv_Arg", "arg()"),
  ("recv_Effect", "effect()"), ("recv_Field", "field()"), ("recv_Maybe", "maybe(bool)"),
  ("recv_Pair", "pair()"), ("recv_Forward", "forward()"), ("recv_Session", "session()"),
  ("recv_PickThenWrite", "pickThenWrite(bool)"), ("recv_MaybeThenWrite", "maybeThenWrite(bool)"),
  ("recv_DirectThenWrite", "directThenWrite()"), ("recv_Tag", "tag()"), ("recv_TagVal", "tagVal()"),
  ("recv_Transfer", "transfer(address,uint256)"), ("recv_Approve", "approve(address,uint256)"),
  ("recv_TransferFrom", "transferFrom(address,address,uint256)"),
  ("recv_BalanceOf", "balanceOf(address)"), ("recv_Allowance", "allowance(address,address)"),
  ("recv_TotalSupply", "totalSupply()"), ("recv_MaybeWrite", "maybeWrite(bool)"),
  ("recv_Bad", "bad()"), ("recv_Check", "check()"), ("recv_Sum3", "sum3()"),
  ("recv_Flag", "flag()")]

/-- The selector of the arm named `name`, from its signature (not from the program). -/
def selectorOf (_ : Program) (name : String) : Nat :=
  sel (((signatures.find? (·.1 == name)).map (·.2)).getD name)

/-- A word of a signed integer: its two's complement. -/
def signed (n : Int) : Nat := (n % (2 ^ 256 : Int)).toNat

/-! ## Keccak-256 -/

def keccakTests : TestM Unit := do
  -- The empty string and "abc": the published Keccak-256 vectors.
  check "keccak256 empty"
    (hex (Keccak.keccak256 ByteArray.empty) ==
      "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470")
  check "keccak256 abc"
    (hex (Keccak.keccak256 "abc".toUTF8) ==
      "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45")
  -- The same sponge with SHA3's padding, against Python's `hashlib.sha3_256` of the bytes
  -- `i % 256` for `i < n`, around the 136-byte rate.
  let vectors := [
    (0, "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"),
    (1, "5d53469f20fef4f8eab52b88044ede69c77a6a68a60728609fc4a65ff531e7d0"),
    (135, "fded8fd9d6551c601eeb3b7c6bc5e5cfd8aad1d015b7e9aaa9c9b9475231d5e2"),
    (136, "cf3ccff92480a29160c2d38317c430e14749bfee1788106957dfe73f8c4930e5"),
    (137, "ce9d7dc90913ee5d92745019479a5352c6d6279bef18ed07dc0a83ee8084daca"),
    (272, "0b21ec4a8eff6d179e09ba9fe0ab08515b24e0923fbf419f5c30a38e64577db5"),
    (300, "815c06bbeb8520ce61add33a5f47bc558bf00e6361a5640c972d5d4634c58101")]
  for (n, digest) in vectors do
    let input : ByteArray := ⟨(List.range n).toArray.map (·.toUInt8)⟩
    check s!"sha3_256 {n}" (hex (Keccak.sha3_256 input) == digest)

/-! ## SHA-256: published vectors and Python's `hashlib.sha256` of `i % 256` for `i < n`,
around the 56- and 64-byte padding boundaries. -/

def sha256Tests : TestM Unit := do
  check "sha256 empty" (hex (Sha256.sha256 ByteArray.empty) ==
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
  check "sha256 abc" (hex (Sha256.sha256 "abc".toUTF8) ==
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
  for (n, digest) in [
      (55, "463eb28e72f82e0a96c0a4cc53690c571281131f672aa229e0d45ae59b598b59"),
      (56, "da2ae4d6b36748f2a318f23e7ab1dfdf45acdc9d049bd80e59de82a60895f562"),
      (64, "fdeab9acf3710362bd2658cdc9a29e8f9c757fcf9811603a8c447cd1d9151108"),
      (119, "da18797ed7c3a777f0847f429724a2d8cd5138e6ed2895c3fa1a6d39d18f7ec6"),
      (200, "1901da1c9f699b48f6b2636e65cbf73abf99d0441ef67f5c540a42f7051dec6f")] do
    let input : ByteArray := ⟨(List.range n).toArray.map (·.toUInt8)⟩
    check s!"sha256 {n}" (hex (Sha256.sha256 input) == digest)

/-! ## Arithmetic (`Fe/Sem/Int.lean`)

Expected values by hand, from the rules `lower_runtime.rs` and `Fe/EVM/Int.lean` give. -/

def arithTests : TestM Unit := do
  let u8 : IntTy := ⟨8, false⟩
  let i8 : IntTy := ⟨8, true⟩
  let u256 : IntTy := ⟨256, false⟩
  let i256 : IntTy := ⟨256, true⟩
  check "u8 checked add overflows" (u8.arith (.add .checked) 255 1 == .error (.panic 0x11))
  check "u8 checked add" (u8.arith (.add .checked) 254 1 == .ok 255)
  check "u8 wrapping add" (u8.arith (.add .wrapping) 255 2 == .ok 1)
  check "u256 wrapping add" (u256.arith (.add .wrapping) (2 ^ 256 - 1) 1 == .ok 0)
  check "u8 checked sub underflows" (u8.arith (.sub .checked) 0 1 == .error (.panic 0x11))
  check "i8 checked sub" (i8.arith (.sub .checked) (-128) 1 == .error (.panic 0x11))
  check "i8 wrapping sub" (i8.arith (.sub .wrapping) (-128) 1 == .ok 127)
  check "i8 checked mul" (i8.arith (.mul .checked) (-16) 8 == .ok (-128))
  check "i8 checked mul overflows" (i8.arith (.mul .checked) 16 8 == .error (.panic 0x11))
  check "i8 wrapping mul" (i8.arith (.mul .wrapping) 16 8 == .ok (-128))
  -- Division rounds towards zero; only MIN / -1 overflows; a zero divisor is Panic(0x12).
  check "i8 div rounds to zero" (i8.arith (.div .checked) (-7) 2 == .ok (-3))
  check "i8 MIN / -1 overflows" (i8.arith (.div .checked) (-128) (-1) == .error (.panic 0x11))
  check "i8 wrapping MIN / -1" (i8.arith (.div .wrapping) (-128) (-1) == .ok (-128))
  check "div by zero" (u8.arith (.div .wrapping) 1 0 == .error (.panic 0x12))
  check "rem by zero" (u8.arith .rem 1 0 == .error (.panic 0x12))
  check "i8 rem has the dividend's sign" (i8.arith .rem (-7) 2 == .ok (-1))
  check "i256 rem" (i256.arith .rem 7 (-2) == .ok 1)
  -- Signed right shift is floor division; a shift count is its bit pattern, so a negative
  -- count shifts every bit out.
  check "i8 shr floors" (i8.arith .shr (-7) 1 == .ok (-4))
  check "i8 shr by a negative count" (i8.arith .shr (-7) (-1) == .ok (-1))
  check "u8 shl drops bits" (u8.arith .shl 0x81 1 == .ok 2)
  check "i8 shl into the sign" (i8.arith .shl 64 1 == .ok (-128))
  check "i8 shl by a negative count" (i8.arith .shl 1 (-1) == .ok 0)
  check "u256 shl by 256" (u256.arith .shl 1 256 == .ok 0)
  -- Checked pow: a negative exponent reverts with no data; overflow is Panic(0x11).
  check "pow negative exponent" (i8.arith (.pow .checked) 2 (-1) == .error .revertEmpty)
  check "pow" (i8.arith (.pow .checked) (-2) 7 == .ok (-128))
  check "pow overflows" (i8.arith (.pow .checked) 2 7 == .error (.panic 0x11))
  check "pow of -1" (u256.arith (.pow .checked) 3 0 == .ok 1)
  check "u256 pow big exponent" (u256.arith (.pow .checked) 2 1000 == .error (.panic 0x11))
  -- Wrapping pow reads both operands as bit patterns: 254 ^ 255 mod 256 = 0.
  check "i8 wrapping pow" (i8.arith (.pow .wrapping) (-2) (-1) == .ok 0)
  check "u8 wrapping pow" (u8.arith (.pow .wrapping) 3 5 == .ok (243 : Int))
  check "u256 wrapping pow" (u256.arith (.pow .wrapping) 2 256 == .ok 0)
  check "i8 bitand" (i8.arith .bitAnd (-1) 5 == .ok 5)
  check "i8 bitor" (i8.arith .bitOr (-128) 1 == .ok (-127))
  check "i8 bitxor" (i8.arith .bitXor (-1) 1 == .ok (-2))
  check "i8 bitnot" (i8.bitNot 0 == -1)
  check "u8 bitnot" (u8.bitNot 0 == 255)
  check "i8 checked neg" (i8.neg .checked (-128) == .error (.panic 0x11))
  check "i8 wrapping neg" (i8.neg .wrapping (-128) == .ok (-128))
  check "u8 saturating add" (u8.saturating .add 200 100 == 255)
  check "i8 saturating sub" (i8.saturating .sub (-100) 100 == -128)
  -- A cast keeps a value the target has and wraps one it lacks.
  check "cast -1 to u8" (u8.wrap (-1) == 255)
  check "cast 255 to i8" (i8.wrap 255 == -1)
  check "cast -1 to u256" (u256.wrap (-1) == 2 ^ 256 - 1)
  check "leading zeros" (u8.leadingZeros 1 == 7)
  check "trailing zeros" (u8.trailingZeros 0 == 8)

/-! ## Host-boundary codecs (`Fe/Sem/Layout.lean`)

A hand-made type table, and the reference host.  The rules are the compiler's
(`lower_runtime.rs`'s `load_scalar`, `store_to_ptr`, `load_enum_from_ptr` and packed-lane writes;
`Fe/EVM/Storage.lean`). -/

def codecProgram : Program := {
  version := irVersion
  target := ⟨"evm", 256⟩
  types := #[
    { name := "u8", kind := .int 8 false, memory := some ⟨1, none⟩,
      storage := some ⟨1, none, some 1, #[]⟩, pinned := none, dynString := false,
      dropGlue := false, needsDrop := false, dropImpl := none },
    { name := "i8", kind := .int 8 true, memory := some ⟨1, none⟩,
      storage := some ⟨1, none, some 1, #[]⟩, pinned := none, dynString := false,
      dropGlue := false, needsDrop := false, dropImpl := none },
    { name := "bool", kind := .bool, memory := some ⟨1, none⟩,
      storage := some ⟨1, none, some 1, #[]⟩, pinned := none, dynString := false,
      dropGlue := false, needsDrop := false, dropImpl := none },
    { name := "E", kind := .enum #[⟨some "A", #[]⟩, ⟨some "B", #[]⟩],
      memory := some ⟨1, some (.enum 1 1 (some #[#[], #[]]))⟩,
      storage := some ⟨1, none, none, #[]⟩, pinned := none, dynString := false,
      dropGlue := false, needsDrop := false, dropImpl := none },
    -- An `Address`-like newtype: a `u256` field in a lane of 20 bytes.
    { name := "Address", kind := .struct #[⟨some "inner", 5⟩],
      memory := some ⟨32, some (.product (some #[0]))⟩,
      storage := some ⟨1, some #[⟨0, none, false, false, false⟩], some 20, #[true]⟩,
      pinned := none, dynString := false, dropGlue := false, needsDrop := false, dropImpl := none },
    { name := "u256", kind := .int 256 false, memory := some ⟨32, none⟩,
      storage := some ⟨1, none, none, #[]⟩, pinned := none, dynString := false,
      dropGlue := false, needsDrop := false, dropImpl := none }]
  funcs := #[]
  contract := default }

def run' (m : InterpM Reference.Env Reference.World α) (world : Reference.World := {}) : Outcome α :=
  exec m {} world

/-- The store typing (review 4's invariant counterexamples): a reference into a cell is typed by
    the cell's type, not by what the cell holds now, so a `u8` reference into a `u256` cell
    holding 3 is ill-typed before any store makes the cell hold 300. -/
def storeTypingTests : TestM Unit := do
  let p := codecProgram
  check "a reference into a cell of another type is ill-typed"
    (!refHasType p #[5] 0 (.cell 0 []) && refHasType p #[5] 5 (.cell 0 []))
  let st : InterpState := { cells := #[some (.int 300)], tys := #[0] }
  check "a cell holding a value outside its type is a violation"
    ((cellViolation p st).isSome)
  let st' : InterpState := { cells := #[some (.int 3)], tys := #[0] }
  check "a cell holding a value of its type is no violation" ((cellViolation p st').isNone)
  check "a machine with no frame is a violation" ((Machine.violation p st' ⟨[]⟩).isSome)

/-- A callee with a parameter it does not bind (`_`) has no input for it; a call still passes an
    argument for it, of a type the IR does not give (review 4, 2.2). -/
def unusedParamTests : TestM Unit := do
  let body : Body := { (default : Body) with
    paramCount := 2
    inputs := #[⟨.param 1 .memory false, .value 0⟩]
    values := #[{ (default : ValueInfo) with ty := 7 }] }
  let f : Func := { (default : Func) with kind := .body default false false 7 body }
  check "unbound parameter has no type" (BodyCtx.paramTys f == #[none, some 7]) (repr (BodyCtx.paramTys f) |>.pretty)

/-- A second effect argument at the place of a copy made for an earlier one is passed as the
    earlier one was: into the copy, at the part of the packed element the place reaches (MIR's
    `held` keeps the whole place). -/
def heldCopyTests : TestM Unit := do
  let place : Place := ⟨.root 0, #[.field 0], 0⟩
  let arg : EffectArg := ⟨1, place, true, none, some .storage⟩
  let passed : Ref := .cell 7 [.field 0]
  let copy : LaneCopy := ⟨7, .entryLane .storage 3 0 0 0 1 [], 1⟩
  let call : CallInProgress := ⟨0, 0, #[], arg, [], #[(0, passed)],
    #[(place, passed, copy)]⟩
  match run' (locateEffects codecProgram (default : Frame) call) with
  | .ok ([.invoke _ _ _ effects _], _) _ =>
    check "held copy keeps the part" ((repr effects).pretty == (repr #[(0, passed), (1, passed)]).pretty)
      (repr effects |>.pretty)
  | o => check "held copy keeps the part" false (describe o)

def codecTests : TestM Unit := do
  let p := codecProgram
  let h := Reference.host
  let fuel := p.types.size + 1
  let word := fun (w : Reference.World) (slot : Nat) => Reference.lookup w.storage slot
  -- A narrow signed integer is stored zero-extended: -1 as i8 is 0xff.
  match run' (storeState p h fuel .storage 0 none 1 (.int (-1))) with
  | .ok _ w => check "i8 store zero-extends" (word w 0 == 0xff) s!"{word w 0}"
  | o => check "i8 store zero-extends" false (describe o)
  -- A narrow integer is loaded truncated: 0x105 as u8 is 5, 0xff as i8 is -1.
  let with_ := fun (slot w : Nat) => ({ storage := [(slot, w)] } : Reference.World)
  match run' (loadState p h fuel .storage 0 none 0) (with_ 0 0x105) with
  | .ok v _ => check "u8 load truncates" (v == .int 5) (repr v |>.pretty)
  | o => check "u8 load truncates" false (describe o)
  match run' (loadState p h fuel .storage 0 none 1) (with_ 0 0xff) with
  | .ok v _ => check "i8 load sign" (v == .int (-1)) (repr v |>.pretty)
  | o => check "i8 load sign" false (describe o)
  -- A bool with its slot to itself is `word ≠ 0`; in a lane it is the lane's byte.
  match run' (loadState p h fuel .storage 0 none 2) (with_ 0 0x100) with
  | .ok v _ => check "bool word path" (v == .bool true)
  | o => check "bool word path" false (describe o)
  match run' (loadState p h fuel .storage 0 (some ⟨1, 1, true, true⟩) 2) (with_ 0 0x00ff) with
  | .ok v _ => check "bool lane path" (v == .bool false)
  | o => check "bool lane path" false (describe o)
  -- An enum's tag is truncated to its tag bits before the range check (Panic(0x21)).
  match run' (loadState p h fuel .storage 0 none 3) (with_ 0 0x101) with
  | .ok v _ => check "enum tag truncated" (v == .variant 1 #[])
  | o => check "enum tag truncated" false (describe o)
  check "enum tag out of range" (panics (run' (loadState p h fuel .storage 0 none 3) (with_ 0 2))
    0x21)
  -- A narrowed newtype in a shared lane: a value the lane lacks reverts with no data; one it
  -- has keeps the slot's other bytes.
  let lane : Lane := ⟨0, 20, true, true⟩
  check "narrowed lane store reverts"
    (reverts (run' (storeState p h fuel .storage 0 (some lane) 4 (.agg #[.int (2 ^ 160)])))
      ByteArray.empty)
  match run' (storeState p h fuel .storage 0 (some lane) 4 (.agg #[.int 5]))
      (with_ 0 (7 * 2 ^ 160 + 9)) with
  | .ok _ w => check "narrowed lane store" (word w 0 == 7 * 2 ^ 160 + 5) s!"{word w 0}"
  | o => check "narrowed lane store" false (describe o)
  -- The newtype as a whole field alone in its slot lies in its own 20-byte lane.
  match run' (loadState p h fuel .storage 0 none 4) (with_ 0 (2 ^ 200 + 3)) with
  | .ok v _ => check "newtype lane load" (v == .agg #[.int 3])
  | o => check "newtype lane load" false (describe o)
  -- In memory a bool is its byte: the top byte of the word at its address.
  match run' (do storeBytes p h fuel 0 5 (.int 1); loadBytes p h fuel .memory 0 2) with
  | .ok v _ => check "bool in memory is the top byte" (v == .bool false)
  | o => check "bool in memory is the top byte" false (describe o)
  match run' (do storeBytes p h fuel 0 1 (.int (-2)); loadBytes p h fuel .memory 0 1) with
  | .ok v _ => check "i8 in memory" (v == .int (-2))
  | o => check "i8 in memory" false (describe o)

/-! ## FeScalarStore

Expected behaviour from the exported model: `init` stores its argument in `Field.stored`
(slot 0), `recv_Get` returns `Evm_return_value_Sol_u256` of the slot, one ABI word in a fresh
32-byte buffer, `recv_Set` stores and returns no data, `runtime` reverts with no data on
calldata shorter than a selector or an unknown selector, and `nonPayable` reverts with no data
under call value; `sstore` in a static call fails with `Exit.static` (`Fe/EVM/World.lean`). -/

def scalarStoreTests : TestM Unit := do
  let p ← loadFixture "scalar_store"
  let get := calldata (selectorOf p "recv_Get") []
  let setTo := fun v => calldata (selectorOf p "recv_Set") [v]
  check "selectors" (selectorOf p "recv_Get" == 0x6d4ce63c && selectorOf p "recv_Set" == 0x60fe47b1)
  match deploy p [42] with
  | .ok out w =>
    check "init stores its argument" (w.storage == [(0, 42)] && out.isEmpty) s!"{w.storage}"
    check "get after init" (stopsWith (call p get w) (word 42)) (describe (call p get w))
    match stopWorld (call p (setTo 7) w) with
    | some w' =>
      check "set returns no data" (stopsWith (call p (setTo 7) w) ByteArray.empty)
      check "get after set" (stopsWith (call p get w') (word 7)) (describe (call p get w'))
    | none => check "set" false (describe (call p (setTo 7) w))
    check "wrong selector reverts" (reverts (call p (calldata 0x12345678 []) w) ByteArray.empty)
    check "short calldata reverts" (reverts (call p ⟨#[0x6d, 0x4c, 0xe6]⟩ w) ByteArray.empty)
    -- `set` with no argument word: `Sol::validate_runtime_head` reverts with no data.
    check "set without its argument reverts"
      (reverts (call p (calldata 0x60fe47b1 []) w) ByteArray.empty)
    check "callvalue on get reverts" (reverts (call p get w { callValue := 1 }) ByteArray.empty)
    check "set in a static call" (match call p (setTo 7) w { static := true } with
      | .exit .static => true
      | _ => false) (describe (call p (setTo 7) w { static := true }))
    -- `get` changes no state, so it succeeds in a static call.
    check "get in a static call" (stopsWith (call p get w { static := true }) (word 42))
  | o => check "init" false (describe o)
  check "init with call value reverts" (reverts (deploy p [42] { callValue := 1 }) ByteArray.empty)
  -- Constructor arguments missing: the decoder's bounds check reverts with no data.
  check "init without its argument reverts" (reverts (deploy p []) ByteArray.empty)
    (describe (deploy p []))

/-! ## Integer arms (`tests/fixtures/ints.fe`), by hand from the source -/

def intsTests : TestM Unit := do
  let p ← loadFixture "ints"
  let armIn := fun (env : Reference.Env) (name : String) (args : List Nat) =>
    call p (calldata (selectorOf p name) args) {} env
  let arm := armIn {}
  -- sum = 13, low = (13 >> 1) & 0x0f = 6, (13 - 6) * 2 / 3 % 7 = 4.
  check "narrow" (stopsWith (arm "recv_Narrow" [10, 3]) (word 4)) (describe (arm "recv_Narrow" [10, 3]))
  -- 200 + 100 overflows u8.
  check "narrow overflows" (panics (arm "recv_Narrow" [200, 100]) 0x11)
  -- An argument out of its type's range is rejected by the decoder.
  check "narrow argument out of range" (reverts (arm "recv_Narrow" [256, 1]) ByteArray.empty)
  -- a < b: -a.
  check "signed negates" (stopsWith (arm "recv_Signed" [signed (-3), 5]) (word 3))
  -- wrapping(7, -2) = (7 * -2) << 3 = -112; 7 / -2 = -3; 7 % -2 = 1: -112 - 3 - 1 - 5 = -121.
  check "signed" (stopsWith (arm "recv_Signed" [7, signed (-2)]) (word (signed (-121))))
    (describe (arm "recv_Signed" [7, signed (-2)]))
  -- (-9 >> 2) ** 2 = (-3) ** 2 = 9; small = -9; bits = 300; !(-9) = 8: 308.
  check "mixed" (stopsWith (arm "recv_Mixed" [signed (-9), 300]) (word 308))
    (describe (arm "recv_Mixed" [signed (-9), 300]))
  -- address ^ value ^ origin ^ block number, with value 0 and block number 0.
  check "context" (stopsWith (armIn { address := 0x1234, origin := 0x5678 } "recv_Context" [])
    (word (0x1234 ^^^ 0x5678)))

/-! ## Enums (`tests/fixtures/enums.fe`), by hand from the source -/

def enumsTests : TestM Unit := do
  let p ← loadFixture "enums"
  let arm := fun (name : String) (args : List Nat) =>
    call p (calldata (selectorOf p name) args) {}
  check "area of an empty shape" (stopsWith (arm "recv_Area" [0, 5]) (word 0))
  check "area of a square" (stopsWith (arm "recv_Area" [4, 4]) (word 16))
  check "area of a rect" (stopsWith (arm "recv_Area" [2, 3]) (word 6))
    (describe (arm "recv_Area" [2, 3]))
  check "half of an even value" (stopsWith (arm "recv_Half" [10]) (word 5))
  check "half of an odd value" (stopsWith (arm "recv_Half" [7]) (word 7))
  -- `mut inner` binds the payload where it lies in `current`, so `inner += 1` makes `current`
  -- `Square(6)`: the exported `recv_Grow` (`golden/enums.lean`) writes `current.set_Square_0`.
  check "grow" (stopsWith (arm "recv_Grow" [5]) (word 6)) (describe (arm "recv_Grow" [5]))

/-! ## Loops (`tests/fixtures/loops.fe`), by hand from the source -/

def loopsTests : TestM Unit := do
  let p ← loadFixture "loops"
  let arm := fun (name : String) (args : List Nat) =>
    call p (calldata (selectorOf p name) args) {}
  check "triangle 10" (stopsWith (arm "recv_Triangle" [10]) (word 55))
    (describe (arm "recv_Triangle" [10]))
  check "triangle 0" (stopsWith (arm "recv_Triangle" [0]) (word 0))
  -- 6 3 10 5 16 8 4 2 1: eight steps.
  check "collatz" (stopsWith (arm "recv_Collatz" [6, 100]) (word 8))
    (describe (arm "recv_Collatz" [6, 100]))
  check "collatz at its limit" (stopsWith (arm "recv_Collatz" [6, 3]) (word 3))

/-! ## Packed lanes (`tests/fixtures/lane_holds.fe`)

`a`, `b` and `c` share slot 0 (bytes 0, 1 and 2–3).  A `mut` access to a packed lane is a copy
stored back when the access ends, and before a successful halt (`docs/language/effects.md`,
MIR's `lower_call` and `halts.rs`); `halt()` returns the 32 bytes after the selector as ABI
`bytes`: the offset 32, the length 32, the bytes.  Expected
values by hand from the source and those rules. -/

def laneTests : TestM Unit := do
  let p ← loadFixture "lane_holds"
  -- Slot 0: `a`, `b`, `c` (bytes 0, 1, 2–3); slot 1: `small` (`a` byte 0, `b` byte 1);
  -- slot 2: `tagged.tag`, a `Bytes4` in 4 bytes; slot 3: `tagged.big`.
  let slot0 := fun (a b c : Nat) => a + b * 2 ^ 8 + c * 2 ^ 16
  let slot1 := fun (a b : Nat) => a + b * 2 ^ 8
  let world : Reference.World :=
    { storage := [(0, slot0 3 4 0x0102), (1, slot1 0x11 0x22), (2, 5)] }
  let payload := 0xabcdef
  let returned := fun (w : Nat) => word 32 ++ word 32 ++ word w
  let armIn := fun (env : Reference.Env) (name : String) (args : List Nat) =>
    call p (calldata (selectorOf p name) args) world env
  let arm := armIn {}
  let slot := fun (o : Outcome Empty) (n : Nat) => (stopWorld o).map (Reference.lookup ·.storage n)
  -- `bump_halt(mut a)` bumps the copy of `a` and halts: the copy is stored back first.
  let o := arm "recv_Arg" [payload]
  check "lane copy stored back at a halt"
    (stopsWith o (returned payload) && slot o 0 == some (slot0 4 4 0x0102)) (describe o)
  -- The copy `bump_maybe_halt` bumps is stored back when the call returns; `a += 10` then
  -- writes the lane itself.
  let o := arm "recv_Maybe" [0]
  check "lane copy stored back at return"
    (stopsWith o ByteArray.empty && slot o 0 == some (slot0 14 4 0x0102)) (describe o)
  let o := arm "recv_Maybe" [1]
  check "lane copy stored back at a callee's halt"
    (stopsWith o (returned 1) && slot o 0 == some (slot0 4 4 0x0102)) (describe o)
  -- Both paths of `Maybe` write `a`, so under a static call the first store fails.
  check "a written lane under a static call" (match armIn { static := true } "recv_Maybe" [0] with
    | .exit .static => true
    | _ => false)
  -- `a` provides both effects of `pair<u8, u8>`: one copy, bumped three times; then `a` and
  -- `c` provide `pair<u8, u16>`: `a` bumped twice and `c` by 10.
  let o := arm "recv_Pair" []
  check "one copy for every effect a field provides" (slot o 0 == some (slot0 8 4 0x010c))
    s!"{describe o} {slot o 0}"
  -- `mut small.b` as an effect: its copy is bumped and stored back at the halt.
  let o := arm "recv_Effect" [payload]
  check "copy of a nested field's lane" (slot o 1 == some (slot1 0x11 0x23)) (describe o)
  let o := arm "recv_Field" [payload]
  check "copy of a field's lane given to an effect" (slot o 0 == some (slot0 4 4 0x0102))
  -- `forward` bumps the copy and passes the same copy on to `bump_effect_halt`.
  let o := arm "recv_Forward" [payload]
  check "a forwarded copy" (slot o 0 == some (slot0 3 6 0x0102)) (describe o)
  -- A projection's session holds the copy of `small.a` its grant reaches; the halt inside
  -- the session stores it back without running the slide.
  let o := arm "recv_Session" [payload]
  check "a copy held by a session is stored back at a halt"
    (stopsWith o (returned payload) && slot o 1 == some (slot1 5 0x22)) (describe o)
  -- A write to a lane after the access to it has ended is not undone at the halt.
  for c in [0, 1] do
    let o := arm "recv_PickThenWrite" [c]
    check s!"pick then write {c}" (slot o 1 == some (slot1 7 8)) (describe o)
    let o := arm "recv_MaybeThenWrite" [c]
    check s!"maybe then write {c}" (slot o 1 == some (slot1 0x11 9)) (describe o)
  let o := arm "recv_DirectThenWrite" []
  check "direct then write" (slot o 1 == some (slot1 7 0x22)) (describe o)
  -- `Bytes4` lies in its 4-byte lane: the copy `set_tag` writes is stored back at return.
  let o := arm "recv_Tag" []
  check "tag" (slot o 2 == some 0x01ffc9a7) (describe o)
  -- `mut tagged.tag.val` is the field of the narrowed newtype, in the same lane.
  let o := arm "recv_TagVal" [payload]
  check "tag value" (slot o 2 == some 6) (describe o)

/-! ## The first code review's scenarios (`tests/fixtures/ir/review.fe`)

Expected values by hand from the source and runtime lowering: a packed field an arm writes is
written at the store (`synthetic.rs` passes it as a reference, `body.rs` writes the lane); a
temporary holds each iteration's value; a borrow of a bool alone at the low end of its slot
reads the whole word. -/

def reviewTests : TestM Unit := do
  let p ← loadFixture "review"
  -- `init(_ unused, value)` takes the second word: `b` (slot 0, byte 1) = 7.
  match deploy p [99, 7] with
  | .ok _ w =>
    check "init with an unused argument" (Reference.lookup w.storage 0 == 7 * 2 ^ 8)
      s!"{w.storage}"
    let armIn := fun (env : Reference.Env) (name : String) (args : List Nat) =>
      call p (calldata (selectorOf p name) args) w env
    let arm := armIn {}
    check "an unwritten packed field under a static call"
      (stopsWith (armIn { static := true } "recv_MaybeWrite" [0]) ByteArray.empty)
    check "a written packed field under a static call"
      (match armIn { static := true } "recv_MaybeWrite" [1] with
        | .exit .static => true
        | _ => false)
    check "a lane store reverts before a later overflow"
      (reverts (arm "recv_Bad" []) ByteArray.empty) (describe (arm "recv_Bad" []))
    check "storage holds a store at once" (stopsWith (arm "recv_Check" []) (word (1 + 7 * 2 ^ 8)))
      (describe (arm "recv_Check" []))
    check "a temporary in a loop" (stopsWith (arm "recv_Sum3" []) (word 3))
      (describe (arm "recv_Sum3" []))
    check "a borrowed bool reads its whole word" (stopsWith (arm "recv_Flag" []) (word 1))
      (describe (arm "recv_Flag" []))
  | o => check "review init" false (describe o)

/-! ## ERC20 (`tests/fixtures/erc20.fe`)

Expected values by hand from the source and the Solidity ABI and storage layout: `balances`
at slot 0, `allowances` at slot 1, `total_supply` at slot 2, an entry of a map at
`keccak256(key ++ root)` (`Fe/EVM/World.lean`'s `mapSlot`); the events' first topic is the
hash of their signature, the indexed fields follow, the data is the value word.  They agree with
the exported model (`golden/erc20.lean`), which reaches entries through std's `locate`. -/

def mapSlot (key root : Nat) : Nat := Reference.bigEndian (Keccak.keccak256 (word key ++ word root))

def eventTopic (signature : String) : Nat := Reference.bigEndian (Keccak.keccak256 signature.toUTF8)

def erc20Tests : TestM Unit := do
  let p ← loadFixture "erc20"
  let (a, b, c, spender) := (0xaaaa, 0xbbbb, 0xcccc, 0x5555)
  let transferTopic := eventTopic "Transfer(address,address,uint256)"
  let approvalTopic := eventTopic "Approval(address,address,uint256)"
  let balance := fun (w : Reference.World) (owner : Nat) => Reference.lookup w.storage (mapSlot owner 0)
  let allowance := fun (w : Reference.World) (owner who : Nat) =>
    Reference.lookup w.storage (mapSlot who (mapSlot owner 1))
  let callFrom := fun (sender : Nat) (name : String) (args : List Nat) (w : Reference.World) =>
    call p (calldata (selectorOf p name) args) w { caller := sender }
  match deploy p [1000] { caller := a } with
  | .ok _ w =>
    check "erc20 init" (balance w a == 1000 && Reference.lookup w.storage 2 == 1000)
    check "erc20 init log" (w.logs == #[(#[transferTopic, 0, a], word 1000)]) s!"{w.logs.size}"
    let w := { w with logs := #[] }
    let o := callFrom a "recv_Transfer" [b, 300] w
    check "transfer returns true" (stopsWith o (word 1)) (describe o)
    match stopWorld o with
    | some w1 =>
      check "transfer moves the value" (balance w1 a == 700 && balance w1 b == 300)
      check "transfer log" (w1.logs == #[(#[transferTopic, a, b], word 300)])
      let w1 := { w1 with logs := #[] }
      check "balanceOf" (stopsWith (callFrom c "recv_BalanceOf" [a] w1) (word 700))
      check "totalSupply" (stopsWith (callFrom c "recv_TotalSupply" [] w1) (word 1000))
      check "transfer more than the balance"
        (reverts (callFrom a "recv_Transfer" [b, 2000] w1)
          (assertData "ERC20: insufficient balance"))
      match stopWorld (callFrom a "recv_Approve" [spender, 50] w1) with
      | some w2 =>
        check "approve" (allowance w2 a spender == 50 &&
          w2.logs == #[(#[approvalTopic, a, spender], word 50)])
        let w2 := { w2 with logs := #[] }
        check "allowance" (stopsWith (callFrom c "recv_Allowance" [a, spender] w2) (word 50))
        let o := callFrom spender "recv_TransferFrom" [a, c, 30] w2
        match stopWorld o with
        | some w3 =>
          check "transferFrom" (stopsWith o (word 1) && allowance w3 a spender == 20 &&
            balance w3 a == 670 && balance w3 c == 30 &&
            w3.logs == #[(#[transferTopic, a, c], word 30)])
        | none => check "transferFrom" false (describe o)
        check "transferFrom more than the allowance"
          (reverts (callFrom spender "recv_TransferFrom" [a, c, 100] w2)
            (assertData "ERC20: insufficient allowance"))
      | none => check "approve" false
    | none => check "transfer" false (describe o)
    -- An address argument with bits above the low 160 is rejected by the decoder.
    check "dirty address reverts"
      (reverts (callFrom a "recv_Transfer" [2 ^ 160 + b, 1] w) ByteArray.empty)
    -- `balances[to] + value` overflows u256: Panic(0x11).
    let full := { w with storage := (mapSlot b 0, 2 ^ 256 - 1) :: w.storage }
    check "transfer overflows the receiver's balance"
      (panics (callFrom a "recv_Transfer" [b, 1] full) 0x11)
    -- A transfer in a static call fails at its first store.
    check "transfer in a static call" (match call p (calldata (selectorOf p "recv_Transfer") [b, 1]) w
        { caller := a, static := true } with
      | .exit .static => true
      | _ => false)
  | o => check "erc20 init" false (describe o)

/-! ## Ill-formed programs

A broken invariant is `malformed`, never absorbed.  Hand-built fragments. -/

def u256Info : TypeInfo where
  name := "u256"
  kind := .int 256 false
  memory := some ⟨32, none⟩
  storage := some ⟨1, none, none, #[]⟩
  pinned := none
  dynString := false
  dropGlue := false
  needsDrop := false
  dropImpl := none

def stringInfo : TypeInfo := { u256Info with name := "String<3>", kind := .string 3 }

def miniValue : ValueInfo where
  ty := 0
  «mutable» := false
  definition := .entryParam 0
  name := none

def miniBody (blocks : Array Block) (values : Nat) (inputs : Array Input)
    (roots : Array RootInfo) : Body where
  paramCount := (inputs.filter (·.input matches .param ..)).size
  inputs := inputs
  values := Array.replicate values miniValue
  roots := roots
  blocks := blocks
  entry := 0
  unsafeSplits := #[]
  drops := some ⟨#[], #[], #[]⟩
  entries := #[]
  requirements := #[]

/-- A program of one function whose body is `blocks` over the values `values` (all `u256`). -/
def mini (blocks : Array Block) (values : Nat) (inputs : Array Input := #[])
    (roots : Array RootInfo := #[]) : Program where
  version := irVersion
  target := ⟨"evm", 256⟩
  types := #[u256Info, stringInfo]
  funcs := #[⟨"f", true, .body .func false false 0 (miniBody blocks values inputs roots)⟩]
  contract := default

def fieldProvider : RootInfo where
  kind := .provider ⟨0, 0, true, .contractField 0, .place, .storage, none⟩
  ty := 0
  space := .storage
  «mutable» := true

def isMalformed (o : Outcome α) : Bool :=
  match o with
  | .spec (.malformed _) => true
  | _ => false

/-- A program whose one function returns the constant `(true, 42)`. -/
def kernelProg : Program :=
  let pair : TypeInfo := { u256Info with name := "(bool, u256)", kind := .tuple #[2, 0] }
  let boolInfo : TypeInfo := { u256Info with name := "bool", kind := .bool }
  let p := mini #[⟨#[], #[{ id := 0, kind := .define 0 (.const (.value
    (.tuple 3 #[.bool 2 true, .int 0 ⟨42⟩]))) }], .return (some ⟨0, .copy⟩)⟩] 1
  { p with types := p.types ++ #[boolInfo, pair] }

/-- The kernel evaluates a concrete run through `runBounded` (`runFuel`): no definition on the way
    is well-founded.  This keeps kernel evaluation of runs from regressing. -/
example : (match exec (callFunc kernelProg Reference.host 0 #[]
    (runner := runBounded 100 kernelProg Reference.host)) {} {} with
  | .ok (.agg xs) _ => xs.size == 2
  | _ => false) = true := by decide +kernel

/-- The kernel evaluates `checkConst` (structural, with `checkConsts`) on an aggregate constant. -/
example : (checkConst kernelProg "k" (.tuple 3 #[.bool 2 true, .int 0 ⟨42⟩]) matches .ok ()) = true := by
  decide +kernel

/-- A cast between deep newtype chains (the progress prover's counterexample): peeling the
    source's chain and wrapping the target's each take the table's depth, not the two together. -/
def deepCastTests : TestM Unit := do
  let u8 : TypeInfo := { u256Info with name := "u8", kind := .int 8 false }
  let nt := fun (n : Nat) (inner : TypeId) =>
    ({ u256Info with name := s!"N{n}", kind := .struct #[⟨none, inner⟩] } : TypeInfo)
  let p : Program := { mini #[] 0 with types := #[u8, nt 1 0, nt 2 1, nt 3 2, nt 4 3] }
  let wrap := fun (v : Value) => Value.agg #[v]
  let v := wrap (wrap (wrap (wrap (.int 5))))
  check "a cast between deep newtype chains"
    (match exec (castValue p (p.types.size + 1) 4 4 v : InterpM Reference.Env Reference.World Value)
        {} {} with
      | .ok w _ => w == v
      | _ => false)

def isObligation (o : Outcome α) (ob : Obligation) : Bool :=
  match o with
  | .spec (.obligation o' _) => o' == ob
  | _ => false

def malformedTests : TestM Unit := do
  let ret : Terminator := .return none
  let constant := fun (result : Nat) (c : ConstValue) =>
    ({ id := 0, kind := .define result (.const (.value c)) } : Statement)
  let runMini := fun (p : Program) (args : Array Value) =>
    exec (callFunc p Reference.host 0 args) {} {}
  check "definition of a value the body does not have" (isMalformed (runMini
    (mini #[⟨#[], #[constant 5 (.int 0 ⟨1⟩)], ret⟩] 1) #[]))
  check "a jump with too few arguments" (isMalformed (runMini
    (mini #[⟨#[], #[], .goto ⟨1, #[]⟩⟩, ⟨#[0], #[], ret⟩] 1) #[]))
  check "a byte constant of odd length" (isMalformed (runMini
    (mini #[⟨#[], #[constant 0 (.bytes 1 "abc")], ret⟩] 1) #[]))
  check "a byte constant that is no hex" (isMalformed (runMini
    (mini #[⟨#[], #[constant 0 (.bytes 1 "zz")], ret⟩] 1) #[]))
  check "a call with too many arguments" (isMalformed (runMini (mini #[⟨#[], #[], ret⟩] 0)
    #[.int 1]))
  check "an effect with no effect argument" (isMalformed (runMini
    (mini #[⟨#[], #[], ret⟩] 0 (roots := #[fieldProvider])) #[]))
  check "a block end marked unreachable is a frontend obligation" (isObligation (runMini
    (mini #[⟨#[], #[], .unreachable⟩] 0) #[]) .unreachable)
  check "a constant out of its type's range" (isMalformed (runMini
    (mini #[⟨#[], #[constant 0 (.int 0 ⟨-1⟩)], ret⟩] 1) #[]))
  -- Definitions before uses (`checkDefinedBeforeUse`): v0 is a statement's result, v1 the
  -- entry parameter.
  let defined := fun (blocks : Array Block) =>
    let body := miniBody blocks 2 #[] #[]
    let value := { miniValue with definition := .statement 1 0 }
    checkDefinedBeforeUse "f" { body with values := body.values.set! 0 value } matches .ok ()
  let use : Terminator := .return (some ⟨0, .copy⟩)
  check "a use on every path after its definition is accepted" (defined
    (#[⟨#[], #[], .goto ⟨1, #[]⟩⟩, ⟨#[], #[constant 0 (.int 0 ⟨1⟩)], .goto ⟨2, #[]⟩⟩,
      ⟨#[], #[], use⟩]))
  check "a use with no definition is rejected" (!defined
    (#[⟨#[], #[], .goto ⟨1, #[]⟩⟩, ⟨#[], #[], use⟩]))
  check "a use before its definition in a block is rejected" (!defined
    (#[⟨#[], #[], .goto ⟨1, #[]⟩⟩, ⟨#[], #[⟨1, .end 0⟩, constant 0 (.int 0 ⟨1⟩)], ret⟩]))
  check "a use defined on one path only is rejected" (!defined
    (#[⟨#[], #[], .branch ⟨1, .copy⟩ ⟨1, #[]⟩ ⟨2, #[]⟩⟩,
      ⟨#[], #[constant 0 (.int 0 ⟨1⟩)], .goto ⟨2, #[]⟩⟩, ⟨#[], #[], use⟩]))
  -- Typing and well-formedness (`Fe/IR/Verify.lean`): each fragment that is `malformed` when
  -- run above is rejected statically.
  -- v0 is the first statement's result.
  let ctx := fun (p : Program) => BodyCtx.mk p "f" p.funcs[0]! (match p.funcs[0]!.kind with
    | .body _ _ _ _ b => { b with values := b.values.set! 0 { miniValue with definition := .statement 0 0 } }
    | _ => default)
  let wellFormed := fun (p : Program) => ((ctx p).typing *> (ctx p).checkWellFormed) matches .ok ()
  check "a byte constant of odd length is rejected" (!wellFormed
    (mini #[⟨#[], #[constant 0 (.bytes 1 "abc")], ret⟩] 1))
  check "a byte constant that is no hex is rejected" (!wellFormed
    (mini #[⟨#[], #[constant 0 (.bytes 1 "zz")], ret⟩] 1))
  check "a constant out of range is rejected" (!wellFormed
    (mini #[⟨#[], #[constant 0 (.int 0 ⟨-1⟩)], ret⟩] 1))
  check "a constant in range is accepted" (wellFormed
    (mini #[⟨#[], #[constant 0 (.int 0 ⟨1⟩)], .return (some ⟨0, .copy⟩)⟩] 1))
  check "a constant of another type than its value is rejected" (!wellFormed
    (mini #[⟨#[], #[constant 0 (.bool 0 true)], ret⟩] 1))
  check "a store of another type is rejected" (!wellFormed (mini
    #[⟨#[], #[⟨0, .store ⟨.root 0, #[], 1⟩ ⟨0, .copy⟩⟩], ret⟩] 1
    (roots := #[⟨.localSlot none, 1, .memory, true⟩])))
  check "a zero-bit integer type is rejected"
    (!(checkTypeTable { mini #[] 0 with types := #[{ u256Info with kind := .int 0 false }] } matches .ok ()))
  check "a type that contains itself is rejected"
    (!(checkTypeTable { mini #[] 0 with types := #[{ u256Info with kind := .tuple #[0] }] } matches .ok ()))
  -- Drops that can run, and bodies that cannot return (`checkExecutable`): f1 cannot return.
  let executable := fun (mayReturn : Bool) (blocks : Array Block) =>
    let p := mini blocks 2
    let f := { p.funcs[0]! with mayReturn }
    let p := { p with funcs := #[f, { f with name := "g", mayReturn := false }] }
    checkExecutable p f (miniBody blocks 2 #[] #[]) matches .ok ()
  let stop : Statement := ⟨0, .define 1 (.call "" 1 #[] #[])⟩
  let drop : Statement := ⟨1, .drop (.value 0)⟩
  check "a drop after a call that cannot return needs no elaboration" (executable true
    #[⟨#[], #[stop, drop], ret⟩])
  check "a drop before a call that cannot return needs elaboration" (!executable true
    #[⟨#[], #[drop, stop], ret⟩])
  check "a drop reached only past a call that cannot return needs no elaboration"
    (executable true #[⟨#[], #[stop], .goto ⟨1, #[]⟩⟩, ⟨#[], #[drop], ret⟩])
  check "a body that cannot return reaches no return" (!executable false #[⟨#[], #[], ret⟩])
  check "a body that cannot return may end in a call that cannot" (executable false
    #[⟨#[], #[stop], ret⟩])

/-! ## Halts given views (code review 3, D5)

`return_data` takes views of its offset and length; given views, it reads the scalars, as every
other builtin does.  By hand: a slot holding 32, viewed for both, returns memory `[32, 64)`,
whose first byte the body set to 9. -/

def haltTests : TestM Unit := do
  let viewTy : TypeInfo := { u256Info with name := "view u256", kind := .capability .view 0 }
  let slot : Place := ⟨.root 0, #[], 0⟩
  let statements : Array Statement := #[
    ⟨0, .define 0 (.const (.value (.int 0 ⟨32⟩)))⟩,
    ⟨1, .store slot ⟨0, .copy⟩⟩,
    ⟨2, .define 1 (.makeView slot .read)⟩,
    ⟨3, .define 3 (.const (.value (.int 0 ⟨9⟩)))⟩,
    ⟨4, .define 4 (.call "" 2 #[⟨0, .copy⟩, ⟨3, .copy⟩] #[])⟩,
    ⟨5, .define 2 (.call "" 1 #[⟨1, .copy⟩, ⟨1, .copy⟩] #[])⟩]
  let body := miniBody #[⟨#[], statements, .return none⟩] 5 #[]
    #[⟨.localSlot none, 0, .memory, true⟩]
  let body := { body with values := body.values.set! 1 { miniValue with ty := 2 } }
  let p : Program := { mini #[] 0 with
    types := #[u256Info, stringInfo, viewTy]
    funcs := #[⟨"f", true, .body .func false false 0 body⟩,
      ⟨"return_data", false, .intrinsic (.builtin .ReturnData) #[2, 2] 0 #[]⟩,
      ⟨"mstore8", true, .intrinsic (.builtin .Mstore8) #[0, 0] 0 #[]⟩] }
  let expected : ByteArray := ⟨#[9] ++ Array.replicate 31 0⟩
  check "return_data given views reads their scalars"
    (match exec (callFunc p Reference.host 0 #[]) {} {} with
      | .exit (.stop data _) => data == expected
      | _ => false)
  -- `return_word` halts with the word's 32 bytes, big-endian: 258 is `[.., 1, 2]`.
  let statements : Array Statement := #[
    ⟨0, .define 0 (.const (.value (.int 0 ⟨258⟩)))⟩,
    ⟨1, .define 1 (.call "" 1 #[⟨0, .copy⟩] #[])⟩]
  let p : Program := { mini #[] 0 with
    funcs := #[⟨"f", true, .body .func false false 0
        (miniBody #[⟨#[], statements, .return none⟩] 2 #[] #[])⟩,
      ⟨"return_word", false, .intrinsic (.builtin .ReturnWord) #[0] 0 #[]⟩] }
  check "return_word halts with the word's bytes"
    (match exec (callFunc p Reference.host 0 #[]) {} {} with
      | .exit (.stop data _) => data == ⟨Array.replicate 30 0 ++ #[1, 2]⟩
      | _ => false)
  -- The constructor arguments' view (`std::evm::CodeArgs`) holds the code offset they start at.
  let argsInfo : TypeInfo := { u256Info with name := "CodeArgs", kind := .struct #[⟨some "base", 0⟩] }
  let tupInfo : TypeInfo := { u256Info with name := "(u256, u256, u256)", kind := .tuple #[0, 0, 0] }
  let unitInfo : TypeInfo := { u256Info with name := "()", kind := .tuple #[] }
  let p : Program := { mini #[] 0 with types := #[u256Info, stringInfo, argsInfo] }
  check "constructor arguments are a view of the code at their offset"
    (match exec (codeArgsValue p 2 7) {} {} with
      | .ok v _ => v == .agg #[.int 7]
      | _ => false)
  -- Synthetic `initEntry`: `size < own` reverts empty, and `size >= own` calls `decode.decode`
  -- with `#[.agg #[.int own], .int 0, .int (size - own)]` without allocating memory.
  let decodeInputs : Array Input := #[
    ⟨.param 0 .memory false, .value 0⟩,
    ⟨.param 1 .memory false, .value 1⟩,
    ⟨.param 2 .memory false, .value 2⟩]
  let decodeBody := miniBody #[⟨#[], #[
    ⟨0, .define 3 (.projectValue ⟨0, .copy⟩ #[.field 0])⟩,
    ⟨1, .define 4 (.aggregateMake 3 #[⟨3, .copy⟩, ⟨1, .copy⟩, ⟨2, .copy⟩])⟩],
    .return (some ⟨4, .copy⟩)⟩] 5 decodeInputs #[]
  let initBody := miniBody #[⟨#[], #[
    ⟨0, .define 3 (.const (.value (.int 0 ⟨0⟩)))⟩,
    ⟨1, .define 6 (.call "" 2 #[⟨3, .copy⟩, ⟨0, .copy⟩] #[])⟩,
    ⟨2, .define 4 (.const (.value (.int 0 ⟨1⟩)))⟩,
    ⟨3, .define 7 (.call "" 2 #[⟨4, .copy⟩, ⟨1, .copy⟩] #[])⟩,
    ⟨4, .define 5 (.const (.value (.int 0 ⟨2⟩)))⟩,
    ⟨5, .define 8 (.call "" 2 #[⟨5, .copy⟩, ⟨2, .copy⟩] #[])⟩],
    .return none⟩] 9 decodeInputs #[]
  let initProg : Program := {
    version := irVersion
    target := ⟨"evm", 256⟩
    types := #[u256Info, stringInfo, argsInfo, tupInfo, unitInfo]
    funcs := #[
      ⟨"decode", true, .body .func false false 3 decodeBody⟩,
      ⟨"init", true, .body .init false false 4 initBody⟩,
      ⟨"sstore", true, .intrinsic (.builtin .Sstore) #[0, 0] 4 #[]⟩]
    contract := {
      name := none
      fields := #[]
      codeSlotCount := 0
      init := {
        func := 1
        payable := true
        argsTy := 3
        argFields := #[0, 1, 2]
        decode := some { decode := 0, inputTy := 2 }
        effects := #[] }
      runtime := { rootProvider := none, arms := #[] } } }
  check "initEntry reverts empty when codeSize < currentCodeRegionLen"
    (match exec (initEntry initProg Reference.host)
        { code := ⟨#[1, 2, 3, 4, 5]⟩, codeRegionLen := 6 } {} with
      | .exit (.revert data) => data.isEmpty
      | _ => false)
  check "initEntry calls decode_from_bounded with CodeArgs and allocates no memory"
    (match exec (initEntry initProg Reference.host)
        { code := ⟨#[1, 2, 3, 4, 5, 6, 7]⟩, codeRegionLen := 4 } {} with
      | .ok out w =>
        out.isEmpty && w.memory.isEmpty &&
        Reference.lookup w.storage 0 == 4 &&
        Reference.lookup w.storage 1 == 0 &&
        Reference.lookup w.storage 2 == 3
      | _ => false)

/-! ## Immutables (`tests/fixtures/immutables.fe`)

`init(100)` leaves `config = {small: 7, on: true, limit: 100}`, `words = [100, 2]` in the
deployed code's tail and `count = 1` in storage; by hand from the source. -/

def immutablesTests : TestM Unit := do
  let p ← loadFixture "immutables"
  match deploy p [100] with
  | .ok immutables w =>
    check "immutables are words of the deployed code" (immutables.size == 32 * p.contract.codeSlotCount)
    let arm := fun (sig : String) (args : List Nat) (w : Reference.World) =>
      callDeployed p immutables (calldata (sel sig) args) w
    check "an immutable struct" (stopsWith (arm "limit()" [] w) (word 107)) (describe (arm "limit()" [] w))
    check "an immutable array" (stopsWith (arm "sum()" [] w) (word 102))
    let o := arm "bump(uint256)" [500] w
    check "an immutable as an effect" (stopsWith o (word 101)) (describe o)
    match stopWorld o with
    | some w => check "and a field in storage" (stopsWith (arm "bump(uint256)" [5] w) (word 106))
    | none => pure ()
  | o => check "immutables init" false (describe o)

/-! ## Message calls (`tests/fixtures/trust.fe`)

`Ask { target }` calls `target` with `ChildMsg::Get` (selector 1) and returns the word it
answers; the reference host answers from its table of callees. -/

def callTests : TestM Unit := do
  let p ← loadFixture "trust"
  match deploy p [] with
  | .ok _ w =>
    let target := 0x7777
    let o := call p (calldata 0x11 [target]) w { callees := [(target, .returns (word 42))] }
    check "a message call's answer" (stopsWith o (word 42)) (describe o)
    -- `Address::call` decodes the answer strictly and bubbles a revert's data
    -- (`std/src/evm/effects.fe`): the identity precompile answers with the 4-byte input, too
    -- short for a word; an account with no code answers with nothing; a reverting callee's data
    -- is the revert's.
    check "a short answer reverts" (reverts (call p (calldata 0x11 [4]) w) ByteArray.empty)
    check "an account with no code" (reverts (call p (calldata 0x11 [5]) w) ByteArray.empty)
    check "a callee's revert is bubbled" (reverts
      (call p (calldata 0x11 [6]) w { callees := [(6, .reverts (word 9))] }) (word 9))
  | o => check "trust init" false (describe o)

/-! ## The second code review's scenarios (`tests/fixtures/ir/review2.fe`)

By hand from the source: destructors run in order, each part read right before its destructor
(`drops.rs`); a `SolArray<u8>` packs its elements into lanes its codec reads and writes. -/

def review2Tests : TestM Unit := do
  let p ← loadFixture "review2"
  let arm := fun (sig : String) (args : List Nat) => call p (calldata (sel sig) args) {}
  check "array elements are destroyed in order" (reverts (arm "array()" []) (assertData "one"))
    (describe (arm "array()" []))
  check "fields are destroyed in order" (reverts (arm "fields(uint256)" [1]) (assertData "one"))
  check "the second field" (reverts (arm "fields(uint256)" [0]) (assertData "two"))
  check "a forgotten field is not destroyed" (stopsWith (arm "forgotten()" []) (word 0))
    (describe (arm "forgotten()" []))
  check "a payload is destroyed in its variant" (reverts (arm "option(bool)" [1]) (assertData "two"))
  check "no payload, nothing destroyed" (stopsWith (arm "option(bool)" [0]) (word 0))
  check "packed elements" (stopsWith (arm "push(uint8)" [7]) (word 2008))
    (describe (arm "push(uint8)" [7]))
  check "a mut borrow of a packed element" (stopsWith (arm "bump()" []) (word 6))
    (describe (arm "bump()" []))
  check "pop clears an element" (stopsWith (arm "pop()" []) (word 1001))
    (describe (arm "pop()" []))

/-! ## The third code review's scenarios (`tests/fixtures/ir/review3.fe`)

By hand from the source.  `pds`'s elements lie in slot `0x1002`, `hs`'s in `0x1003`, `small` in
slot 4 (`a` its low byte); `e`'s tag in slot 0 and its payload in slot 1. -/

def review3Tests : TestM Unit := do
  let p ← loadFixture "review3"
  let arm := fun (sig : String) (args : List Nat) (w : Reference.World) =>
    call p (calldata (sel sig) args) w
  let slot := fun (o : Outcome Empty) (n : Nat) => (stopWorld o).map (Reference.lookup ·.storage n)
  let put := fun (old v : Nat) => arm "put(uint256,uint8)" [0, v] { storage := [(0x1002, old)] }
  -- D1: the element a write replaces is read with the codec's `get` and destroyed.
  check "a written element is stored" (slot (put 0 1) 0x1002 == some 1) (describe (put 0 1))
  check "the element a write replaces is destroyed" (reverts (put 1 2) (assertData "one"))
    (describe (put 1 2))
  check "a destroyed element that does not revert" (slot (put 3 2) 0x1002 == some 2)
  -- D2: the callee's halt stores back the caller's copies, the element's first; its `set`
  -- halts again, and that halt ends the run: `small.a` is not stored back.
  let both := arm "both(uint8)" [7] {}
  check "a halt in a store-back of a halt" (stopsWith both (word 32 ++ word 32 ++ word 7)) (describe both)
  check "the copies after it are not stored back" (slot both 4 == some 0 && slot both 0x1003 == some 0)
  -- D3: the destruction of the value a write replaces reads its tag alone.
  let replace := fun (tag payload : Nat) => arm "replace()" [] { storage := [(0, tag), (1, payload)] }
  check "a destroyed variant without drop glue is not read" (stopsWith (replace 1 99) (word 0))
    (describe (replace 1 99))
  check "the variant written" (slot (replace 1 99) 0 == some 1 && slot (replace 1 99) 1 == some 0)
  check "a destroyed variant with drop glue" (reverts (replace 0 1) (assertData "one"))
  check "a destroyed tag out of range" (panics (replace 5 0) 0x21) (describe (replace 5 0))
  -- Iterating a packed array: elements 1, 2, 3, each bumped by 10 through a `mut` loop.
  let sweep := arm "sweep()" [] {}
  check "iterating a packed array" (stopsWith sweep (word 36013)) (describe sweep)
  -- Review 5 (C2.1): `locate` gives offset 256 for key 32; the checked runner finds every step
  -- well-typed (an entry lane's offset is any word).
  let checkedPut := exec (runtime p Reference.host (runChecked p Reference.host 100000))
    { calldata := calldata (sel "put(uint256,uint8)") [32, 0] } {}
  check "a packed element at offset 256, checked" (match checkedPut with
    | .spec _ => false
    | _ => true) (describe checkedPut)
  -- `panic_with_value(v)` reverts with `v`'s encoding, a word.
  let fail := arm "fail(uint256)" [77] {}
  check "a panic with a value" (reverts fail (word 77)) (describe fail)

/-! ## The fourth code review's scenarios (`tests/fixtures/ir/review4.fe`)

By hand: `reassign(5)` binds a reference into variant `A` of a local enum, reassigns the enum to
`B(true)` and matches again: 5 + 100.  The reference outlives its access, into a variant the
enum no longer is; the checked runner finds the machine well-typed after every step.
`second(x)` calls a function with an unbound `_` parameter. -/

def review4Tests : TestM Unit := do
  let p ← loadFixture "review4"
  check "review4 passes the checker" (p.check matches .ok ()) (match p.check with
    | .error e => e
    | .ok _ => "")
  let checked := fun (sig : String) (args : List Nat) =>
    exec (runtime p Reference.host (runChecked p Reference.host 100000))
      { calldata := calldata (sel sig) args } {}
  let reassign := checked "reassign(uint256)" [5]
  check "a dead variant reference stays well-typed" (stopsWith reassign (word 105)) (describe reassign)
  let second := checked "second(uint256)" [9]
  check "a call with an unbound parameter" (stopsWith second (word 9)) (describe second)

/-! ## A destructured `init` parameter (`tests/fixtures/ir/init_pattern.fe`)

`fe build` accepts `init(_ (a, b): (u256, u256))`; its one parameter is the tuple, decoded from
the two words after the creation code.  By hand: `init(3, 4)` stores 34. -/

def initPatternTests : TestM Unit := do
  let p ← loadFixture "init_pattern"
  match deploy p [3, 4] with
  | .ok immutables w =>
    let o := callDeployed p immutables (calldata (sel "x()") []) w
    check "a destructured init parameter" (stopsWith o (word 34)) (describe o)
  | o => check "a destructured init parameter deploys" false (describe o)

/-! ## Defaulted constant parameters (`tests/fixtures/const_default.fe`)

A body names `Tagged<1>`, which leaves the default `{ N + 1 }` of its second parameter to the
compiler, and `Tagged<1, 2>`.  The type table has the one type `Tagged<1, 2>`, so a value written
as the first is an argument for a parameter written as the second, and a field whose length or
capacity is the default has it.  By hand: `Weigh(7)` is `(7 + 7 + 5) + (7 + 7 + 5)`; `Last` is
`3 + 7`. -/

def constDefaultTests : TestM Unit := do
  let p ← loadFixture "const_default"
  check "const_default passes the checker" (p.check matches .ok ()) (match p.check with
    | .error e => e
    | .ok _ => "")
  let checked := fun (selector : Nat) (args : List Nat) =>
    exec (runtime p Reference.host (runChecked p Reference.host 100000))
      { calldata := calldata selector args } {}
  let weigh := checked 1 [7]
  check "a defaulted and a written constant argument are one type" (stopsWith weigh (word 38))
    (describe weigh)
  let last := checked 2 []
  check "fields that take a defaulted constant" (stopsWith last (word 10)) (describe last)

/-! ## Host and constant corners

By hand: an empty write leaves memory as it is, even past its end; a `DynString` literal is
fresh memory holding its length word and its bytes padded to a word, also inside a tuple. -/

def cornerTests : TestM Unit := do
  -- A structural repack forwards its source, as MIR lowers it: an enum's variant included.
  let pair : TypeInfo := { u256Info with name := "(u256, u256)", kind := .tuple #[0, 0] }
  let arr : TypeInfo := { u256Info with name := "[(u256, u256); 2]", kind := .array 1 2 }
  let pr : Program := { mini #[] 0 with types := #[u256Info, pair, arr] }
  let swap : Array RepackField := #[⟨#[.field 0], #[.field 1]⟩, ⟨#[.field 1], #[.field 0]⟩]
  let repacked := fun (mapping : Array RepackField) (v : Value) =>
    exec ((·.1) <$> evalExpr pr Reference.host { (default : Frame) with env := #[some v] }
      (.structuralRepack ⟨0, .copy⟩ mapping) : InterpM Reference.Env Reference.World Value) {} {}
  let p12 : Value := .agg #[.int 1, .int 2]
  -- A code region's offset and length in the running code, as the host finds it.
  let env : Reference.Env := { code := ⟨#[1, 2, 7, 8, 9]⟩, creationCodes := [("root", ⟨#[7, 8]⟩)] }
  let region := CodeRegionTarget.resolved (.manualContractRoot (some "root"))
  check "a code region's offset and length" (match
      exec (do pure ((← evalExpr pr Reference.host default (.codeRegionOffset region)).1,
        (← evalExpr pr Reference.host default (.codeRegionLen region)).1)) env {} with
    | .ok (o, l) _ => o == .int 2 && l == .int 2
    | _ => false)
  check "a repack forwards a pair" (match repacked swap p12 with
    | .ok v _ => v == p12
    | _ => false)
  check "a repack forwards a variant" (match repacked #[] (.variant 1 #[p12]) with
    | .ok v _ => v == .variant 1 #[p12]
    | _ => false)
  -- `sha256_compress` of the one padded block of "abc" from the initial state is the digest of
  -- "abc" (FIPS 180-4's example), word by word.
  let u32 : TypeInfo := { u256Info with name := "u32", kind := .int 32 false }
  let p32 : Program := { mini #[] 0 with types := #[u32,
    { u32 with name := "[u32; 8]", kind := .array 0 8 }, { u32 with name := "[u32; 16]", kind := .array 0 16 }] }
  let ints := fun (ws : List Nat) => Value.agg (ws.map fun (w : Nat) => Value.int (w : Int)).toArray
  let block : Value := ints ([0x61626380] ++ List.replicate 14 0 ++ [0x18])
  let state := ints (Sha256.initial.toList.map (·.toNat))
  let digest : Value := ints [0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c,
    0xb410ff61, 0xf20015ad]
  check "sha256_compress of abc" (match exec (intrinsic p32 Reference.host (.builtin .Sha256Compress)
      #[1, 2] 1 #[] #[state, block]) {} {} with
    | .ok v _ => v == digest
    | _ => false)
  let w : Reference.World := { memory := ⟨#[1, 2]⟩ }
  check "an empty write touches nothing" (match exec (liftHost (Reference.host.memWrite 100 .empty) :
      InterpM Reference.Env Reference.World Unit) {} w with
    | .ok () w' => w'.memory == w.memory
    | _ => false)
  let dyn : TypeInfo := { u256Info with name := "DynString", kind := .tuple #[], dynString := true }
  let tup : TypeInfo := { u256Info with name := "(DynString,)", kind := .tuple #[1] }
  let p : Program := { mini #[] 0 with types := #[u256Info, dyn, tup] }
  let literal : Value := .agg #[.ptr 0, .int 2, .int 64]
  let memory : ByteArray := word 2 ++ ⟨#[0x68, 0x69] ++ Array.replicate 30 0⟩
  check "a DynString literal" (match exec (constValue p Reference.host (.bytes 1 "6869")) {} {} with
    | .ok v w' => v == literal && w'.memory == memory
    | _ => false)
  check "a DynString literal in a tuple" (match exec (constValue p Reference.host
      (.tuple 2 #[.bytes 1 "6869"])) {} {} with
    | .ok v w' => v == .agg #[literal] && w'.memory == memory
    | _ => false)

/-- The memory layouts of every fixture have the facts the memory codec theorems assume
    (`MemWF`, decided by `memWF?`, which `memWF?_sound` proves sound), so those theorems apply to
    them. -/
def layoutTests : TestM Unit := do
  for file in ["const_default", "enums", "erc20", "immutables", "init_pattern", "ints", "lane_holds",
      "loops", "review", "review2", "review3", "review4", "scalar_store", "trust"] do
    let p ← loadFixture file
    check s!"{file}: memory layouts have MemWF" (memWF? p)

def main : IO UInt32 := do
  let ((), results) ← (do
    keccakTests
    sha256Tests
    arithTests
    codecTests
    heldCopyTests
    storeTypingTests
    unusedParamTests
    scalarStoreTests
    intsTests
    enumsTests
    loopsTests
    laneTests
    reviewTests
    review2Tests
    review3Tests
    review4Tests
    initPatternTests
    constDefaultTests
    cornerTests
    immutablesTests
    callTests
    erc20Tests
    malformedTests
    deepCastTests
    haltTests
    layoutTests
    for (name, ok) in ← loadChecks do check name ok : TestM Unit).run {}
  IO.println s!"{results.passed} passed, {results.failed.size} failed"
  pure (if results.failed.isEmpty then 0 else 1)
