import Fe.Host.Host
import Fe.Host.Keccak
import Fe.Host.Sha256

/-!
# The reference host

A host in plain Lean, so that the package runs Fe programs on its own: flat byte memory that
grows as `Fe/EVM/World.lean`'s does (an allocation is the next bytes at the end of memory, and
memory never reaches `2 ^ 256` bytes: a run that would get there diverges), storage and
transient storage as maps from slots to words (both modulo `2 ^ 256`), logs, a static-call flag that makes every state
change fail with `Exit.static`, and the call's context.  Message calls go through a table of callee behaviours a test registers by address; an account
it does not list behaves as one with no code (the call succeeds with no return data).  The
identity (4) and SHA-256 (2) precompiles answer as the EVM's do.  It makes no creations and no
self-destructs.
-/

namespace Fe.Host.Reference

open Fe.Host

/-- How a callee answers a message call. -/
inductive Callee where
  | returns (data : ByteArray)
  | reverts (data : ByteArray)
  deriving Inhabited

/-- The call's context, which the run only reads. -/
structure Env where
  calldata : ByteArray := ByteArray.empty
  /-- The running code: the creation code and its arguments, or the deployed code. -/
  code : ByteArray := ByteArray.empty
  /-- The size of the code region the running code is, before any data appended to it. -/
  codeRegionLen : Nat := 0
  callValue : Nat := 0
  caller : Nat := 0
  address : Nat := 0
  origin : Nat := 0
  /-- Whether the call is a static call, under which no state changes. -/
  static : Bool := false
  gasPrice : Nat := 0
  coinBase : Nat := 0
  timestamp : Nat := 0
  number : Nat := 0
  prevRandao : Nat := 0
  gasLimit : Nat := 0
  chainId : Nat := 1
  baseFee : Nat := 0
  blobBaseFee : Nat := 0
  /-- What `gas()` reads. -/
  gas : Nat := 0
  /-- The balance of each account, zero for one not listed. -/
  balances : List (Nat × Nat) := []
  /-- The hash of each recent block, by number; zero for one not listed. -/
  blockHashes : List (Nat × Nat) := []
  blobHashes : List (Nat × Nat) := []
  /-- The code size and code hash of each account, zero for one not listed. -/
  extCodeSizes : List (Nat × Nat) := []
  extCodeHashes : List (Nat × Nat) := []
  /-- How each account answers a message call. -/
  callees : List (Nat × Callee) := []
  /-- The creation code of each contract the running one deploys, by name. -/
  creationCodes : List (String × ByteArray) := []
  deriving Inhabited

/-- What the run changes. -/
structure World where
  memory : ByteArray := ByteArray.empty
  storage : List (Nat × Nat) := []
  transient : List (Nat × Nat) := []
  logs : Array (Array Nat × ByteArray) := #[]
  /-- The return data of the last message call, empty before the first. -/
  returnData : ByteArray := ByteArray.empty
  deriving Inhabited

abbrev M := Fe.M Env World

def lookup (map : List (Nat × Nat)) (key : Nat) : Nat :=
  ((map.find? (·.1 == key)).map (·.2)).getD 0

def insert (map : List (Nat × Nat)) (key value : Nat) : List (Nat × Nat) :=
  (key, value) :: map.filter (·.1 != key)

/-- The `len` bytes of `bytes` at `offset`, zero past its end. -/
def readPadded (bytes : ByteArray) (offset len : Nat) : ByteArray :=
  ⟨(List.range len).toArray.map fun i =>
    if h : offset + i < bytes.size then bytes[offset + i] else 0⟩

/-- `bytes` with `data` written at `offset`, grown with zeros as needed.  A write of no bytes
    touches no memory: the EVM does not grow memory for it. -/
def write (bytes : ByteArray) (offset : Nat) (data : ByteArray) : ByteArray :=
  if data.isEmpty then bytes
  else
    let size := max bytes.size (offset + data.size)
    ⟨Array.ofFn (n := size) fun i =>
      if h : offset ≤ i.val ∧ i.val < offset + data.size then data[i.val - offset]'(by omega)
      else if h' : i.val < bytes.size then bytes[i.val] else 0⟩

def bigEndian (bytes : ByteArray) : Nat := bytes.foldl (fun acc b => acc * 256 + b.toNat) 0

def changing (f : World → World) : M Unit := do
  if (← read).static then Fe.M.fail .static else modify f

def host : Host Env World where
  alloc size := do
    let w ← get
    if w.memory.size + size < 2 ^ 256 then
      set { w with memory := w.memory ++ (⟨Array.replicate size 0⟩ : ByteArray) }
      pure w.memory.size
    else Fe.M.diverge
  memRead addr len := do pure (readPadded (← get).memory addr len)
  memWrite addr data := modify fun w => { w with memory := write w.memory addr data }
  -- Slots and words are 256-bit, as the EVM's.
  sload slot := do pure (lookup (← get).storage (slot % 2 ^ 256))
  sstore slot value := changing fun w =>
    { w with storage := insert w.storage (slot % 2 ^ 256) (value % 2 ^ 256) }
  tload slot := do pure (lookup (← get).transient (slot % 2 ^ 256))
  tstore slot value := changing fun w =>
    { w with transient := insert w.transient (slot % 2 ^ 256) (value % 2 ^ 256) }
  callDataRead offset len := do pure (readPadded (← read).calldata offset len)
  codeRead offset len := do pure (readPadded (← read).code offset len)
  returnDataRead offset len := do
    let data := (← get).returnData
    if data.size < offset + len then Fe.M.fail .oob else pure (data.extract offset (offset + len))
  ctx c := do
    let env ← read
    match c with
    | .address => pure env.address
    | .caller => pure env.caller
    | .callValue => pure env.callValue
    | .origin => pure env.origin
    | .callDataSize => pure env.calldata.size
    | .codeSize => pure env.code.size
    | .returnDataSize => pure (← get).returnData.size
    | .msize => pure (← get).memory.size
    | .currentCodeRegionLen => pure env.codeRegionLen
    | .gasPrice => pure env.gasPrice
    | .coinBase => pure env.coinBase
    | .timestamp => pure env.timestamp
    | .number => pure env.number
    | .prevRandao => pure env.prevRandao
    | .gasLimit => pure env.gasLimit
    | .chainId => pure env.chainId
    | .baseFee => pure env.baseFee
    | .blobBaseFee => pure env.blobBaseFee
    | .gas => pure env.gas
    | .selfBalance => pure (lookup env.balances env.address)
  balance addr := do pure (lookup (← read).balances addr)
  blockHash n := do pure (lookup (← read).blockHashes n)
  blobHash n := do pure (lookup (← read).blobHashes n)
  extCodeSize addr := do pure (lookup (← read).extCodeSizes addr)
  extCodeHash addr := do pure (lookup (← read).extCodeHashes addr)
  keccak256 bytes := pure (bigEndian (Keccak.keccak256 bytes))
  log topics data := changing fun w => { w with logs := w.logs.push (topics, data) }
  extCodeRead _ _ len := pure ⟨Array.replicate len 0⟩
  messageCall kind args := do
    let word := fun (i : Nat) => args[i]?.getD 0
    -- `call` takes a value after the address; the others do not.
    let (addr, value, rest) := match kind with
      | .call => (word 1, word 2, 3)
      | _ => (word 1, 0, 2)
    let (argsOffset, argsLen, retOffset, retLen) := (word rest, word (rest + 1), word (rest + 2),
      word (rest + 3))
    let env ← read
    if env.static && kind == .call && value != 0 then Fe.M.fail .static
    let input := readPadded (← get).memory argsOffset argsLen
    let (success, output) := match addr, env.callees.find? (·.1 == addr) with
      | 2, _ => (true, Sha256.sha256 input)
      | 4, _ => (true, input)
      | _, some (_, .returns data) => (true, data)
      | _, some (_, .reverts data) => (false, data)
      | _, none => (true, ByteArray.empty)
    -- The call's input and output areas are memory the call touches, as the EVM expands it.
    let touch := fun (memory : ByteArray) (offset len : Nat) =>
      if len == 0 || offset + len ≤ memory.size then memory
      else memory ++ ⟨Array.replicate (offset + len - memory.size) 0⟩
    modify fun w => { w with
      memory := write (touch (touch w.memory argsOffset argsLen) retOffset retLen) retOffset
        (output.extract 0 (min retLen output.size)),
      returnData := output }
    pure (some (if success then 1 else 0))
  createAccount _ _ := pure none
  selfDestruct _ := pure none
  initCodeRegion name := do
    let env ← read
    match env.creationCodes.find? (·.1 == name) with
    | none => pure none
    | some (_, creation) =>
      let code := env.code
      let found := (List.range (code.size + 1 - creation.size)).find? fun i =>
        code.extract i (i + creation.size) == creation
      pure (found.map (·, creation.size))

end Fe.Host.Reference
