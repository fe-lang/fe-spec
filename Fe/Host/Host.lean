import Fe.Core

/-!
# The host interface

The interpreter is parametric in the host it runs on: a `Host ρ σ` is the primitive operations
of the target, each in the model monad `Fe.M ρ σ` of `Fe/Core.lean`, on machine words (`Nat`s
below `2 ^ 256`) and bytes.  The surface follows the compiler's runtime builtins
(`RuntimeBuiltinFuncKind` in `crates/hir/src/analysis/ty/corelib.rs`) and what the synthesized
entry code uses (`crates/mir/src/runtime/synthetic.rs`).  Successful halts, reverts and panics
are not host operations: they are the `Exit`s of `Fe.M`.

A host operation that changes state under a static call fails with `Exit.static`, as
`Fe/EVM/World.lean`'s do.  An operation a host does not provide is `none`; the interpreter
reports it as unsupported.
-/

namespace Fe.Host

/-- A value of the call's context that a builtin reads. -/
inductive Ctx where
  | address | caller | callValue | origin | gasPrice | coinBase | timestamp | number
  | prevRandao | gasLimit | chainId | baseFee | selfBalance | blobBaseFee | gas
  | callDataSize | codeSize | returnDataSize | msize
  /-- The size of the code region the running code is, before any data appended to it: the
      creation code's, whose constructor arguments follow it. -/
  | currentCodeRegionLen
  deriving Repr, BEq, Inhabited

/-- A message call: `CALL`, `STATICCALL`, a `STATICCALL` to a precompile, `DELEGATECALL`. -/
inductive CallKind where
  | call | staticCall | staticCallPrecompile | delegateCall
  deriving Repr, BEq, Inhabited

/-- A creation: `CREATE`, or `CREATE2` with its salt. -/
inductive CreateKind where
  | create | create2
  deriving Repr, BEq, Inhabited

structure Host (ρ σ : Type) where
  /-- `size` fresh zero bytes of memory; their address. -/
  alloc : Nat → Fe.M ρ σ Nat
  /-- The `len` bytes of memory at `addr`, zero past its end. -/
  memRead : Nat → Nat → Fe.M ρ σ ByteArray
  memWrite : Nat → ByteArray → Fe.M ρ σ Unit
  sload : Nat → Fe.M ρ σ Nat
  sstore : Nat → Nat → Fe.M ρ σ Unit
  tload : Nat → Fe.M ρ σ Nat
  tstore : Nat → Nat → Fe.M ρ σ Unit
  /-- The `len` bytes of calldata at `offset`, zero past its end. -/
  callDataRead : Nat → Nat → Fe.M ρ σ ByteArray
  /-- The `len` bytes of the running code at `offset`, zero past its end. -/
  codeRead : Nat → Nat → Fe.M ρ σ ByteArray
  /-- The `len` bytes of the last call's return data at `offset`; `Exit.oob` past its end. -/
  returnDataRead : Nat → Nat → Fe.M ρ σ ByteArray
  ctx : Ctx → Fe.M ρ σ Nat
  balance : Nat → Fe.M ρ σ Nat
  blockHash : Nat → Fe.M ρ σ Nat
  blobHash : Nat → Fe.M ρ σ Nat
  extCodeSize : Nat → Fe.M ρ σ Nat
  extCodeHash : Nat → Fe.M ρ σ Nat
  keccak256 : ByteArray → Fe.M ρ σ Nat
  /-- Append a log entry with the topics and data. -/
  log : Array Nat → ByteArray → Fe.M ρ σ Unit
  /-- `extcodecopy`'s bytes: the `len` bytes of an account's code at `offset`, zero past its
      end. -/
  extCodeRead : Nat → Nat → Nat → Fe.M ρ σ ByteArray
  /-- A message call with the opcode's word arguments in order (`call(gas, address, value,
      argsOffset, argsLen, retOffset, retLen)`, the others without `value`): it reads its input
      from memory, writes what fits of its output to memory, sets the return data, and gives the
      success word.  `none` if the host makes no such call. -/
  messageCall : CallKind → Array Nat → Fe.M ρ σ (Option Nat)
  /-- A creation with the opcode's word arguments in order (`create(value, offset, len)`,
      `create2(value, offset, len, salt)`): the new account's address, or zero.  `none` if the
      host makes no creations. -/
  createAccount : CreateKind → Array Nat → Fe.M ρ σ (Option Nat)
  /-- `selfdestruct(beneficiary)` before the halt it is; `none` if the host does not do it. -/
  selfDestruct : Nat → Fe.M ρ σ (Option Unit)
  /-- Where the creation code of the contract named so lies in the running code: its offset and
      length (`initCodeOffset`/`initCodeLen` of a contract that deploys another). -/
  initCodeRegion : String → Fe.M ρ σ (Option (Nat × Nat))

end Fe.Host
