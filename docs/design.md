# fe-spec design

fe-spec defines what a Fe program means as a definitional interpreter in Lean 4 for Fe's
normalized semantic IR. The compiler's `crates/lean-export` serializes the IR of a contract as
JSON (`crates/lean-export/src/ir.rs`, branch `ir-export` of the Fe repository); `Fe/IR` reads it
into closed, first-order inductive types; `Fe/Sem` interprets it on a host (`Fe/Host`).

The serializer is structural: it writes compiler facts (bodies, types and their layouts,
providers, drop elaboration, entry locations, the entry plan). Every semantic choice is in
`Fe/Sem`.

This document is the hand-off for later phases. It is kept current with the code.

## Package layout

| Path | Contents |
| --- | --- |
| `Fe/Core.lean`, `Fe/Partial.lean`, `Fe/Embed.lean` | Verbatim copies from fe-equivm-proofs-model `13b486a`: the model monad `Fe.M ρ σ`, its `Exit`s, admissibility lemmas, embedding commands. Never edited here. |
| `Fe/IR/Types.lean` | The type table: shapes and layout facts. |
| `Fe/IR/Body.lean` | `ir.rs`'s syntax: places, expressions, statements, terminators, bodies, constants, drops, entry locations. |
| `Fe/IR/Program.lean` | Functions (bodies and intrinsics), the contract's fields, the entry plan, the program. |
| `Fe/IR/Json.lean` | The JSON reader (derived `FromJson`; the only IR module that imports `Lean`). |
| `Fe/Sem/Value.lean` | Values and references. |
| `Fe/Sem/Int.lean` | Integer arithmetic. |
| `Fe/Sem/Monad.lean` | `InterpM`, `SpecError`, cells. |
| `Fe/Sem/Layout.lean` | Values at host locations: the storage, memory, calldata and code codecs. |
| `Fe/Sem/Machine.lean` | The abstract machine: frames, place resolution, expressions, calls, sessions, `step`, `run`, `runFuel`. |
| `Fe/Sem/Contract.lean` | Entry semantics: `runtime`, the arm entries, `initEntry`. |
| `Fe/Host/Host.lean` | The host interface. |
| `Fe/Host/Reference.lean` | The reference host. |
| `Fe/Host/Keccak.lean` | Keccak-256 in plain Lean. |
| `Tests/` | `lake test`: entry tests on the reference host, codec and arithmetic unit tests, Keccak vectors. |
| `fixtures/*.json` | Serializer output, checked in (copies of `crates/lean-export/tests/golden/ir/*.json`). |

No dependencies beyond Lean's own library.

## The JSON format (version 1)

Top level:

```
{ "version": 1,
  "target": { "name": "evm", "usizeBits": 256 },
  "types": [TypeInfo …],      -- TypeId = index
  "funcs": [Func …],          -- FuncId = index
  "contract": Contract }
```

Every enum is written as Lean's derived `FromJson` reads it: a constructor with arguments is
`{"ctor": {"arg": …}}` with the argument names of the Lean constructor, one without is
`"ctor"`. Integer literals of unbounded size (constants, slot numbers) are decimal strings
(`IntLit`). An `Option` is `null` when absent. The Lean declarations in `Fe/IR/*.lean` are the
schema; the serializer emits exactly their field names. The golden files put each type and each
function on a line of its own (`ir_text`).

* `TypeInfo`: `name` (the compiler's pretty print; note that it prints a `view T` as `T`),
  `kind` (`never`, `bool`, `string` (fixed `String<N>`), `item` (a zero-sized function or
  contract item), `constArg` (a type argument that is a value), `int {bits, signed}` (with
  `usize`/`isize` at the target's width), `capability {kind, target}`, `ptr {pointee, space}`,
  `array {elem, len}`, `tuple {fields}`, `closure {captures}`, `struct {fields: [{name, ty}]}`,
  `enum {variants: [{name, fields}]}`), and the layout facts:
  * `memory`: `{size, offsets}` from `runtime_size_bytes`; offsets are
    `product {fields}` (byte offset of each field) or `enum {tagBytes, payload, variants}` (tag
    at 0, each variant's field offsets from `payload`). On EVM memory packs fields
    (`Target::memory_has_object_layout`), so the offsets are sums of sizes; for other targets
    the serializer writes `offsets: null` (alignment is not exposed by the compiler yet).
  * `storage`: `{slots, fields, laneBytes, fieldLanes}` from `storage_slot_span`,
    `storage_field_placements` (each `{slot, lane {offset, width}, shared, narrowed, partial}`),
    `storage_lane_bytes` and `storage_field_lanes`.
  * `pinned`: `pinned_space`, at the contract `init` instance.
  * `dynString`, `dropGlue` (`ty_has_drop_glue`), `dropImpl` (the `Drop::drop` instance if the
    type implements `Drop`).
* `Func`: `name` (as the exporter's doc comments name instances; `init`/recv arms by contract),
  `kind`:
  * `intrinsic {kind, params, result, tyArgs}`: `kind` is `builtin {name}` (a
    `RuntimeBuiltinFuncKind` by its Rust name), `numeric {op}` (a `core::num` intrinsic as the
    `BinOp`/`UnOp`/saturating op it is), `bitcast`, or `contractMetadata {kind, contract}`.
  * `body {owner, projection, dropImpl, result, body}`.
* `Body`: `ir.rs`'s `NormalizedBody` plus
  * `inputs`: how the body receives what its caller passes, each
    `{input: param {index, space, sessionCopy} | effect {provider}, target: value {value} | root {root}}`.
    `index` is the argument's place among the call's arguments (for a recv arm, among the arm's
    bindings); `effect` is a `uses` effect taken by value (`LocalBinding::EffectParam`);
    `space` is `param_space`; `sessionCopy` is `binding_is_session_copy`. The serializer checks
    that the argument indices are exactly `0..n`.
  * `drops`: `drop_elaboration` (parts per `Drop` statement, initial flags, flag updates).
  * `entries`: for each collection type a place takes an `Entry` of, `entry_locate`'s
    `locate` callee, key and entry types, space, and `LaneCodec` `get`/`set` callees.
* Roots: `localSlot`, `paramPlace`, `provider {binding}` (with `provider` index, `ty`,
  `mutable`, `source` = `usesParam {requirement}` | `contractField {field}` | `rootProvider`,
  `kind`, `space`, `target`), `capabilityRepresentation`, `temporary`.
* `Contract`: `fields` (each `FieldStorageLayout`: name, type, space, mutability, first slot or
  word, slot count, lane), `codeSlotCount`, `init {func, payable, argsTy, decode}` with
  `decode {decoderNew, decodePayload, spanTy}`, `runtime {rootProvider, arms}` with each arm
  `{name, func, payable, fallback, selector, signature, argsTy, argFields, decode, retTy,
  returnValue}`. `argFields[p]` is the field of the decoded message the arm body's argument `p`
  takes (`ArgBinding::tuple_index`).

The serializer checks, for every place and value path of every body, that the type table types
each step as `place_prefix_ty` does, so the interpreter can type a part of a place from the table.

## Values and places

`Fe/Sem/Value.lean`.

```
Value := int (i : Int) | bool | word (w : Nat)       -- a fixed String<N>
       | agg (fields : Array Value)                   -- struct, tuple, closure, array; unit = agg #[]
       | variant (idx : Nat) (fields : Array Value)
       | ptr (addr : Nat) | ref (r : Ref) | item
Ref   := cell (id : Nat) (path : List CellStep)      -- a frame-local cell
       | host (space : AddressSpace) (addr : Nat) (lane : Option Lane)
```

* An integer is the mathematical integer, in the range of its static type; signed types hold
  negative `Int`s. Machine words appear only at host boundaries (`Fe/Sem/Layout.lean`,
  `toWord`/`ofWord` for builtins).
* Narrowed Solidity newtypes (`Address`, `Uint24`, …) are aggregates over their wider field, so
  they may hold values wider than their storage lane; the lane write checks (below).
* An access is a `Ref`, a first-class value; it may sit inside aggregates.
* Frame roots that the language keeps abstract (local slots, owned parameters, temporaries,
  capability representations, lane copies, the root object) are cells of the interpreter's state.
  A `temporary` or `capabilityRepresentation` root is a cell initialized, where the body first
  names it, from the value it is made for.
* A place resolves step by step (`resolvePlace`, `refStep`): a cell reference extends its path;
  a storage reference moves by field placement, enum field slots and array strides, re-rooting in
  the space a part's type is pinned to after each step; a byte reference adds the memory offsets.
  A `capabilityTarget` base whose carrier holds several accesses selects one by the first steps.
* A call passes values. Where a callee's input is an access and the argument is a plain value
  (the IR passes scalars by value to views), the value is put in a fresh cell. A projection's
  session-copy parameter is copied into a fresh cell on entry unless it lies in code or calldata.

Decision (deviation from the brief's sketch): there is no separate `unit` value; the unit value
is `agg #[]`, so that products have one representation.

### Host codecs (`Fe/Sem/Layout.lean`)

The compiler's rules (`crates/codegen/src/sonatina/lower_runtime.rs` `load_scalar`,
`store_to_ptr`, the packed-lane writes; the same rules as `Fe/EVM/Storage.lean`), each with a
unit test in `Tests/Main.lean` (`codecTests`):

* Unpacked storage: an integer is the low `bits` of the word (truncated on load), stored as its
  bit pattern zero-extended even when signed; `bool` is `word ≠ 0`; pointer and fixed string are
  the word.
* A lane: the lane's bytes, interpreted at the lane's width with the type's signedness; a store
  of a value the lane lacks (a narrowed newtype's field) reverts with no data; a shared lane
  keeps its slot's other bytes, a lane alone in its slot zeroes them; `bool` is the lane's byte.
* A newtype with storage lane bytes lies in its field's lane (its own `{0, width}` when alone).
  The field step of such a newtype keeps a partial parent lane, else uses its own lane, partial
  iff `fieldLanes = [true]` (`field_path_lane`).
* An enum in storage: tag = low `enum_tag_bits` bits of the first slot, then `tag < count` or
  `Panic(0x21)`; fields at whole slots after the tag. A whole store writes the tag word, then the
  fields.
* A whole struct store writes the lane fields of each slot as one packed word that replaces the
  slot (the exporter's `store_*` and MIR's struct store).
* Memory, calldata, code: a scalar is its `memory.size` bytes big-endian; `bool` is one byte
  (the top byte of the word at its address), true unless zero; an enum's tag is `tagBytes` bytes,
  out of range `Panic(0x21)`.

### Arithmetic (`Fe/Sem/Int.lean`)

Checked add/sub/mul: `Panic(0x11)` if the type lacks the exact result; wrapping: reduce modulo
`2^bits` into range. Division rounds to zero, `Panic(0x12)` on a zero divisor, only signed
`MIN / -1` overflows. Remainder has the dividend's sign. Shift counts are the type's bit pattern
of the right operand; signed `shr` is floor division. Bitwise operations act on bit patterns.
Checked `pow`: negative exponent reverts with no data (`lower_runtime.rs`, `emit_empty_revert`),
overflow `Panic(0x11)`; wrapping `pow` reads both operands as bit patterns. Casts keep a value the
target has and wrap one it lacks; `bool` to int is 0/1, int to `bool` is `≠ 0`; a one-field
product casts as its field. `__bitcast` is the same rule.

## The interpreter

### Monad

```
abbrev InterpM (ρ σ) := StateT InterpState (ExceptT SpecError (Fe.M ρ σ))
```

`InterpState` holds the cells. `SpecError` is `unsupported (what)` (a construct not defined
yet) or `malformed (what)` (a program breaking the IR's invariants, including reaching an
`Unreachable` terminator). It is a layer outside `Fe.M`, so it can never be mistaken for a Fe
`Exit`; `Exit.stop` carries only the host world. `(m.run {}).run` gives
`Fe.M ρ σ (Except SpecError (α × InterpState))`. Host operations are lifted by `liftHost`.

### Machine

`Fe/Sem/Machine.lean`. A `Machine` is a list of `Frame`s, innermost first, plus the lane copies
the entry code holds (`held`). A `Frame` is `{func, body, block, stmt, env (SSA values), roots
(the location each root names), borrows (open mut borrows of packed lanes), pending (the call it
waits on: the value it defines, or none for a slide, and the lane copies that call holds),
sessions (suspended projection frames, by the value the call defined, with their lane copies)}`.

`step` is total and non-recursive: one statement, or one terminator. `run` is the single
recursive definition (`partial_fixpoint`); divergence is `none`. `runFuel n` runs at most `n`
steps and returns the machine where it stopped; `runFuel_run` proves that `runFuel n` followed by
`run` from there is `run`. Everything structural (arithmetic, casts, codecs, constants, place
arithmetic) is outside the fixpoint; codecs recurse over types with fuel `types.size + 1`.

* Call: an intrinsic is computed in place. A body: the caller's effect arguments are resolved
  to references (a `mut` one on a packed lane becomes a copy, one per distinct place); the
  callee frame is pushed (`enter`): local slots and owned parameters are fresh cells, provider
  roots are the caller's effect arguments by provider (whatever the provider's source), the
  root object is a fresh cell, and inputs are bound.
* Return: pop, store back the call's lane copies, define the result in the caller.
* Projections: `Yield` suspends the projection's frame, set to resume at its slide with the
  resume arguments bound, as a session of the caller keyed by the call's result; the caller gets
  the granted value. `End` of a session pushes the suspended frame with the caller waiting
  (no result); the slide's `Return` stores back the session's lane copies. A loop re-opening a
  session for the same value replaces it.
* `End` of a `mut` borrow of a packed lane stores the copy back.
* Halts (`ReturnData`, `Stop`): the data is read first, then every lane copy on the stack is
  stored back, innermost frame first, then sessions' frames, then the entry's (`halts.rs`), then
  `Fe.M.stop`. Revert, panic and trap abort with nothing stored back. Slides do not run on a halt.
* `Fail(Assert)`: with a message, revert with Solidity `Error(string)`; without, `Panic(0x01)`.
* `CheckIndex`: `Panic(0x32)` unless the index is below the array length.
* `Drop`: a drop whose parts have no drop glue destroys nothing; one with drop glue is
  `unsupported` (phase 1).
* Constants: a `const` reference is the value the compiler evaluates it to (a compiler fact);
  one the compiler does not evaluate is `unsupported`.

### Packed lanes

`docs/language/effects.md` ("A packed storage lane provided to `mut` effects is a memory copy
stored back when the call returns, one copy for every effect it provides") and MIR
(`crates/mir/src/runtime/lower/body.rs` `lower_call` around lines 2964–3020; `end_lane_extent`
and `store_lane_copy` around 5322–5365; `crates/mir/src/runtime/lower/halts.rs`):

* A direct `Store` to a packed lane updates storage at that statement.
* A `mut` effect argument whose place is a packed lane passes a fresh cell holding the lane's
  value, one per distinct place; it is stored back unconditionally when the call returns (for a
  projection, when its session ends), or before a successful halt. The entry code does the same
  for the fields it passes an arm or `init` (`synthetic.rs` passes each field as a reference).
* A `mut` borrow of a packed lane is a copy stored back at the borrow's `End`.

Consequences that are intended: the store-back happens under a static call even when nothing
was written (it fails with `Exit.static`); a narrowed newtype's range revert happens at
store-back.

### Contract entry

`Fe/Sem/Contract.lean`, following `crates/mir/src/runtime/synthetic.rs`:

* `runtime`: calldata shorter than 4 bytes → fallback arm or revert with no data; selector =
  `calldataload(0) >> 224`; an arm whose selector matches, else the fallback arm, else revert
  with no data (`build_dispatch_root`).
* Arm entry: non-payable arms revert with no data on nonzero call value
  (`emit_nonpayable_guard`); a fresh root object (the root provider type, which holds no data);
  `decode_runtime_args(mut root)`; the arm body on `argFields` of the message, with the contract
  fields as effect arguments; `ContractHost::return_value(mut root, result)` or a halt with no
  data.
* `initEntry`: non-payable check; if `init` takes arguments: revert with no data if
  `codesize < current_code_region_len`; the bytes after the region are copied into fresh memory,
  `decoder_new()`, `decode_payload(mut decoder, view span)`; `init` on the tuple's fields.
  Returns the words of the immutable fields (empty; immutables are `unsupported` in phase 1).

## The host interface

`Fe/Host/Host.lean`: `Host ρ σ` is a record of operations in `Fe.M ρ σ` on words (`Nat`s below
`2^256`) and bytes, derived from `RuntimeBuiltinFuncKind` and what `synthetic.rs` uses: `alloc`,
`memRead`, `memWrite`, `sload`/`sstore`, `tload`/`tstore`, `callDataRead`, `codeRead`,
`returnDataRead` (`Exit.oob` past the end), `ctx` (address, caller, call value, origin, gas
price, coinbase, timestamp, number, prevrandao, gas limit, chain id, base fee, self balance, blob
base fee, gas, calldata size, code size, return data size, msize, current code region length),
`balance`, `blockHash`, `blobHash`, `extCodeSize`, `extCodeHash`, `keccak256`, `log`, and
`messageCall : Option …` (absent on the reference host). Halts and failures are `Fe.M`'s exits,
not host operations. State changes under a static call fail with `Exit.static` in the host.

The reference host (`Fe/Host/Reference.lean`): memory grows as `World.lean`'s `alloc` does
(next bytes at the end, divergence past `2^256`), storage and transient storage as association
lists, logs, a static flag, and the call's context. Keccak-256 is implemented in plain Lean and
tested against published vectors and Python's `sha3_256` (same sponge, other padding) around the
rate boundary.

## Differences from the exporter's model and from bytecode

| Category | Exporter (`lean-export`) | fe-spec | MIR / bytecode | Observable difference, and when |
| --- | --- | --- | --- | --- |
| Direct store to a packed lane | Deferred: a function given a lane holds a copy for its whole body and stores it back at calls, returns and halts (`LaneCopy`, `HeldCopy`) | Stored at the statement | Stored at the statement | Exporter vs MIR/fe-spec: order of the store relative to later failures, calls and logs (e.g. a revert-free path that observes storage through a raw `sload`, or a narrowed-newtype revert after a later panic). |
| Lane copies of `mut` effect arguments and borrows | Copies by value through `Carrier::Value` and outs | Copy-in/copy-out cells, stored back unconditionally at call return / `End` / halt | Same | None intended. Store-back under a static call fails `.static` in all three. |
| Halt unwinding | `Fe.M.unwind` of callees, store-back, halt as recorded | Store back all copies on the stack, then halt | Unwinding variant copies the return data to a fresh allocation (`Malloc`+`Mcopy`, `halts.rs` `record_halt`) before storing back | `msize()` after a halt is unobservable; the extra allocation is observable only to code that reads `msize`/raw memory, i.e. not after the halt. None in practice. |
| `needs_drop::<T>()` | `ty_has_drop_glue` | `unsupported` (the per-target answer `runtime_needs_drop` is `pub(crate)` in `fe-mir`; not serialized yet) | `runtime_needs_drop`: false on EVM for types whose `drop` only frees memory (`MemBuffer`, `DynString`) | Exporter vs bytecode: any branch on `needs_drop` (`core::ptr`). To serialize the compiler's answer as a fact in phase 2. |
| Dead-load elision | Executes the load | Executes every `Load` | Drops unused whole-root loads (`body.rs` 941–950, 4754–4775) | A dead load of an enum whose stored tag is out of range: `Panic(0x21)` in fe-spec, success in bytecode. |
| Cells vs linear memory | Locals are Lean variables | Frame roots are abstract cells | Locals live in EVM memory/stack; scratch `0x00–0x40`, free-memory pointer | `msize()`, raw `mload` of unallocated memory, pointer values: allocation addresses differ (the reference host allocates from address 0 like `World.lean`). |
| Init `codesize` check | Omitted (`init_entry` takes the arguments as a parameter) | `codesize < current_code_region_len` reverts with no data (`synthetic.rs` 471–492) | Same as fe-spec | Exporter vs bytecode on truncated creation code. |
| Constructor arguments and deployed code | `init_entry (args : ByteArray)` returns the immutable words | Arguments are the running code after its region; returns the immutable words | Returns runtime code followed by the immutable words | fe-spec's `initEntry` result is the immutables part only; prepending the runtime region is the host's. |
| Views of snapshot types | Loaded at the view | A reference, read at use | A reference or value per layout | None: the access checker forbids writes to a viewed place while the view lives. |
| Integer representation | Canonical 256-bit words | Mathematical integers | Words | None (arithmetic agrees: `Fe/EVM/Int.lean`). |
| Constants | Runs the constant's body (checked equal to the compiler's value), or folds it | The compiler's evaluated value | Folded | None for admitted constants. |

## Coverage

Construct → serialized (S) / interpreted (I). "–" means it fails loudly.

| Construct | S | I |
| --- | --- | --- |
| `Forward`, `ProjectValue`, `Load`, `Borrow`, `MakeView` | yes | yes (path steps `Entry` –) |
| `StructuralRepack` | yes | – |
| `CodeRegionRef`, `CodeRegionOffset`, `CodeRegionLen` | resolved manual roots only (deferred –) | – |
| `Const` value: unit, bool, int, struct, tuple, array, enum | yes | yes |
| `Const` value: bytes | yes | `String<N>` up to 32 bytes; `DynString` literal allocation – |
| `Const` ref | yes (with the compiler's value) | yes when evaluated |
| `Const` description / evidence / invalid | yes | – |
| `Unary`, `Binary`, `ScalarCast`, `PointerCast` | yes | yes |
| `ArrayRepeat`, `AggregateMake`, `EnumMake`, `GetEnumTag`, `IsEnumVariant` | yes | yes |
| `Call` of a body, closure body, `init`, recv arm | yes | yes |
| `Call` of a builtin | yes (by `RuntimeBuiltinFuncKind`) | memory, storage, transient, calldata, code, return data, context getters, keccak, logs, halts, reverts, panics, arithmetic builtins; `Call`/`StaticCall`/`StaticCallPrecompile`/`DelegateCall`/`Create`/`Create2`/`SelfDestruct`/`Sha256Compress`/`Realloc`/`NeedsDrop`/`PanicWithValue`/`IntrinsicKeccak256`/`IntrinsicKeccakWords`/`Clear`/`ExtCodeCopy` – |
| `Call` of a numeric intrinsic, `__bitcast` | yes | yes |
| `Call` of contract metadata | yes | – |
| Extern function with no body | – (as the exporter) | – |
| `Store`, `End` (borrows, sessions), `CheckIndex` | yes | yes |
| `Drop` | yes (with drop elaboration) | no drop glue: yes; drop glue – |
| `Goto`, `Branch`, `MatchEnum`, `Fail`, `Unreachable`, `Return` | yes | yes |
| `Yield` (projections, sessions, slides) | yes | yes |
| Roots: local slot, param place, provider (uses param, contract field in storage/transient/code, root provider), temporary, capability representation | yes | yes; contract field in memory during `init` (immutables) – |
| Place bases: root, capability target (incl. products of accesses), deref (memory, storage, transient, calldata, code) | yes | yes |
| Entry plan: runtime dispatch, arms, `init` | yes | yes; immutables – |
| `PanicWithValue` callee resolution | – (not resolved yet) | – |

Interpreter probe over all fixtures (every arm called with six argument words, not a test):
everything not listed runs to a Fe outcome; what stops arms is `StorageMap` entries
(`Entry` projections: case44_bank, entries, erc20, helper_call, join, packed_store, trust,
weth9), drops with drop glue (drops, deposit_contract, nested_loops `ThreeLevels`, precompiles
identity/modexp/ecrecoverprecompile/ripemd160, weth9), `StaticCallPrecompile` and `Call`
(deposit_contract, trust), contract metadata (trust `Deploy`), immutables in `init`
(code_scalar, immutables), and `DynString` literals (weth9 `init`).

## Open items for later phases

1. `Entry` projections: a call of `StateIndex::locate` (and `LaneCodec::get`/`set`) in the middle
   of place resolution. It needs a continuation frame: a statement whose place has an entry is
   resolved in stages, each `locate` call a frame whose return continues the resolution.
2. Drops with destructors (drop flags, `Drop::drop` calls as continuation frames, field-wise
   destruction inside `Drop::drop` of its own `self` via the `dropImpl` flag), and
   `needs_drop` as a serialized per-target fact.
3. Immutables: contract fields in memory during `init` (cells), serialized after `init` at their
   words.
4. External calls and creation in the host; `PanicWithValue`'s callee in the serializer.
5. `StructuralRepack`, code regions, `DynString` literals.
6. A Lean-constant form of a program (an elaboration-time loader of the same JSON): the IR types
   derive `Repr`, `BEq`, `Inhabited` and hold only `Array`s.
7. Memory offsets for targets other than EVM need the compiler's alignment facts.
