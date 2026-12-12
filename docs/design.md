# fe-spec design

fe-spec defines what a Fe program means as a definitional interpreter in Lean 4 for Fe's
normalized semantic IR. The compiler serializes the IR of a contract as JSON
(`fe build --emit spec-ir`, crate `fe-spec-ir`, `crates/spec-ir/src/ir.rs`, branch `spec-ir-v2`
of the Fe repository); `Fe/IR` reads it into closed, first-order inductive types; `Fe/Sem`
interprets it on a host (`Fe/Host`).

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
| `Fe/IR/Library.lean` | A library's tables (`Library`) and `Library.Extends lib prog`: `prog` has `lib`'s target and tables as a prefix. |
| `Fe/IR/Json.lean` | The JSON reader: the link step (`Program.link`, `Library.ofJson`), derived `FromJson`, and `Provenance` (the only IR module that imports `Lean`). |
| `Fe/IR/Verify.lean` | The typing rules of `verify.rs`, rule by rule (`BodyCtx.typing`), and the well-formedness the interpreter relies on beyond them (`checkTypeTable`, `BodyCtx.checkWellFormed`). |
| `Fe/IR/Check.lean` | `Program.check`: indices, definitions, arities, definitions before uses along every path, drops and returns along the executable CFG, then `Verify.lean`'s rules and the entry plan. |
| `Fe/Sem/Value.lean` | Values and references. |
| `Fe/Sem/Int.lean` | Integer arithmetic. |
| `Fe/Sem/Monad.lean` | `InterpM`, `SpecError`, cells. |
| `Fe/Sem/Layout.lean` | Values at host locations: the storage, memory, calldata and code codecs. |
| `Fe/Sem/Machine.lean` | The abstract machine: frames, place resolution, expressions, calls, sessions, `step`, `run`, `runFuel`. |
| `Fe/Sem/Contract.lean` | Entry semantics: `runtime`, the arm entries, `initEntry`. |
| `Fe/Host/Host.lean` | The host interface. |
| `Fe/Host/Reference.lean` | The reference host. |
| `Fe/Host/Keccak.lean`, `Fe/Host/Sha256.lean` | Keccak-256 and SHA-256 in plain Lean. |
| `Fe/Sem/Typing.lean` | `hasType` and `Machine.violation`: the runtime typing invariant. |
| `Fe/Sem/Theory/` | Theorems (no `sorry`, no axioms beyond Lean's): `Int` (every integer operation in range), `Value` (cell read-after-write), `Codec` (scalar round-trips at the word), `HostCodec` (`StorageLaws`/`MemoryLaws`; the reference host satisfies both), `StateCodec` (scalars, lanes and newtypes in storage and transient storage), `MemCodec`, `MemAggregate` (memory: scalars, and every value through `storeRef`/`loadRef`), `Run` (shared run and typing lemmas), `Store` (store monotonicity, one copy), `Preservation`, `ExprPreservation` (`evalExpr` forms), `StmtPreservation/` (statements and work items), `FramePreservation/` (terminators and frame transitions), `Progress`, `Progress/` (no `malformed`), `Shaped`, `YieldShape`, `Compose`; `All` imports every one of them so a clash of names fails the build. See "Metatheory". |
| `Tools/Probe.lean` | `lake exe fe-spec-probe LIBRARY.json FILE.json…`: runs each contract's entries with zero-filled arguments and prints the outcome class of each. |
| `scripts/sync-fixtures.sh`, `scripts/probe-corpus.sh` | Regenerate `fixtures/` with a Fe checkout's `fe build --emit spec-ir`; serialize and probe the corpus. |
| `Tests/` | `lake test`: entry tests on the reference host, codec and arithmetic unit tests, Keccak vectors. |
| `fixtures/*.json` | `fe build --emit spec-ir` output, checked in: `library.json`, the library of all fixtures, and one contract file per fixture (their content is that of `crates/lean-export/tests/golden/ir/*.json`, with the provenance of the build), with the sources `fixtures/*.fe`. |
| `Fe/IR/Load.lean` | `fe_library lib from "library.json"` and `fe_program p from "x.json" using lib`: a library and a contract linked against it as Lean constants named by key, with lookup lemmas (`fe_prog`). |
| `Fe/Sem/Lemmas/*.lean`, `Fe/Sem/Partial.lean` | The proof library: monad, codec and machine lemmas (`fe_sem`), the symbolic-execution tactics, admissibility and `run_partial`. |
| `FeSpecProofs/` | Lean library `FeSpecProofs` (not `Proofs`: EquiVM has a library of that name): the fixtures as constants (`FeSpecProofs/Programs/`) and correspondence theorems on a generic host. |

No dependencies beyond Lean's own library.

## The JSON format (version 3)

A serialization (`fe build --emit spec-ir`) writes two kinds of file. A **library** file holds
the types and functions whose keys name no item of the contract's own ingot (those of `core`,
`std` and other dependencies, at their own types), sorted by key; it is closed: none of its
entries refers to an entry of a contract. A **contract** file holds the contract's other types
and functions, sorted by key, and the contract plan:

```
library:  { "version": 3, "target": { "name": "evm", "usizeBits": 256 },
            "types": [TypeInfo …], "funcs": [Func …], "provenance": … }
contract: { "version": 3, "target": …, "types": [TypeInfo …], "funcs": [Func …],
            "contract": Contract, "provenance": … }
```

Every type and function entry has a `key`, and every reference to a type or function anywhere
in either file is a tagged key, `{"$ty": key}` or `{"$fn": key}`, never an index: the type ids
of every table and body, callees, `dropImpl`, the entry plan's functions and types, codec and
entry-locate callees, constant `ref`s.  Body-local indices (values, blocks, roots, providers,
statements, contract fields) stay indices.

**Keys** (`crates/spec-ir/src/key.rs`) are deterministic and readable: an item by its path from
its ingot (`core::ptr::MemSlice`, `scalar_store::FeScalarStoreMsg::Get`; an ingot by `core`,
`std`, a standalone file's module name, or its declared name, and a serialization that meets two
ingots of one name is refused); a type as Fe writes it with every item by path and every
capability shown (`u256`, `view u256`, `(u256,)`, `[u8; 32]`, `*u8`, `StorPtr<u256>`,
`core::option::Option<mut u8>`; in its canonical form, every constant argument evaluated, an
omitted default among them: a body has a type as its source wrote it, and for
`struct Tagged<const N: usize, const L: usize = { N + 1 }>` both `Tagged<1>` and `Tagged<1, 2>`
are the entry `Tagged<1, 2>`; a type that has no such form, a default whose evaluation faults
in a type whose layout never asks for it, is refused); an
instance by the function or constant it instantiates, by the type its impl is for and the trait
it implements at the instance's types, with its own type arguments
(`<std::evm::effects::Evm as core::contracts::ContractHost>::return_value<std::abi::sol::Sol, u256>`),
the body mode of a `mut?` function (`#mut`, `#ref`; an impl can implement a `mut?` trait method
by two functions of one name, one per mode, and the `mut` one is marked `#mut`), a closure
body's receiver unless it is `self` (`#mut`, `#own`), the providers its effects are bound to
(` uses (…)`, a contract field by its name, `erc20::FeERC20.store as place storage`) and the
spaces of the places its parameters name (` at (0: storage)`); `init` as
`scalar_store::FeScalarStore::init` and a recv arm by the msg variant it handles
(`scalar_store::FeScalarStore::recv<scalar_store::FeScalarStoreMsg::Set>`, and `C::recv<_>` for
the arm that takes any other call); a closure, which has no name, by its place among the
closures of the body it is written in (`{closure 0 in <body>}`).  A key names what an entry is
and not where its source is, so adding a recv arm, a contract field or a statement renames no
other key.  A constant body is keyed
by the constant it is the value of: a body reaches one only through a constant reference, which
names a `const` item or an associated constant, and the serializer refuses one that is neither.
The environment an instance was resolved in (`ImplEnv`: its normalization scope and assumptions)
and the proofs its caller supplied (`EvidenceList`, empty for the closed instances serialized)
are not part of the key: a closed instance means the same wherever it is resolved.  Version 1 had
such instances several times (`core::num::sign_extend` normalized at the contract's root and at
`core`'s, nine `<u256 as AbiSize>::HEAD_SIZE` under different assumptions); version 2 has each
once.  The serializer checks that every instance under one key serializes the same, and that
every type's entry is the same in every instance that names it (its fields, layouts, pinned
space and `dropImpl` are resolved in that instance), and fails naming the key otherwise.  An entry
is the contract's when anything its key names is defined in the contract's ingot: an item (the
contract's own types, an instance at one of them, an effect provider bound to a contract field or
the contract's root provider), the scope of a method or a body, or the body of a constant.

**Linking** (`Program.link`, used by the runtime reader `Program.ofJson library contract` and
by the loader): the program's tables are the library's entries, in the library file's order,
followed by the contract's that the library does not have; each tagged key is replaced by the
index of the entry with that key, a library entry's among the library's alone (an unresolved
key is an error naming it), and the result is read with the derived `FromJson` below.  A
contract entry the library also has (an entry of the contract's ingot that is a library entry
of another contract, such as a workspace member's function another member calls) must equal the
library's entry as serialized, and is the library's; a differing one (the other member built
with another arithmetic) is refused, and any other key twice is an error.  So whether such an
entry is a constant `lib.…` or `p.…` of a loaded program depends on the library it is loaded
against.  The two files must have version 3
and the same target, and the library must have the compiler and each library ingot the contract
file's `provenance.library` records (`checkLibraryProvenance`).  `Library.ofJson` reads a
library file alone.

**Libraries merge** (`spec_ir::merge_library`): entries under one key must be equal, and the
version and target too; the provenances merge (`spec_ir::merge_provenance`): equal compilers,
and the union of the ingots, an ingot both have equal in both.  The result is sorted by key, so
it does not depend on the order of the merges.  The golden tests check one library for all golden
fixtures (`tests/golden/ir/library.json`), the corpus drivers write one for the corpus, one
`fe build` writes one for all the contracts it builds (also across a workspace's members), and
`fe build --spec-ir-library <path>` merges a build's library into the file at `<path>`; the
build writes no spec IR file if a library does not merge.

**Provenance** is written by the command line (`crates/fe/src/build.rs`, `SpecIrOutput`), not by
the serializer, and the golden files have none:

* `compiler`: `version` and `commit` (`FE_GIT_HASH`, as `--emit metadata` records them);
* library files: `ingots`, each ingot the library's entries come from (`core`, `std`, the
  dependencies, by the name keys give them, which does not depend on the build's root; a build
  with two ingots of one name is refused) with what determines its entries: its
  `sources` (the keccak256 of each source file, by path), its effective `arithmetic` (which sets
  the overflow of its operations), and the ingots its `dependencies` name.  Of the rest of
  `--emit metadata`'s `settings`, the optimizer level and the EVM version do not change the
  normalized IR, and an ingot's `dependencyArithmetic` acts through its dependencies' effective
  arithmetic;
* contract files: `sources` (the ingot's), `settings` (`--emit metadata`'s: compilation target,
  optimizer level, arithmetic, EVM version, ingots, and `backend`), `bytecode` (`creation`,
  `runtime`: the keccak256 of the code the same `fe build` run compiled, also when no bytecode
  artifact is requested; `--emit spec-ir` requires the Sonatina backend, the one that produces EVM
  code), and `library` (the compiler and the library ingots of its build).

The loader exposes it as `lib.provenance` and `p.provenance : Provenance` (`Fe/IR/Json.lean`;
a library's sources by `<ingot>/<path>`): not part of `Program`, which has no use for it, with
each hash a `ByteArray` comparable with `Fe.Host.Keccak.keccak256`.

Every enum is written as Lean's derived `FromJson` reads it: a constructor with arguments is
`{"ctor": {"arg": …}}` with the argument names of the Lean constructor, one without is
`"ctor"`. Integer literals of unbounded size (constants, slot numbers) are decimal strings
(`IntLit`). An `Option` is `null` when absent. The Lean declarations in `Fe/IR/*.lean` are the
schema, with each type or function reference the index linking gives it; the serializer emits
exactly their field names. The files put each type and each function on a line of its own
(`ir_text`).

* `TypeInfo`: `key`, `name` (the compiler's pretty print, a display name only: it prints a
  `view T` as `T`),
  `kind` (`never`, `bool`, `string {capacity}` (fixed `String<N>`), `item` (a zero-sized function or
  contract item), `constArg` (a type argument that is a value), `int {bits, signed}` (with
  `usize`/`isize` at the target's width), `capability {kind, target}`, `ptr {pointee, space}`,
  `array {elem, len}`, `tuple {fields}`, `closure {captures}`, `struct {fields: [{name, ty}]}`,
  `enum {variants: [{name, fields}]}`), and the layout facts:
  * `memory`: `{size, offsets}` from `RuntimeMemoryLayout::raw(..).memory_facts` (`ir.rs`
    `memory_layout`), for every target; offsets are `product {fields}` (byte offset of each
    field) or `enum {tagBytes, payload, variants}` (tag at 0, each variant's field offsets from
    `payload`), `null` where the layout gives none. On EVM memory packs fields, so the offsets
    are sums of sizes.
  * `storage`: `{slots, fields, laneBytes, fieldLanes}` from `storage_slot_span`,
    `storage_field_placements` (each `{slot, lane {offset, width}, shared, narrowed, partial}`),
    `storage_lane_bytes` and `storage_field_lanes`.
  * `pinned`: `pinned_space`, in each instance that names the type (`ir.rs`'s `scope`).  The
    type's other facts (fields, layouts, `dropImpl`) are resolved there too; the serializer
    checks that they are the same in every such instance, and merging libraries that they are the
    same in every contract.  Neither check has failed on the fixtures or the audit corpus.
  * `dynString`, `dropGlue` (`ty_has_drop_glue`), `needsDrop` (`runtime_needs_drop`, which
    `core::mem::needs_drop` is), `dropImpl` (the `Drop::drop` instance if the type implements
    `Drop`).
* `Func`: `key`, `name` (as the exporter's doc comments name instances; `init`/recv arms by contract),
  `kind`:
  * `intrinsic {kind, params, result, tyArgs}`: `kind` is `builtin {name}` (a
    `RuntimeBuiltinFuncKind` by its Rust name), `numeric {op}` (a `core::num` intrinsic as the
    `BinOp`/`UnOp`/saturating op it is), `bitcast`, or `contractMetadata {kind, contract}`.
  * `body {owner, projection, dropImpl, result, body}`.
* `Body`: `ir.rs`'s `NormalizedBody` plus
  * `paramCount`: the arguments a caller passes (a recv arm: one for each of its bindings).
  * `inputs`: how the body receives what its caller passes, each
    `{input: param {index, space, sessionCopy} | effect {provider}, target: value {value} | root {root}}`.
    `index` is the argument's place among the call's arguments (for a recv arm, among the arm's
    bindings); `effect` is a `uses` effect taken by value (`LocalBinding::EffectParam`);
    `space` is `param_space`; `sessionCopy` is `binding_is_session_copy`. An argument the body
    does not bind (`_`) has no input.
  * `drops`: `drop_elaboration` (parts per `Drop` statement, initial flags, flag updates).
  * `entries`: for each collection type a place takes an `Entry` of, `entry_locate`'s
    `locate` callee, key and entry types, space, and `LaneCodec` `get`/`set` callees.
* Roots: `localSlot`, `paramPlace`, `provider {binding}` (with `provider` index, `ty`,
  `mutable`, `source` = `usesParam {requirement}` | `contractField {field}` | `rootProvider`,
  `kind`, `space`, `target`), `capabilityRepresentation`, `temporary`.
* `Contract`: `fields` (each `FieldStorageLayout`: name, type, space, mutability, first slot or
  word, slot count, lane), `codeSlotCount`, `init {func, payable, argsTy, argFields, decode,
  effects}` with `decode {decode, inputTy}`, `runtime {rootProvider, arms}`
  with each arm `{name, func, payable, fallback, selector, signature, argsTy, argFields,
  decode, retTy, returnValue, effects}`. `argFields[p]` is the field of the decoded message the
  body's argument `p` takes (`ArgBinding::tuple_index`; for `init`, the parameter's place).
  `effects` are the effects the entry code passes, `{provider, ty, source}` with `source` a
  contract field or the root provider (`owner_effect_bindings` and
  `resolved_provider_binding_for_instance_effect`, as MIR's entry plan).
* Constants are reified for the type they define (`reify_runtime_const_for_ty`), so
  `description` and `evidence` hold plain values; `invalid` holds none.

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
* A place resolves step by step (`placeBase`, then `walkPlain`/`Item.walk` with `refStep`): a
  cell reference extends its path;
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

`InterpState` holds the cells, and the type each was made for (a ghost store typing no
behaviour reads). `SpecError` is `unsupported (what)` (a construct not defined yet),
`malformed (what)` (a program breaking the IR's invariants: a mismatched arity or part count, a
missing layout or drop elaboration), or `obligation (o) (what)` (a frontend obligation broken;
see "Frontend obligations"). The interpreter's helpers are polymorphic in the monad (`MonadHost`), run at
`InterpM`. `SpecError` is a layer outside `Fe.M`,
so it can never be mistaken for a Fe `Exit`; `Exit.stop` carries only the host world.

### Machine

`Fe/Sem/Machine.lean`. A `Machine` is a list of `Frame`s, innermost first. A `Frame` is
`{func, body, block, stmt, env (SSA values), roots (the location each root names), borrows
(open mut borrows of packed lanes), pending (the call it waits on: what its result is for, and
the lane copies that call holds), sessions (suspended projection frames, by the value the call
defined, with their lane copies), work (the work items of the statement it is at), flags (drop
flags)}`.

`step` is total and non-recursive: one statement, or one terminator. `run` is the single
recursive definition (`partial_fixpoint`); divergence is `none`. `runFuel n` runs at most `n`
steps and returns the machine where it stopped; `runFuel_run` proves that `runFuel n` followed
by `run` from there is `run`. Everything structural (arithmetic, casts, codecs, constants,
place arithmetic) is outside the fixpoint; codecs recurse over types with fuel
`types.size + 1`, spent only on the parts of aggregates (a scalar takes none), and running out is
`malformed`. `constValue` is structural (with `constValues`), and no definition a step uses is
well-founded, so the kernel evaluates concrete runs (`decide +kernel` through `runBounded`, a
test in `Tests/Main.lean`). No definition matches an array literal (Lean makes no equation
lemmas for that); one-field products go through `oneField` and `Value.single?`.

* **Work items.** A statement whose work needs calls (locating a collection's entry, a packed
  element's codec `get`/`set`, destructors, lane store-backs at `End`, return and halts) keeps
  what is left of its work as items in its frame (`Frame.work`, `Item`); `step` does one item.
  An item that needs a call pushes the callee's frame; its `Return` hands the value to the item
  waiting for it. Nothing is done twice: the calls a statement needs run in the order it needs
  them, each in the world the previous one left, and the statement's own work around them runs
  once, reading each place when MIR reads it (a call's effect arguments in order, each located
  and held before the next, `resolve_place_address`/`hold_lane`; a drop's parts in order, the
  place resolved anew, its entries located, for each read, right before it, `drops.rs`
  `read_part`).
* **Places.** A place resolves step by step (`Item.walk`, `refStep`): a cell reference extends its path; a
  storage reference moves by field placement, enum field slots and array strides, re-rooting in
  the space a part's type is pinned to after each step; a byte reference adds the memory
  offsets; an `Entry(key)` step calls the collection's `locate` with the collection, its slot and
  the key, and lands at the location's slot in the collection's space, or at an `entryLane` of
  the word there when the collection packs its elements (a further step reaches a part of the
  element). A `capabilityTarget` base whose carrier holds several accesses selects one by the
  first steps.
* **Roots.** Local slots and owned parameters are fresh cells. A provider root is the place the
  caller's effect argument of its provider names, whatever the provider's source (MIR passes
  every effect as a reference: `lower_call` lowers `effect_args` into the call's inputs); a
  root provider with no effect argument is a fresh root object (it holds no data). A temporary
  or capability representation is a cell made from its value where its place is first named
  after each definition of that value (MIR writes the root's slot at every definition).
* **Calls.** An intrinsic is computed in place; it takes a view of a scalar as the scalar
  (`lower_visible_call_args`), halts included. A body: the caller's effect arguments are
  resolved first, in order; a `mut` one on a packed lane becomes a copy; an argument whose place
  is that of a copy made for an earlier one is that copy, not resolved again (MIR's `held`, by
  place); the callee frame is pushed (`enter`, which checks the arity against `paramCount`).
* **Borrows and views** hand out the place; a lane read with the rest of its slot (not partial)
  is the whole slot (`lower_runtime.rs`'s `AddrOf` keeps only a partial lane). A `mut` borrow of
  a packed lane is a copy stored back at its `End`; one of a part of an element a collection
  packs is a copy of the whole element, read with one `get` and stored back with one `set`
  (`hold_lane`). A `mut` borrow opened for a value whose borrow is open is `malformed`.
* **Projections.** `Yield` suspends the projection's frame, set to resume at its slide with the
  resume arguments bound, as a session of the caller keyed by the call's result; the caller gets
  the granted value. A session opened while one for the same value is open is `malformed`. `End`
  of a session pushes the suspended frame; the slide's `Return` stores back the session's lane
  copies. A frame that returns with a session or borrow open is `malformed`.
* **Drops.** A drop destroys the parts its elaboration lists whose flags are set and, for each
  variant field on the path, whose value is that variant: a part with drop glue is passed to its
  type's `Drop::drop`, except the running `drop`'s own `self` (destroyed field-wise); otherwise
  its components in order (the variant's fields, an array's elements, a struct's fields). The
  spec is target-independent: every live part with drop glue is destroyed; `needs_drop::<T>()`
  is the serialized per-target fact. Flags start as the elaboration says and are updated at block
  starts, after statements and before terminators. A part whose flags are not all set reads
  nothing and locates nothing. A variant check, and the destruction of an enum without a
  destructor, read the tag alone (`EnumGetTag`; `Panic(0x21)` if it is no variant).
* **Halts** (`ReturnData`, `ReturnWord`, `Stop`, `SelfDestruct`), as `halts.rs` `unwind_halts`
  does: the frame that halts stores back the copies it holds, in creation order; then the return
  data is read (`ReturnWord`'s is its word's 32 bytes, big-endian, read from no memory); then
  each caller in turn stores back the copies it holds (`Item.unwind`); then the
  self-destruct and `Fe.M.stop`. A frame holds a copy from its making until its store-back is
  done (`HoldLane`/`ReleaseLane`): the copies of the effect arguments located so far, of the call
  it waits on, of its sessions and borrows, and those being stored back. A halt while one is under
  way (in a codec that a store-back calls) halts at once, storing back nothing more: the
  store-backs' calls are the plain callees, not their unwinding variants. Revert, panic and
  trap abort with nothing stored back. Slides do not run on a halt.
* `Fail(Assert)`: with a message, revert with Solidity `Error(string)`; without, `Panic(0x01)`.
  `CheckIndex`: `Panic(0x32)` unless the index is below the array length.
* Constants: the compiler's reified value; a `DynString` literal is fresh memory holding its
  length word and bytes (`lower_dyn_string_literal`); a byte array constant is its bytes.

### Packed lanes

`docs/language/effects.md` ("A packed storage lane provided to `mut` effects is a memory copy
stored back when the call returns") and MIR (`crates/mir/src/runtime/lower/body.rs` `lower_call`
around lines 2964–3020; `end_lane_extent`/`store_lane_copy` around 5322–5365;
`crates/mir/src/runtime/lower/halts.rs`):

* A direct `Store` to a packed lane writes storage at that statement (`body.rs` 820–835
  resolves it to `ResolvedPlace::Lane` and writes the lane).
* The entry code passes an arm's or `init`'s contract fields as references (`synthetic.rs`
  `emit_entry_effect_args`, `MakeContractFieldRef`): no copy at the entry.
* A `mut` effect argument whose place is a packed lane passes a fresh cell holding the lane's
  value, one per place; it is stored back unconditionally when the call returns
  (for a projection, when its session ends), or before a successful halt.
* A `mut` borrow of a packed lane is a copy stored back at the borrow's `End`.

Intended consequences: a store-back happens under a static call even when nothing was
written (it fails with `Exit.static`), and a narrowed newtype's range revert happens at
store-back.

### Contract entry

`Fe/Sem/Contract.lean`, following `crates/mir/src/runtime/synthetic.rs`:

* `runtime`: calldata shorter than 4 bytes → fallback arm or revert with no data; selector =
  `calldataload(0) >> 224`; an arm whose selector matches, else the fallback arm, else revert
  with no data (`build_dispatch_root`).
* Arm entry: non-payable arms revert with no data on nonzero call value
  (`emit_nonpayable_guard`); `decode_runtime_args(mut root)`; the arm body on `argFields` of the
  message, with the effects of the arm's plan; `ContractHost::return_value(mut root, result)` or
  a halt with no data.
* The entry semantics take the runner of each call (`Runner`; `run` by default). Tools pass a
  bounded one (`Fe/Sem/Bounded.lean`: `runBounded`, and `runChecked`, which checks typing after
  every step); a bounded run that does not finish counts as diverging.
* `initEntry`: non-payable check; if `init` takes arguments: revert with no data if
  `codesize < current_code_region_len`, `decode_from_bounded(args, 0, codesize - current_code_region_len)`
  where `args = CodeArgs { base: current_code_region_len }`, a view of the bytes after the region
  that reads them from the code (`.code` places), and take `argFields` of the tuple.
  Then a buffer for the immutable fields' words is allocated; while `init` runs each immutable
  field is a cell starting at the zero of its type; afterwards each is written at its word of
  the buffer as it lies in memory (`serialize_init_immutables_into_buffer`). `initEntry`
  returns the buffer's bytes: the deployed code is the runtime region followed by them (the
  region's bytes are the host's; the tests' `callDeployed` installs a stand-in for it).

## The host interface

`Fe/Host/Host.lean`: `Host ρ σ` is a record of operations in `Fe.M ρ σ` on words (`Nat`s below
`2^256`) and bytes, derived from `RuntimeBuiltinFuncKind` and what `synthetic.rs` uses:
`alloc`, `memRead`, `memWrite`, `sload`/`sstore`, `tload`/`tstore`, `callDataRead`,
`codeRead`, `returnDataRead` (`Exit.oob` past the end), `ctx` (address, caller, call value,
origin, gas price, coinbase, timestamp, number, prevrandao, gas limit, chain id, base fee, self
balance, blob base fee, gas, calldata size, code size, return data size, msize, current code
region length), `balance`, `blockHash`, `blobHash`, `extCodeSize`, `extCodeHash`,
`extCodeRead`, `keccak256`, `log`, `messageCall` (the opcode's words; the host reads the
input, writes the output and sets the return data), `createAccount`, `selfDestruct` and
`initCodeRegion` (where a deployed contract's creation code lies in the running code). The last
four are `Option`al results: `none` is the host not providing them, which the interpreter reports
as unsupported. Halts and failures are `Fe.M`'s exits. State changes under a static call fail
with `Exit.static` in the host.

The reference host (`Fe/Host/Reference.lean`): memory grows as `World.lean`'s `alloc` does
(next bytes at the end, divergence past `2^256`; an empty write touches nothing), storage and
transient storage as association lists from slots to words (both modulo `2^256`), logs, return data, a static flag, and the call's
context as explicit fields of its environment (block and transaction values, balances, block
and blob hashes, code sizes and hashes). Message calls go through a table of callee behaviours
by address (`returns data` / `reverts data`); an account it does not list behaves as one with
no code (success, no return data); the identity (4) and SHA-256 (2) precompiles answer as the
EVM's. It makes no creations and no self-destructs, and finds creation codes only where its
environment lists them.

## Differences from the exporter's model and from bytecode

| Category | Exporter (`lean-export`) | fe-spec | MIR / bytecode | Observable difference, and when |
| --- | --- | --- | --- | --- |
| Direct store to a packed lane | Deferred: a function given a lane holds a copy for its whole body and stores it back at calls, returns and halts (`LaneCopy`, `HeldCopy`) | Stored at the statement | Stored at the statement | Exporter vs MIR/fe-spec: the order of the store against later failures, calls and logs (`review.fe`: `Bad` reverts with no data before its overflow; `Check` reads the stored word back). |
| Lane copies of `mut` effect arguments and borrows | Values threaded through `Carrier::Value` and outs | Copy-in/copy-out cells, stored back unconditionally | Same as fe-spec | None intended. |
| Halt store-back order | Unwinding, by frame | Innermost frame first, within a frame by creation | `halts.rs` `flush`: the copies held on every path first, by local, then those held on some paths only (by their flags) | When two copies held at a halt would fail differently on store-back and one is held on some paths only. |
| Inspecting an enum read from contract state | — | The whole value is decoded at the `Load`: a payload's invalid tag panics `0x21` | A value MIR binds to its place (`PlaceBoundValue`, e.g. one rooted at a contract field) has only its tag read by a `match`, `GetEnumTag` or `IsEnumVariant`, and its payload where a part is used | When contract state holds an enum whose dead payload holds an invalid tag (written by raw storage access) and the program inspects the enum without reading that payload: fe-spec panics `0x21`, bytecode goes on. Predicted from reading MIR; not reproduced: the targeted three-way tests (`FeProofs/Targeted` in the proofs repository, branch `fe-spec`) agree on these programs (bytecode panics `0x21` as fe-spec does); no program showing a difference is known. |
| A halt in a store-back of a halt | — | Halts at once | Same: the flush calls the plain codec | The copies not yet stored back are lost (`review3.fe` `Both`). A compiler question rather than a difference: `effects.md` says a halt stores back every copy. |
| Halt unwinding | `Fe.M.unwind` of callees | Store back, then halt | The unwinding variant copies the return data to a fresh allocation first (`record_halt`) | `msize` only; not observable after the halt. |
| `needs_drop::<T>()` | `ty_has_drop_glue` | `runtime_needs_drop` (serialized) | `runtime_needs_drop` | Exporter vs bytecode: branches on `needs_drop` in `core::ptr`. |
| Destructors | Called | Every live part with drop glue | On EVM a part whose `drop` has no effect is not destroyed (`runtime_needs_drop`) | A destructor that diverges, or a part whose read faults (an invalid enum tag): fe-spec diverges or fails where bytecode goes on. |
| Dead-load elision | Executes the load | Executes every `Load` | Drops unused whole-root loads (`body.rs` 941–950, 4754–4775) | A dead load of an enum whose stored tag is out of range: `Panic(0x21)` in fe-spec, success in bytecode. Predicted from reading MIR; not reproduced: the targeted three-way tests (`FeProofs/Targeted` in the proofs repository, branch `fe-spec`) agree on these programs (bytecode panics `0x21` as fe-spec does); no program showing a difference is known. |
| Cells vs linear memory | Locals are Lean variables | Frame roots are abstract cells | Locals live in EVM memory/stack; scratch `0x00–0x40`, free-memory pointer | `msize()`, raw `mload` of unallocated memory, pointer values: allocation addresses differ (the reference host allocates from address 0 like `World.lean`). |
| Init `codesize` check | Omitted | `codesize < current_code_region_len` reverts with no data (`synthetic.rs` 471–492) | Same as fe-spec | Exporter vs bytecode on truncated creation code. |
| Deployed code | `init_entry` returns the immutable words | Returns the immutable words | Returns the runtime code followed by them | Prepending the runtime region is the host's. |
| Views of snapshot types | Loaded at the view | A reference, read at use | A reference or value per layout | None: the access checker forbids writes to a viewed place while the view lives. |
| Integer representation | Canonical 256-bit words | Mathematical integers | Words | None (arithmetic agrees: `Fe/EVM/Int.lean`). |
| Constants | Runs the constant's body, or folds it | The compiler's reified value | Reified | None for admitted constants. |

## Coverage

Construct → serialized (S) / interpreted (I). "–" means it fails loudly; "unverified" means
the semantics is my reading of MIR/codegen, for the differential run to confirm.

| Construct | S | I |
| --- | --- | --- |
| `Forward`, `ProjectValue`, `Load`, `Borrow`, `MakeView` | yes | yes |
| Place steps: field, variant field, index, `Entry` (incl. maps of maps, packed elements and their parts, pinned spaces) | yes | yes |
| `StructuralRepack` | yes | yes: the source value, as MIR lowers it like `Forward` (`body.rs` 1169–1214); the checker requires the two types to be of one shape (`sameShape`), not `verify_repack`'s mapping (not reached in the corpus) |
| `CodeRegionRef`, `CodeRegionOffset`, `CodeRegionLen` | resolved manual roots only | yes: a zero-sized item, and the region the host finds by the root's name (unverified, not reached in the corpus) |
| `Const`: unit, bool, int, string, byte arrays, struct, tuple, array, enum, reified descriptions and evidence | yes | yes |
| `Const`: `DynString` literal | yes | yes (unverified: the literal's memory layout) |
| `Const` ref | yes (the compiler's value) | yes when evaluated |
| `Unary`, `Binary`, `ScalarCast`, `PointerCast`, `ArrayRepeat`, `AggregateMake`, `EnumMake`, `GetEnumTag`, `IsEnumVariant` | yes | yes |
| `Call` of a body, closure, `init`, recv arm, projection | yes | yes |
| Builtins: memory, storage, transient, calldata, code, return data, context, keccak, keccak of words, logs, halts, reverts, panics, arithmetic builtins, `needs_drop`, `clear`, `realloc` (EVM), byte order (EVM) | yes | yes |
| Builtins: message calls, precompile calls, creation, self-destruct, `extcodecopy` | yes | through the host; the reference host makes calls from its table, no creations |
| Builtins: `Sha256Compress` | yes | yes (FIPS 180-4 vector) |
| `panic_with_value::<T>` | as the call of `std::evm::revert` or `revert_error` MIR lowers it to (`panic_payload_revert_key`), on every target: MIR instead traps on a non-EVM target when the payload is not encodable (`body.rs` 3244–3254), which the serializer does not reproduce (all of the corpus is EVM) | yes |
| Numeric intrinsics, `__bitcast` | yes | yes |
| Contract metadata (`init_code_offset`/`len`) | yes | through the host |
| `Store`, `End` (borrows, sessions), `CheckIndex`, `Drop` (flags, `Drop::drop`, field-wise) | yes | yes |
| Terminators, `Yield` (sessions, slides) | yes | yes |
| Roots: all kinds; immutables during `init` | yes | yes |
| Entry plan: runtime dispatch, arms, `init`, immutables | yes | yes |

Checking (`Fe/IR/Check.lean`, `Fe/IR/Verify.lean`, `Fe/Sem/Typing.lean`): every corpus program
passes `Program.check`, and the checked runner finds no ill-typed machine in any run.
`Verify.lean` follows `verify.rs` rule by rule, with these differences:

* Weaker than `verify.rs`: a `StructuralRepack` is checked for types of one shape (`sameShape`),
  not against its mapping (`verify_repack`); a call's effect argument is not checked against its
  `provider_target_ty` (the IR does not give `provider_semantics`); a constant is compared with
  `boundaryCompatible` (equal, or capabilities of one kind of compatible
  targets, a capability's target where a value is expected), not
  `structural_types_are_boundary_compatible`, which also relates distinct type ids of one
  structure; `ArrayRepeat` is not checked for a `Copy` element (the IR gives no `ty_is_copy`);
  the parameter and result types of entry codecs (`locate`, `get`, `set`) and the layouts'
  consistency with the type kinds are not checked; dominance is checked as "defined on every
  path" (a must-dataflow, `checkDefinedBeforeUse`), which is what `Frame.value` needs, and not in
  unreachable blocks.
* Stricter than `verify.rs`: the entry block takes no parameters (`enter` binds none; the
  normalizer makes none); `Return` without a value requires a projection or a unit result even in a
  synthesized body without an HIR body (`verify.rs` 608–615 skips it there; the IR does not say
  which bodies those are); the two distinct-but-structurally-equal cases above are rejected.
* As `verify.rs` (since review 4): a call of a callee with an unbound `_` parameter (`paramTys`
  gives no type for it); a `MatchEnum` without a default need not list every variant
  (`execTerminator` fails on a variant it lists no case for); no `Const` of a type with a
  capability but a `DynString` literal (`is_literal_allocation`); `GetEnumTag`'s result is
  `enum_tag_ty`; a call result is of the callee's result type exactly (no coercion at `Return`;
  `verify.rs`'s structural compatibility is not followed); `CodeRegionOffset`
  and `CodeRegionLen` are `u256` and indices `usize` by kind, not by name; description and
  evidence constants are checked; byte constants are lowercase hex (as `hexBytes` reads them);
  a temporary's value and a capability representation's carrier are uses of a place rooted
  there.

A `Drop` need have elaboration only where it can run: blocks are cut at the first call to a
callee that cannot return (`mayReturn`, `semantic_may_return`), as the access analysis cuts
them; a body whose `mayReturn` is false must reach no `Return`.

A `Load` of an aggregate is decoded whole at the load, in every mode. MIR decides whether a
value read from a place stays bound to it not by the IR's `ReadMode` but by the semantic
body's local roles: `ReadMode::Read` marks an `InspectPlace` of a non-`Copy` type
(`normalize.rs` 734–742), and its local's role is `PlaceBoundValue` only when its type is a
capability or it projects from a place carrier (`lower/local_facts.rs` 64–72, 502–540), or, in
MIR, when it is a direct value rooted at a root provider (`runtime/lower/infer.rs` 541–553).
`enum_tag_expr` (`runtime/lower/body.rs` 2699–2733) reads only the tag of such a local's place.
So the IR does not determine the laziness, and fe-spec keeps the eager load (see the
differences table).

Corpus (`scripts/probe-corpus.sh` over Fe's `crates/fe/tests/fixtures/fe_test` and the proofs
repo's contracts): 260 of 260 contracts serialize. The probe (each `init` and arm with
zero-filled arguments, 1,041 runs) gives 930 returned, 77 reverted, 17 panicked, 13 trapped,
0 malformed, and 4 unsupported, all creations: the reference host knows no creation code
(`evm_init_code_hash` `Predict`/`Make`, `factory` `CreateChild`, `storage_bytes_to_memory`
`Deploy`).

## Proofs

**What the capstone holds for.**  fe-spec branch `format-v2` at the commit that carries this
text; the proofs repository's branch `fe-spec-v2` (`~/code/fe-equivm-proofs-final`, fe-spec as
the path dependency `../fe-spec`), whose default build checks the capstone; the fixtures
serialized by the Fe commit their provenance records (`compiler.commit`, branch `spec-ir-v2`);
the bytecode compiled by Fe `fae8daa033` with Sonatina `1f042432` (`FeScalarStore.build.json`,
`fe.pin`), byte for byte the bytecode the fixture's provenance records.

### Programs as constants

`fe_library lib from "fixtures/library.json"` (`FeSpecProofs/Programs/Library.lean`) reads the
library at elaboration time with the runtime reader (`Library.ofJson`) and adds one constant per
type (`lib.ty.«key»`), per function (`lib.fn.«key»`), per body (`lib.fn.«key».body`) and per
block (`lib.fn.«key».blk_j`), each named by its key, and `lib : Library` assembled from them.
`fe_program scalarStore from "fixtures/scalar_store.json" using lib` (`FeSpecProofs/Programs/*.lean`)
links the contract file against that library (`Program.link`, which refuses a contract whose
recorded library ingots `lib`'s file does not have; the file is found from `lib.file`, relative
to the root of the package that loaded `lib`, and must have the text `lib` was loaded from,
`lib.digest`) and adds the contract's own entries the same way
(`scalarStore.fn.«scalar_store::FeScalarStore::recv<scalar_store::FeScalarStoreMsg::Get>»`), the contract plan, and
`scalarStore : Program`, whose tables list the library's constants followed by its own: two
programs loaded against one library share the library's constants.  Each constant `c` of a type
or function also has `c.id`, its index (reducible; the same in every program for a library
entry), which proofs use where the interpreter takes an index
(`callFunc scalarStore host scalarStore.fn.«…».id args`).  Every lookup lemma is checked by the
kernel alone, and in the simp set `fe_prog`: `c.kind_eq : c.kind = .body … c.body`, the body's
fields as literals (`c.body.values_eq`, …), `c.body.blocks_get_j : c.body.blocks[j]? = some
c.blk_j`, the blocks' fields, a type constant and `contractPlan` unfolded to their literals (they
are small, and `match` needs them), and the lookups by literal index: for the program's own
entries `p.types_get_i : p.types[i]? = some c` (and `funcs_get_i`, `…_getElem_i`); for the
library's, once for every program that extends the library,
`lib.funcs_get_i : ∀ prog, lib.Extends prog → prog.funcs[i]? = some lib.fn.«key»` (and the
others, and `lib.target_eq`), whose hypothesis `simp` discharges with `p.extends : lib.Extends p`
(proved by the loader, in `fe_prog`) for a loaded program, or with `h` for any
`prog` (`fe_run [h]`).  So a run lemma about a library function is stated and proved once for
every program that extends the library: `returnValue_u256_spec`
(`FeSpecProofs/ReturnValue.lean`) runs `<Evm as ContractHost>::return_value<Sol, u256>` for any
such program, and FeScalarStore's `get_entry_spec` and ERC20's `totalSupply_entry_spec` both use
it (`callFunc_ne_returnValue` unfolds every other call, leaving that one to the lemma).
`ToExpr` is derived for every IR inductive, found from the IR modules, so new IR types and
fields need no change here.  `lake test` checks that each loaded fixture and the library equal
what the runtime reader reads, and that each fixture's recorded source hash is the keccak256 of
its `fixtures/<name>.fe` (`Tests/Load.lean`).

Load times (this machine, `lake build` of the module, its imports built): `fe_library` of the
fixtures' library (108 types, 438 functions) about 15 s, once; `fe_program` of FeScalarStore
0.7 s and of ERC20 1.7 s (format version 1: about 5 s each, every `std` function a constant of
each program).

### Stating a correspondence

`InterpM.result m s := (fun r => r.map (·.1)) <$> (m.run s).run` is what `m` returns from
interpreter state `s`, with the cells it made dropped.  A correspondence for function `f` of a
loaded program `p` is

```
theorem f_spec (host : Host ρ σ) (a b : Int) (s : InterpState) :
    (callFunc p host f #[.int a, .int b]).result s = (fun x => .ok (Value.int x)) <$> shallow a b
```

for **any** host and any interpreter state, with `shallow : Fe.M ρ σ Int` written by hand from
the Fe source and checked against the exporter's golden model.  It is an equality of host
computations, so every host operation the interpreter makes appears, in order, on the shallow
side (`ScalarStore.get_spec`: one `host.sload 0`); a pure function's shallow side is pure.  It
says the interpreter never gives up (`SpecError`) on these arguments.  Proved so far
(`FeSpecProofs/`): `ints` `Narrow`; `enums` `Area` (a call and an enum match) and `Grow` (a local slot,
a `mut` borrow of its payload); `loops` `Triangle` (`while` over local slots) and `Collatz`
(`loop` with `break`, a call and an `Option` match per iteration); FeScalarStore's runtime
dispatcher (`dispatch_spec`), both arms' whole entries through the standard library's ABI
decode and `return_value` (`get_entry_spec`, `set_entry_spec`, composed in `runtime_spec`), the
`init` entry (`init_entry_spec`), the bodies of the `get` and `set` arms, and a set followed by a
get on any host with the storage laws (`set_then_get`, on `runM` from a state `StorageLaws`'
`valid` holds in).  An entry theorem's right side has the
entry's type, `Fe.M ρ σ (Except SpecError (Empty × InterpState))`, and is written polymorphically
(`Shallow.getEntry host : Fe.M ρ σ α`), since an entry only halts or fails.

Loops are equalities too, not partial correctness: the shallow loop is a `partial_fixpoint`
like the golden model's, and the loop lemma (`Loops.loop_spec`, `collatz_loop`) is stated at the
loop head for any SSA environment and proved by induction on the iterations left, unfolding
`run` (`go_run`) on one side and the shallow loop's equation on the other.  Neither side's
fixpoint induction is needed when the loop terminates on the arguments in question; for a loop
that may not, `run_partial` (`Fe/Sem/Partial.lean`, from `run.fixpoint_induct` and
`admissible_interp`) gives "every result `run` returns satisfies `Q`" from an invariant of
machines that `step` keeps.

### The tactic workflow

`fe_simp [InterpM.result, callFunc]` enters the call; then `fe_run [facts]` steps the machine
(`fe_step`: rewrite `run` once by `go_run`, resolve the block and statement with `fe_look`, then
`fe_simp`, a `simp only` set of the interpreter's definitions, the `fe_sem` monad lemmas
(`(m.run s).run` normal form: `go_bind`, `go_newCell`, …), array/list literal lemmas and
numeral simprocs, plus three simprocs that decide closed conditions by evaluation) until no
step applies: the run returned, or a step stopped at a condition on a symbolic value.  The user
then case-splits (`by_cases h : 0 ≤ a + b ∧ a + b ≤ 255`) and continues with `fe_run [h]`;
after a host operation the proof continues under it with `apply bind_congr; intro w`.
`fe_run_to b` stops at the start of block `b`, a loop head, where the induction hypothesis
applies.  The `facts` normalize what the interpreter computes to the shallow side's terms, e.g.
`((x.fdiv 2 % 256).toNat &&& 15) % 256 = x / 2 % 16` for a `u8`, `Int.tdiv_eq_ediv_of_nonneg`.

Costs (this machine, Lean 4.35.0, `lake env lean` of one module): loading a fixture 3–8 s,
`.olean` 8.6–17 MB; a machine step 0.1–1 s of `simp` (it grows with the goal); `FeSpecProofs/Ints/Narrow`
(5 branches × 13 statements) 9 s; `FeSpecProofs/Enums` (two arms, 7 branches) 28 s; `FeSpecProofs/Loops`
(both loops, their arms) 48 s; `FeSpecProofs/ScalarStore` (dispatcher, the `get` entry's ~300 steps)
100 s.  On `main` `3451bc9` (`lake build`, its imports built, on a machine shared with other
builds, so these are upper bounds): `FeSpecProofs/Loops` 250 s, `FeSpecProofs/ScalarStore`
(dispatcher, both entries, `set_then_get`) 190–210 s, `FeSpecProofs/ERC20Entries` 146 s,
`FeSpecProofs/ERC20Bodies` 250 s; `FeSpecProofs/ScalarStoreInit` took 135 s on the `main` before
`f61c6d0` (not re-timed).
Writing a proof is mostly finding, at each stop, the fact or lemma the next step needs;
an exploration of the `get` entry took 3–8 minutes per iteration.

### What the kernel evaluates

`run` is a `partial_fixpoint` (`Lean.Order.fix`, noncomputable), so a concrete run is evaluated
through `runFuel`/`runBounded`, by `decide +kernel` on a `Bool` test of the outcome
(`Meta`-level `decide` and `rfl` fail: they do not unfold the interpreter's irreducible
definitions).  `FeSpecProofs/Kernel.lean` checks three fixture runs on the reference host:
`narrow(10, 3)` of `ints` (under 0.5 s), `triangle(10)` of `loops` (1.7 s) and FeScalarStore's
runtime entry on `get()` with 7 stored (2.2 s, was 6.6 s in the scratch copy before `main`'s
codec refactor).

### Provability requests

Ranked by payoff.  Each is a change to `Fe/Sem/*` that the proofs need; none changes the
semantics.  1–3 are on `main` (`5908f33`, `4d36219`, `502dd8c`).  What is left of them:
`castValue` still gets no equation lemma from Lean (generating it exceeds the default
heartbeat limit, which `maxHeartbeats` does not raise), so `castValue_int'` unfolds it through
`Nat.brecOn`; splitting its fallback (the one-field product cases) into a separate definition
would let Lean generate it.  `peelScalar`, `ofWord` and `castValue` at a numeral fuel still make
`simp` unroll the fuel in the branch not taken, so `Fe/Sem/Lemmas/Machine.lean` keeps their
equations at scalar types (`peelScalar_scalar`, `ofWord_scalar`, `castValue_int'`, side
condition `scalarTy?`/`intTy?` decided by `simp`).  `intrinsic` is still unfolded by
`dsimp only [intrinsic]`.

1. **No array-literal patterns** (vault issue `fe-spec-array-literal-matches-block-simp`) (`Machine.lean`: `intrinsic`'s numeric arm `| .binary op, #[a, b]`,
   `peelScalar`, `ofWord`, `castValue`, `deliver`'s `.agg #[.int at_, .int offset]`;
   `Layout.lean`: `storeState`'s `#[x]`, `packedScalar`, `newtype?`).  Lean 4.35 generates no
   equation lemmas for a `match` on an array literal ("failed to generate equality theorems for
   `match` expression"), so `simp` fails as soon as it meets one of these definitions, and even
   `.eq_def` cannot be made.  The proofs work around it by `dsimp only [intrinsic]` (which
   reduces the match by evaluation) and hand-proved equations (`peelScalar_succ`,
   `peelScalar_scalar`, `ofWord_scalar`, `castValue_int`, `storeState_int`, `storeBytes_int`,
   by definitional unfolding).  Fix: match on `xs.toList` (`| [a, b] =>`) or test `xs.size`.
   It cost the most time on FeScalarStore's entry: the ABI code calls intrinsics and casts at
   every step, and each workaround lemma had to be found by a stuck proof.
2. **`constValue` by structural recursion** (`Machine.lean`): a mutual `constValues : List
   ConstValue → …` instead of `elems.attach.mapM` (well-founded).  It is the one definition that
   keeps the kernel from evaluating concrete runs (`decide +kernel` then checks `get()` in 7 s).
3. **Codec fuel** (`Layout.lean` `loadState`, `storeState`, `loadBytes`, `storeBytes`; `Machine`
   `emptyValue`, `peelScalar`, `ofWord`, `castValue`, `zeroValue`): the fuel is the numeral
   `prog.types.size + 1` for a loaded program, so `simp` unfolding one of them unrolls every
   level of fuel in every arm, including those not taken (`maximum recursion depth`).  A proof
   must use one-level lemmas instead.  Either recurse on the type's depth computed once per
   program, or give each a separate definition for the scalar case that the recursive one calls.
4. **`for` loops with `let mut`** in the codecs (`Layout.lean` `loadState`/`storeState`/
   `loadBytes`/`storeBytes` for arrays, enums and structs): proofs over aggregates in contract
   state or memory would need `forIn` lemmas; `List.foldlM`/`mapM` forms have `simp` lemmas.
5. **`Frame.define` recomputes the roots** (`(fr.roots.zip fr.body.roots).map …`) at every
   definition, which every step's `simp` must reduce over the body's roots; a per-body table of
   the temporaries each value has would keep the step small.

### On the EVM host: the bytecode refines the interpreter

The capstone, in the proofs repository (branch `fe-spec-v2`, worktree
`~/code/fe-equivm-proofs-final`, whose fe-spec path dependency is this checkout, `../fe-spec`):

```
-- FeProofs/ScalarStore/SpecCorrect.lean
theorem feScalarStoreRefinesSpec : RefinesOn .P1 feScalarStoreBytecode contract CalldataFits
-- contract := { Exported.contract with runtime := specEntry (Fe.Sem.runtime scalarStore (specHost 0 [])) }
theorem runtime_exits (I : ExecutionEnv) (w : World) (hmem : w.memory.size + 32 < UInt256.size)
    (hfits : I.calldata.size < 2 ^ 64) :
    ∃ f, (((Fe.Sem.runtime Fe.Proofs.scalarStore host).run {}).run).exec I w.reserved =
      some (.error f)
-- FeProofs/ScalarStore/SpecDeploy.lean
theorem feScalarStoreDeployRefinesSpec :
    RefinesDeploy .P1 feScalarStoreCreationBytecode feScalarStoreBytecode fullContract
      (fun args => ∃ v : UInt256, args = ctorTail v)
-- fullContract := { contract with init := fun _ => initM }, initM the interpreter's initEntry
```

The runtime bytecode of FeScalarStore refines fe-spec's interpreter of its serialized program on
the EVM host at profile `P1` (exit kind, return data, accounts, logs and revert payloads: `P1` is
the strongest profile `Fe/EVM/Refine.lean` has), on calldata below `2 ^ 64` bytes; its creation
bytecode, with one ABI-encoded `uint256`, refines the interpreter's `initEntry` (from
`init_entry_spec`, `FeSpecProofs/ScalarStoreInit.lean`).  All depend on `propext`,
`Classical.choice` and `Quot.sound` only.

The claim is the certificate together with `runtime_exits`.  `specEntry` makes a `SpecError`
divergence, and `RefinesOn` admits a diverging model wherever the bytecode is `Exhausted`, so the
certificate's type alone does not say that the interpreter never gives up; `runtime_exits`
does: on every environment with `CalldataFits` the interpreter ends in a Fe exit.
`specEntry`'s `reserve` (low memory grown to `0x60` bytes) is an EVM-host entry shim outside
`Fe.Sem.runtime`, the one the exported entry starts with.  Memory is not compared (`EndsAs`):
the interpreter allocates its return buffer in its own place.

`CalldataFits` is load-bearing.  For calldata of `2 ^ 64` bytes or more the interpreter and the
bytecode differ in both directions: the interpreter follows std's `downcast_truncate` of the
calldata size to `u64` (`size % 2 ^ 64 < 36`, `set_entry_spec`), the bytecode checks the full
size (`BadHead`: Sonatina removes the `trunc i64; zext i256` of the size under its calldata-size
bound).  This is the known calldata-size assumption, not a new divergence.

Route:

1. `runtime_spec` (here, host-generic): the runtime entry as the host operations it makes.
2. `SpecCorrect.lean`: at `specHost`, one `EndsAs` per branch (`get_endsAs`, `set_endsAs`,
   `short_endsAs`, `noMatch_endsAs`) against the hand-written `Model.runtime`, using the model's
   own lemmas (`runtime_get`, `runtime_set`, …) for its side; `runtime_endsAs` combines them.
3. `RefinesOn.of_common` with the exported contract's `P1` certificate
   (`Sonatina.feScalarStoreRefinesExportedP1`, through the Sonatina sidecar) and its
   `Exported.runtime_endsAs`: both the interpreter and the exported entry end as `Model.runtime`
   does, so the bytecode's agreement transfers (`Agrees.to_endsAs`, `Agrees.of_endsAs_common`).
   Deployment the same way: `init_endsAs` against `Model.init`, with
   `Sonatina.feScalarStoreDeployRefinesExportedP1` and `Exported.init_endsAs`.

`Fe/EVM/SpecHostLemmas.lean` (proofs repository) is the reusable part: `specHost`'s operations as
`rfl` equations (needed because `simp` cannot unfold `specHost`: its `messageCall` and
`createAccount` match on array literals; the refactor is the same as for the interpreter, list
patterns or size tests), `bytesNat_eq`, `natBytes_eq`, `readBytes_zero_32`, `selector_eq`,
`calldataWord_eq`, `specEntry`, `specEntry_exits`, `Agrees.to_endsAs`,
`Agrees.of_endsAs_common`, `RefinesOn.of_common`.

Recipe for the next contract: load its JSON with `fe_program`; prove a host-generic
`runtime_spec` (dispatcher plus one `…_entry_spec` per arm with `fe_run`) and `init_entry_spec`;
at `specHost`, one `EndsAs` per branch against the contract's hand-written or exported model,
rewriting with `runtime_spec` and the `SpecHostLemmas`; `runtime_endsAs` by the selector case
split; one `RefinesOn.of_common` with the contract's existing certificate, and `runtime_exits`
from `runtime_endsAs`, the model's termination and `specEntry_exits`.  FeScalarStore's took
about 60 lines per arm.

### Provenance

The certificate is about `fixtures/scalar_store.json` and the bytes of the proofs repository's
`runtime.hex`/`creation.hex` (with `FeScalarStore.sidecar.json`).  The fixture is the output of
`fe build --emit spec-ir` (`scripts/sync-fixtures.sh`, which refuses a dirty Fe checkout), and
records the commit of the compiler that serialized it, the keccak256 of its source and the
keccak256 of the creation and runtime code the same run compiled (`scalarStore.provenance`).
In the proofs repository, `FeProofs/ScalarStore/SpecSource.lean` (imported by `SpecDeploy.lean`,
in the default build) proves by `decide +kernel` that the certified `feScalarStoreBytecode` and
`feScalarStoreCreationBytecode` hash to the recorded runtime and creation hashes
(`runtime_provenance`, `creation_provenance`), and fails the build unless its `FeScalarStore.fe`
hashes to the recorded source hash (a compiled check, reading the file from the package root: a
file is not a kernel term).  The
certified bytes were compiled by Fe `fae8daa033` (`FeScalarStore.build.json`, `fe.pin`), the
fixture by the commit its provenance names; the checks say that both runs produce the same
bytes from the same source.

### Not proved yet

* `ints` `Signed`/`Mixed` (signed bit-level operations: the shallow side needs lemmas relating
  `IntTy.wrap`/`shl` to readable formulas), `enums` `Half`, and anything with storage entries or
  drops.
* ERC20 beyond what `FeSpecProofs/ERC20*.lean` prove (the helper's `proofs-entries`, merged):
  the `totalSupply()` entry, the dispatcher, and the bodies of `totalSupply`, `balanceOf` and
  `allowance`; the other entries are not proved.

## Frontend obligations

Some programs pass `Program.check` (and `verify.rs`) and still break facts that other compiler
analyses guarantee of every program the frontend emits. The interpreter stops such a run with
`SpecError.obligation o what` (`Obligation`, `Fe/Sem/Value.lean`), apart from `malformed`: this is
the explicit contract between the frontend and the spec. No-`malformed` is stated for everything
else; each obligation can later be discharged by extending `Program.check` or by importing the
analysis' facts. The corpus never reaches one (the probe reports `obligation(…)` as its own
class).

| Obligation | Where | What discharges it in the compiler |
| --- | --- | --- |
| `uninitializedRead` | `readCell` of a cell holding nothing (a local slot before any store); `writeCell` into a part of one | definite initialization (the semantic body's assignment analysis; `verify_mutation`'s `allow_local_initialization` admits only whole stores) |
| `wrongVariant` | `projectValue` of a variant field through another variant; `readCell`/`writeCell` along a path through another variant (`Value.pathFault`) | match lowering: a variant field is read only under a test of that variant (`normalize.rs`'s pattern lowering), and the access checker keeps a reference into a variant from outliving a reassignment |
| `indexOutOfRange` | `projectValue` of an element past the end; a cell path's index past the end | a dominating `CheckIndex` the normalizer inserts for every dynamic index |
| `accessDiscipline` | a `mut` borrow or a session opened while one for the same value is open; `Return` with a borrow or session open | the access checker (`hir/src/analysis/semantic/access/check.rs`): an `End` after the last use on every path |
| `inexhaustiveMatch` | `MatchEnum` without a default and without a case for the variant | match exhaustiveness (earlier control flow rules the missing variants out; `verify.rs` 566–594 allows it) |
| `unreachable` | an `Unreachable` terminator reached | the lowering marks unreachable only blocks no path reaches |

## EVM host and the differential audit

The proofs repository (`fe-equivm-proofs`, branch `fe-spec`) depends on this package by path and
takes the model monad from it (`Fe.Core`, `Fe.Partial`, `Fe.Embed`; its own copies are gone).
Both packages have modules under the root `Fe`, so this package's library names its modules by
`globs` and has no root (`lakefile.toml`): a root `Fe` would claim the proofs repository's
`Fe.EVM.*` too. Lean's search path cannot split a root between packages either, so a file that
imports both elaborates with `lake lean <file>`, not `lake env lean`.

`Fe/EVM/SpecHost.lean` there is `specHost : Host Env World` on the exported models' EVM world:
each field is the operation of `World.lean`/`Calls.lean` exported code calls for it (`alloc`,
`sload`/`sstore`, `tload`/`tstore`, `emit`, `gas` from the feed, `call`/`staticcall`/
`delegatecall`, `create`/`create2`, `initCodeOffset`/`initCodeLen`, …), words converted at the
boundary. Not provided: `selfDestruct` (`Calls.lean`'s `selfdestruct` halts itself, and exported
code never calls it). `msize` is the memory size rounded up to a word. A run first reserves low
memory as the exported entries do (`reserve`), so that no allocation is at address 0.

The export audit (`scripts/audit_exports.sh`) runs each Fe-test call and each generated call
three ways from one world and feed: the bytecode in EVMLean, the exported model, and `runtime`
/ `initEntry` of the serialized IR on `specHost`, run by `runBounded` (each entry call bounded
by `interpFuel` steps; `SPEC_FUEL` sets another bound), or by `runChecked` with `SPEC_CHECKED=1`.
A contract the exporter stops at is still compared, between the interpreter and the bytecode.
`FeProofs/Targeted/` of the proofs repository drives the code reviews' scenarios and this
document's differences as Fe tests.
The deployment's result is the runtime code followed by `initEntry`'s immutable words, as for the
model. The comparison is the proofs repository's `P1` relation (outcome kind, return or revert
data, panic codes as their revert data, account map including transient storage, logs), with
its escapes for out-of-gas and stack overflow on the bytecode side; memory is not compared.
The audit prints `DIFF3` lines (pairs that disagree), `SPEC` lines (`unsupported`, `malformed`,
or no result within the bound), `NOIR` lines (no IR for a target) and three-way counts. The proofs repository's
README documents the lines and the command.

## Metatheory

`Fe/Sem/Theory/` holds the proved statements: no `sorry`, no axioms beyond Lean's
(`propext`, `Classical.choice`, `Quot.sound`). A run of an `InterpM` computation is
`runI x st r s` (interpreter state, host environment, host state); a run of a host operation is
`runM m r s`.

**Host laws** (`HostCodec.lean`), one vocabulary for every host. Both take a validity predicate
`valid : ρ → σ → Prop` on (environment, host state) that the laws assume and the writes keep: for
an EVM host on `Fe/EVM/World.lean`, that the executing account exists (`storeWord` drops a store
to an absent account).

* `StorageLaws host valid`: writes keep validity; reads give words below `2 ^ 256` and change
  nothing; a slot reads back the word last stored there modulo `2 ^ 256`; a store leaves every
  slot different modulo `2 ^ 256`, and the other state space, as they were; the same for
  transient storage (`sload`/`sstore`, `tload`/`tstore`, and `tload_sstore`, `sload_tstore`).
* `MemoryLaws host valid`: writes keep validity; for ranges below `2 ^ 256`, a read of a written
  range gives the bytes written and changes nothing, and a write leaves every read of a disjoint
  range as it was. Reads are assumed pure only where the range was written or a pure read was
  seen, which an EVM host's `mload` (no expansion of written memory) gives.

The reference host satisfies both with `Reference.valid` (every stored word below `2 ^ 256`);
its storage keys and words are reduced modulo `2 ^ 256`, as the EVM's.

**Proved.**

| Area | Theorems |
| --- | --- |
| Integers in range (`Int.lean`) | `arith_fits` (every `BinOp` on an operand that fits, at least 2 bits), `neg_fits`, `bitNot_fits`, `wrap_fits`, `ofPattern_fits`, `checked_fits`, `clamp_fits`, `saturating_fits` |
| Cell store (`Value.lean`) | `get_set` (read after write), `get_set_disjoint` (a successful read at a disjoint path is unchanged), on `Value.get`/`Value.set`; through `readCell`/`writeCell` in `CellCodec.lean` (below) |
| Codecs at the word (`Codec.lean`, `StateCodec.lean`) | `ofPattern_pattern`, `Lane.get_put`, `Lane.put_low`, `Lane.put_high`, `Lane.get_shift`, `Lane.ofPattern_pack`, `bytesNat_natBytes`, `ofPattern_bytes`; `Lane.get_mod` (a lane within the word reads the same modulo `2 ^ 256`), `Lane.get_put_apart` (a lane store leaves every lane apart from it), `Lane.shift_lt` |
| Host laws (`HostCodec.lean`) | `Reference.storageLaws`, `Reference.memoryLaws` |
| State codecs (`StateCodec.lean`), storage and transient storage alike | `storeState_loadState_{int,bool,ptr,string}` (whole slot; int at most 256 bits, pointer and string below `2 ^ 256`), `storeState_loadState_lane` (an integer in a shared or unshared lane within its word, narrowed included when the store succeeds), `storeState_loadState_lane_bool`, `storeState_loadState_newtype` (a newtype over an integer in its lane, `Address`-like and narrowed); `storeState_lane_frame` (a shared-lane store leaves a sibling lane's load as it was); `storeState_scalar_frame` (a scalar store, whole or in a lane, leaves every read of another slot or the other state space); each also gives `valid` after the store |
| Through `storeRef`/`loadRef`, state | `storeRef_loadRef_int` (whole slot or lane), `storeRef_loadRef_bool`, `storeRef_loadRef_newtype`; `storeRef_host`, `loadRef_host` (the codecs at the interpreter's fuel) |
| Memory scalars (`MemCodec.lean`) | `storeBytes_loadBytes_{int,bool,ptr,string}` (extent below `2 ^ 256`; pointer and string below `256 ^ size`), `storeRef_loadRef_memory_int` |
| Memory aggregates (`MemAggregate.lean`) | `storeRef_loadRef_memory`: any value of its type (scalars, arrays, tuples, structs, closures, enums), stored where a memory reference reaches with its extent `[addr, addr + memSize prog ty)` below `2 ^ 256`, is read back, for a table with `MemWF` (scalars fit their bytes; the parts of an array, product or variant lie within it and apart; tags fit their bytes); `storeRef_memory_frame`: the store leaves the interpreter's state and every read of a range outside the extent. Through `Stored`, `load_of_stored`, `stored_keep`, `storeBytes_stored` |
| Codec unfolding | `loadState_int_eq`, `storeState_int_eq`: a scalar load or store unfolds in one step at any fuel |
| Expressions (`Preservation.lean`, `ExprPreservation.lean`) | for an expression the typing rules accept, in a frame whose values are typed (`EnvTyped`, at `typeFuel`), the value is of the result's type: `evalExpr_forward`, `evalExpr_unary`, `evalExpr_binary` (both under `IntWidths`: every integer type has 2 to 256 bits), `evalExpr_isEnumVariant`, `evalExpr_getEnumTag` (under `EnumCounts`: at most `2 ^ 64` variants, and `CellsTyped`), `evalExpr_pointerCast`, `evalExpr_codeRegion`, `evalExpr_structuralRepack` (`hasType_sameShape`). With the frame's values typed at a fuel `f` (`EnvTypedAt`): `evalExpr_arrayRepeat`, `evalExpr_aggregateMake`, `evalExpr_enumMake` give the result at `f + 1`; `evalExpr_projectValue` from `f + path.size` gives it at `f`. `evalExpr_not_value`: `Load`, `Borrow`, `MakeView` and `Call` are never values of `evalExpr` (they are work items). Each typeFuel theorem also at any fuel (`…_at`). **Composed:** `evalExpr_typed`: under the fuel-free invariant `EnvTypedEx` (every defined value `Typed`, typed at some fuel), every form but `Const`, `ScalarCast` and `CodeRegionRef` accepted by the typing rules gives a `Typed` value of its result's type (`envTypedAt_of_ex` puts a frame's values at one fuel by `hasType_mono`) |
| Cells (`CellCodec.lean`) | `storeRef_loadRef_cell` (round-trip through a cell reference), `storeRef_cell_frame` (another cell, or a disjoint path of the same cell, unchanged) |
| Typing (`Run.lean`, `ExprPreservation.lean`) | `hasType_mono` (typing at a fuel holds at every larger one); `get_typed` (a part a cell path reaches of a typed value is of the type `cellPathTy` gives); shared lemmas: runs of throws, `zipExact`, `liftOp`, `typeInfo`, operand lists and host operations taken apart; the checker's `Except` steps; typing lookups |

**The invariant** intended for preservation is `Program.check prog = .ok ()` and
`Machine.Invariant prog st m` (`Fe/Sem/Typing.lean`): `Machine.violation prog st m = none`, and
every frame (and every frame suspended in a session) runs the body of its function in the program
(`Frame.ofProgram`). It is a store typing: every cell has the type it was made for
(`InterpState.tys`, a ghost field `newCell` records and no behaviour reads).

* Values: `hasType prog tys fuel ty v`, structural on the value's parts (the fuel bounds only
  their nesting; values are checked at `typeFuel prog` = `types.size + 1`). A reference is not
  followed: `refHasType prog tys target r` types a cell reference by its cell's type walked along
  its path (`cellPathTy`; an index step within the array's length, a variant step by shape, whatever variant the cell holds, so a reference
  that outlives its access is still typed, review 4's `fixtures/review4.json`), a host reference
  by its word address, a layout of the target for its space and a lane within a word of a state
  space, and a packed element's reference by its state space, word slot and offset and its
  element type walked to the target.
* `Machine.violation` checks: the machine has a frame; every frame but the innermost waits for a
  call; every cell holds nothing or a value of its type (`cellViolation`); each frame's arrays are
  as long as its body's, its block is in range, a root not yet located is a temporary or a
  capability representation, a codec's result belongs to a packed element, and the innermost
  frame's next item does not wait for a call (`frameShapeViolation`, also for every frame
  suspended in a session); a caller waiting to define a value from a call waits for one of the
  value's type (the callee's `funcResult`, or `never`); every defined value; every
  located root, against the root's type; every lane copy (its cell of the copy's type, holding a
  value, and the location it copies); the values work items hold (a value defined or stored, call
  arguments by the callee's parameter types, a value a drop destroys), the reference a place walk
  starts from, and the effects of a call being made or located against the callee's provider
  roots (`effectTypes`).
* Not yet checked (open): definedness (every value the def-before-use dataflow says is defined at
  the frame's point is `some`), that a frame's block is reached before any call that cannot
  return, the waiting item after every `Item.call`, and work only at a statement of the block.

The checked runner confirms `Machine.violation = none` on every step of the corpus, and of every
fixture's tests. The expression theorems above were proved against the earlier, fuel-indexed
invariant and ported: `EnvTyped`/`EnvTypedAt`/`Typed` now read the store typing, and
`evalExpr_getEnumTag` takes `CellsTyped` (cells hold values of their types, `cellViolation`'s
check as a `Prop`).

**Open.**

| Area | Open, and what blocks it |
| --- | --- |
| Composable expression preservation (review 5 C4) | `evalExpr_typed` concludes typing at an existential fuel and drops `fr' = fr ∧ st' = st`. Under `TypeDepth` (a depth strictly decreasing along `containedTys`) `hasType_typeFuel_of_depth` (`StmtPreservation/Depth.lean`) puts it at `typeFuel`, and `exprSound_of_typed` (`StmtPreservation/ExprDefine.lean`) composes it for `Define`, given `ExprKeeps` (`evalExpr` returns its frame, `evalExpr_frame` in `Progress/Terminator.lean`, and keeps the interpreter state: not proved). Open: `TypeDepth` from `checkTypeTable_acyclic` (no containment chain of length `types.size`; the depth function is not built), `IntWidths`/`EnumCounts` from `Program.check` |
| Expressions | `Const` (`checkConst` now checks aggregate constants' shapes and parts' types and the unit constant's result type; what is left is the proof that a checked constant's `constValue` is typed), `ScalarCast` (`castValue`), `CodeRegionRef` (the checker allows any capability-free result type, the value is `.item`; C2.4) |
| Checker gaps (review 5 C2) | call effect arguments' place types against the callee's provider roots; `boundaryCompatible` strips nested capabilities; `.deref` of a pointer whose pointee has no layout in its space; entry-lane codec function ids unchecked |
| Invariant gaps (review 5 C3) | `itemValues` drops a drop's value once `dropParts` becomes `dropPart`/`destroy`, and omits `.got _ (.write v)`; `itemRefs` omits the `r` of `.got r _`; the definedness clause above |
| Session nesting | (Done: `frameViolation`, `Frame.ofProgram` and `frameCopies` recurse structurally on the frame with `sessionsViolation`, `Frame.sessionsOfProgram`, `sessionsCopies`; no fuel.) |
| Checker vs program | `IntWidths` and `EnumCounts` are hypotheses; `MemWF` is decided by `memWF?` (`memWF?_sound`) and holds for every fixture (a test) and all 260 corpus programs, but `Program.check` does not include it |
| Codecs | Aggregates in storage and transient storage (products with coalesced lanes, arrays, enums) and their frame rule; `loadRef`/`storeRef` at an `entryLane` (a packed element goes through its codec's calls, which are machine steps, not a codec function) |

**Statements, work items, terminators, `step`** (on `integrate`, each against the current
definitions). "Typing" is the typing half of the invariant: `Frames.Typing` (`cellViolation` and
every frame's `frameViolation`, `FramePreservation/Cells.lean`) or `Machine.violation = none`
(the statement lemmas, which also keep the shape half). Composed theorems are marked.

| Case family | Proved (theorem) | Hypotheses besides `Program.check` and the invariant | Open, and what blocks it |
| --- | --- | --- | --- |
| **Composed: `step` at every covered terminator** | `Frames.step_atCoveredTerminator_typing` (`Compose.lean`): `prog.check = .ok ()`, `Machine.Invariant prog st m`, `AtCoveredTerminator m` (= `AtJump m ∨ AtReturnDefine m ∨ AtReturnSlide m ∨ AtYieldDefine m`), and `step` yields `.inl m'` in `st'`, then `Frames.Typing prog st' m'` | none | the shape half; `Return none` into a definition, `Return` to a work item (`deliver`); `Fail`/`Unreachable` and the outermost `Return` yield no machine (`execTerminator_fail`, `_unreachable`, `_return_outer`) |
| **Composed:** `step` at `Goto`/`Branch`/`MatchEnum` | `Frames.step_atJump_typing` (`Compose.lean`): `prog.check = .ok ()`, `Machine.Invariant prog st m`, `AtJump m` (the innermost frame has no work, no statement left, and its block ends in `Goto`, `Branch` or `MatchEnum`), and `step` yields `.inl m'` in `st'`, then `Frames.Typing prog st' m'` | none | the shape half for these steps (`execTerminator_{goto,branch,matchEnum}_shaped` in `Progress/Shape.lean` prove the progress branch's `Machine.Shaped`, not `frameShapeViolation`) |
| `jump`, `Goto`, `Branch`, `MatchEnum` | `Frames.jump_violation`, `execTerminator_goto`, `execTerminator_branch`, `execTerminator_matchEnum`; check facts `terminator_*_typed`, `check_terminator` (`FramePreservation/Check.lean`) | `SuccessorTyped` (discharged by the check facts) | — |
| `Return` | `Frames.execTerminator_return_outer`, `_define`, `_slide`, `_item` (`FramePreservation/Return.lean`). **Composed:** `Frames.step_atReturnDefine_typing` (`Compose.lean`): `prog.check = .ok ()`, `Machine.Invariant prog st m`, `AtReturnDefine m` (the innermost frame is at a `Return (some op)` terminator with no work or statement left, and its caller waits with `pending = define result`), and `step` yields `.inl m'` in `st'`, then `Frames.Typing prog st' m'`; `Frames.step_atReturnSlide_typing` (`AtReturnSlide m`: the caller waits with `pending = slide`); `hret` is discharged by the invariant's pending clause, `terminator_return_typed`, and `hasType_never` (no value is of type `never`) | `_define`: `hret`; `_item`: `DeliverKeeps` | `Return none` into a definition (the checker lets a projection return no value whatever its result), `deliver` |
| `Yield` | `Fe.Sem.execTerminator_yield_typed` (`YieldShape.lean`; the fuel-1023 hypothesis is gone with structural sessions, the suspended frame's shape is proved by `jump_shape`). **Composed:** `Frames.step_atYieldDefine_typing` (`Compose.lean`): `prog.check = .ok ()`, `Machine.Invariant prog st m`, `AtYieldDefine m` (the innermost frame is at `Yield op resume` with no work or statement left, its caller waits with `pending = define result`), and `step` yields `.inl m'` in `st'`, then `Frames.Typing prog st' m'`; `hty` is discharged as `Return`'s `hret`, the frame's shape by `shaped_of_invariant`, the flag updates in range by `check_dropFlags` (`checkDrops`) | none | — |
| `End` of a session | `Frames.statementWork_end_session` (`FramePreservation/Sessions.lean`) | none | — |
| `enter` | `Frames.enter_typed` (`FramePreservation/Enter.lean`): the callee frame typed and running its body, store extended | `ArgsTyped`, `EffectsTyped`, `InputRootsFresh` (from `check_inputRoots`), `LoadTyped host`, `EmptyValueTyped` | not yet bridged to the statement proofs' `EnterTyped` (`StmtPreservation/Calls.lean`), which also asks the callee's `frameShapeViolation true` and is stated from `argTypes`/`effectTypes`: needs `enter`'s shape and `argTypes ⇒ ArgsTyped` (input parameter indices unique) |
| `step` at a terminator | `Frames.step_at_terminator`, `typing_withFlags` (`FramePreservation/Step.lean`) | — | — |
| Statements | `statementWork_checkIndex`, `statementWork_end_none`, `statementWork_end_borrow`, `statementWork_drop`, `statementWork_define_expr`, `statementWork_define_call_body` (`StmtPreservation/`) | `ExprSound` (see C4 above), `EnterTyped`, `CallArgsChecked` (the checker's call rule, `typing_blocks`), `TypeDepth` | the `Load`, `Borrow`, `MakeView` and `Store` statements (which start the place walks proved as work items), `Define` of an intrinsic call |
| Work items | `stepWork_finish`, `_define`, `_release`, `_storeBacks_nil`, `_storeBacks_host`, `_dropParts_nil`, `_dropParts_cons`, `_dropPart_nil`, `_dropPart_value`, `_destroy_value`, `_invoke`, `_call_body`, `_waits`, `_walk_store_host`, `_walk_store_cell`, `_walk_load_cell`, `_walk_borrow_cell` (`StmtPreservation/`) | `_invoke`: `EnterTyped`, `hcallres` (the pending result's type is the callee's `funcResult` or `never`: the checker's call rule via `typing_blocks`); cell walks: `StorePlaceTy`; `WorkShape` where a non-call item is dropped | invariant clauses still to add (not in `Typing.lean`): `StorePlaceTy` (a walk item's type is its place type along the cell path, indices in range) and `WorkShape` (every waiting item comes right after a `.call`; the statements prover's failing state: innermost work `[release c, located …]` satisfies `Machine.violation`, and after `release` violates the shape check); store-backs into cells, walks through host and packed locations, `deliver`, `located`/`got`, destructor calls |
| Shape half | `shaped_of_invariant` (`Shaped.lean`): `Machine.Invariant` gives the progress branch's `Machine.Shaped`; `jump_shape` (`YieldShape.lean`) | — | preservation of `frameShapeViolation` by the terminator lemmas (the statement lemmas keep it) |

**No `malformed`.** The inventory of every `malformed` site, its class and what rules it out, is
the doc comment of `Fe/Sem/Theory/Progress.lean`; kernel-checked counterexamples are in
`Progress/Counterexamples.lean` (C20, `castValue`'s shared fuel, is fixed on `main` by `2d4589c`
and is now checked not to fail: `cast_not_malformed`). Proved: the dispatch `step_noMal`
(`Progress/Step.lean`: `step` does not fail `malformed` if the piece it runs does not), the pure
layers (`Progress/Pure.lean`), constants (`constValue_noMal`, `Progress/Const.lean`), eleven
`evalExpr` forms (`evalExpr_*_noMal`, `Progress/Expr.lean`), `define`, `Load`, `Borrow`,
`MakeView`, `Store`, `End` (`statementWork_*_noMal`, `Progress/Place.lean`), `Goto`, `Branch`,
`Fail`, `Return`, `MatchEnum` (`Progress/Terminator.lean`, `Enum.lean`), six work items
(`Progress/Work.lean`), and check facts `check_funcs`, `typing_blocks`, `checkTypeTable_acyclic`,
`check_parts` (`Progress/CheckFacts.lean`). Their structural hypothesis `Machine.Shaped` is
discharged by `shaped_of_invariant`. Open: the composed theorem; `toWord`/`ofWord`, the codecs,
`refStep` and walks, `deliver`, `enter`, calls and intrinsics, drops with parts; definedness at
use from the bounded dataflow (an invariant clause); the static checker gaps C5, C7 to C14, C16,
C19 of the inventory. The frontend obligations are excluded by design.

**Not ported.** Nothing: every module of the three branches builds on `integrate` against `main`
`3451bc9` (`Fe/Sem/Theory/Unported/` is not needed).

**Proof patterns that worked.**

* A run is taken apart with `runI_bind` (a successful `x >>= f` is a successful `x`, then `f`),
  `runI_pure`, `runI_liftHost_inv` (a host operation) and the failure lemmas
  (`runI_throw_ne`, `runI_throw_bind_ne`, `liftOp_error`), and put together with `runI_bind_ok`.
  Name every intermediate hypothesis apart: `obtain ⟨.., h⟩ := runI_bind .. h` shadows `h`.
* Unfold a definition one level with `unfold f at h` (or `conv => lhs; unfold f` to leave the
  other side), then `simp only [typeInfo, expectSome, hty, pure_bind, hk]` with the table lookup
  and the kind; destructure a `TypeInfo` (`obtain ⟨name, kind, ..⟩ := info`) when a match is on a
  structure pattern such as `hasType`'s.
* A typing rule is taken apart with `simp only [BodyCtx.expr, BodyCtx.valueTy,
  BodyCtx.operandTy, hinfo, hsrc, pure_bind]` (after `cases` on the operand's `ValueInfo`), then
  `checkThat_bind_ok` per check and `checkThat_ok` for the last.
* Codecs over aggregates go by induction on fuel, with the fields' stores through a generic
  `forM` lemma (`runI_forM_stores`) whose hypotheses are each part's store and that each part's
  result survives the later parts' stores; a predicate on host states (`Stored`, `KeepsOutside`)
  between the store and the load avoids reasoning about the load's intermediate states.
* Laws are stated on runs from valid states with bounded words, slots modulo `2 ^ 256`, and
  reads pure; lane arithmetic reduces modulo `2 ^ 256` with `Lane.get_mod`.

## Questions for the compiler

**(a) A halt during a halt's store-backs loses the copies after it.** `docs/language/accesses.md`
(lines 477–479) and `contract-storage.md` (39–40): a lane copy "is stored back … before the
execution halts successfully … while the access is open, wherever the halt happens". A minimal
program (`crates/lean-export/tests/fixtures/ir/review3.fe`, `Both`): a collection packs `u8`
elements with a codec whose `set` halts when it writes `0xee`; `set_halt(mut hs[0], mut small.a)`
writes `0xee` and `5` and halts. `halts.rs` `rewrite_block` (around 840–880) calls the halting
callee's unwinding variant because the caller holds both copies; on its halt record the caller
runs `flush` (673–700), whose statements call the plain `LaneCodec::set` (the flush's calls are
pushed after the rewrite and not rewritten again). That `set` halts, and so the execution halts
there: `small.a` is never stored back, against the documentation. (`hs[0]` is not either, which is
its codec's choice.) Should the flush's calls be the unwinding variants, so that each copy is
stored back or the halt within it recorded and the rest still flushed?

**(b) `executable_flow` and `check.rs` disagree on calls without a source.** The access
analysis cuts a block at its first call to a callee that cannot return
(`hir/src/analysis/semantic/access/check.rs` 290–300, `position` over every `Define` of a
`Call`), but `executable_flow` (`access/control.rs` 41–52) finds it with
`find_map(… => statement.source)`, so a call whose `NStatement::source` is `None` (a statement
the normalizer synthesizes, such as a call it inserts for an index or a method the source does not
spell) is skipped there and the search goes on to later calls. A body whose only
never-returning call has no source is then `may_return` in `semantic_may_return` while the drop
elaboration treats its later statements as dead. I have not built a program that reaches it;
the condition is a never-returning callee called only through a synthesized statement (for
example an `Index::index` that always reverts, if that call is synthesized without a source).

## Open items for later phases

1. Creation on the reference host (it needs the creation code of the contracts deployed, which
   only bytecode gives).
2. (Done: a structural repack forwards its source, an enum's included.)
3. A type's entry is resolved in the instance that first names it (its scope and assumptions);
   the type table has one entry per type, so a type that resolved differently in two instances
   would take the first's (not seen in the corpus). Memory layouts are `RuntimeMemoryLayout`'s.
