import Fe.Sem.Theory.Preservation
import Fe.IR.Check

/-!
# No `malformed`: the inventory, and the run framework

The progress half of the metatheory: for a program with `Program.check prog = .ok ()` and a
machine with `Machine.violation prog cells m = none`, `step prog host m` does not fail with
`SpecError.malformed`.  This file records, for every `malformed` the interpreter can raise, why
it cannot happen (or that it can), and gives the run framework (`NoMal`) the lemmas of
`Progress/*.lean` are stated in.

## Classes

* **(a)** ruled out statically by a named rule of `Program.check` (`Fe/IR/Check.lean`,
  `Fe/IR/Verify.lean`);
* **(b)** ruled out dynamically by `Machine.violation` (`Fe/Sem/Typing.lean`), the clause named;
* **(s)** ruled out by neither, but by a *structural* fact about machines that `run` builds
  (the frame runs a checked body of the program, its arrays have their body's sizes, its work
  items have the shapes `stepWork` makes): `Machine.violation` checks types only, so a
  machine that is well typed but not one `run` builds can reach these.  Section "The structural
  invariant" below states the predicate (`FrameWf`, `MachineWf`) that rules them out;
* **(c)** ruled out by neither as far as I can see: a finding (a checker gap, an invariant gap,
  or an interpreter assumption the IR does not state).  A concrete program or state is given;
* **(k)** unreachable by construction: the code before it in the same function, or the only
  callers, make the case impossible whatever the machine;
* **(d)** in the entry semantics (`Contract.lean`), outside `step`.

The generic raisers `expect`, `expectSome` and `zipExact` (`Monad.lean`) and the `expectSome`
wrappers `typeInfo` and `intTyOf` and `memLayout` (`Layout.lean`) are obligations at each of
their call sites; the table lists those call sites with the site that raises.

## The sites

### `Monad.lean`

| Line | Function | Message | Class | Why |
| --- | --- | --- | --- | --- |
| 53–68 | `malformed`, `expect`, `expectSome`, `zipExact` | generic | — | obligations at the call sites below |
| 86 | `readCell` | `expect (v.get path)` | (b)/(c) | `refHasType` (`.cell id path`, `cells[id]? = some (some x)`, `x.reach path = some (some _)`) gives `v.get path = .ok _` (`Value.get_of_reach`, `readCell_returns`); but `refHasType` also accepts `x.reach path = some none` (a path through a variant the cell's value is not now), and then `get` fails: **(c)**, see C2 |
| 87 | `readCell` | read of cell before it is initialized | (c) | `refHasType` accepts a reference to a cell holding `none` (a local slot before its first store), and nothing in the checker rules out a `Load` of a local slot before a `Store` to it: see C3 |
| 88 | `readCell` | no cell | (b) | `refHasType` (`.cell`): `cells[id]? = none` is `false`; for root cells, `frameViolation`'s `roots` clause (a root cell that does not exist is a violation) |
| 103 | `writeCell` | write into a part of an uninitialized cell | (c) | `Verify.mutation` with `allowInit` only *allows* a whole-slot store into an uninitialized local slot; a mutable local slot also passes `root.mutable`, and nothing rules out `Store r.f := x` before `r` is initialized: C3 |
| 104 | `writeCell` | no cell | (b) | as line 88 |
| 101 | `writeCell` | `expect (v.set path x)` | (b)/(c) | as line 86: `Value.set_of_reach`, `writeCell_noMal` for `reach = some (some _)`; C2 for `some none` |

### `Layout.lean`

| Line | Function | Message | Class | Why |
| --- | --- | --- | --- | --- |
| 38 | `typeInfo` | no type | (a) | every `TypeId` the interpreter looks up comes from the IR: `checkBody` (`checkTy` of value, root, place, constant, binding types), `checkTypeInfo` (the parts of each type), `Program.check` (intrinsic params, results, fields).  Types reached by `stepTy` are parts of checked types |
| 47 | `intTyOf` | no integer type | (b) | used in `binaryValue`/`unaryValue`/intrinsics on `.int` operands: an operand of type `ty` that is `.int` has `kind = .int` by `hasType`, so `intTy? prog ty = some _` (`intTy?_of_hasType_int`); the intrinsic sites (`param0`) need the declared parameter to be an integer: C9 |
| 66 | `stepTy` | step of a type that has no such part | (a) | `Verify.BodyCtx.stepTy` accepts `.field` only on products, `.variantField` only on enums, `.index` only on arrays; the Layout `stepTy` agrees case by case.  `checkDrops` checks drop part paths with the same `pathTy` |
| 58–63 | `stepTy` | `expectSome` field / variant / variant field | (a) | `Verify.BodyCtx.stepTy` checks `fields[i]?`, `variants[v]? >>= (·.fields[i]?)` |
| 115, 120 | `stateRead`, `stateWrite` | slot of a non-state space | (k)/(c) | `loadState`/`storeState`/`Clear` call them only under `.storage | .transient`; `laneWord` calls `stateRead` with the space of a collection an `Entry` reached (`deliver .located`: `entry.space.getD space`, `space` the collection's host space), which may be memory: C8 |
| 126 | `bytesRead` | bytes of a state space | (k) | `loadBytes` is called (from `loadRef`) only for spaces other than storage/transient; `loadEnumTag` likewise |
| 161…435 | `packedScalar`, `loadState`, `storeState`, `loadBytes`, `storeBytes` | type nesting (fuel 0) | (a) | the fuel is `types.size + 1` and each recursion goes to a part type; `checkTypeTable` rejects a type table with a type at depth `types.size` (no type contains itself).  A lemma "acyclic table ⇒ part depth < `types.size`" is needed once for all fuelled recursions (open) |
| 248, 253, 276, … | `expectSome "storage layout …"`, `"storage placements …"`, `memLayout`, `"variant offsets"`, `zipExact tys placements`, `zipExact tys offsets` | layout data of a type | (c) | the checker checks nothing of `TypeInfo.storage` and `TypeInfo.memory`: that a type a storage place reaches has a storage layout (slots, placements, one per field) or one in memory has a memory layout with one offset per field and per variant: C7 |
| 280, 333, 426 | `zipExact info.name tys xs` (`storeState`, `storeBytes`) | parts of a value | (b) | a value of a product (enum) type has as many parts as the type (`hasType`) |
| 466 | `storeRef` | store into calldata or code | (c) | `Verify.mutation` accepts any `.deref` (`pure true`), so a `Store` through a pointer whose type is `*calldata T` or `*code T` passes the checker: C6 |
| 472 | `Value.tag` | tag of no enum value | (b) | callers apply it to a value of an enum type (`enumTag`: `Verify.expr .getEnumTag`/`.isEnumVariant` and `terminator .matchEnum` require `capTarget` of the operand's type to be an enum; drops: the part of a typed value of enum type), which `hasType` makes a `.variant` |
| 479 | `loadEnumTag` | tag of no enum type | (a) | as line 472: the type is an enum (or the part type of a drop of enum kind, `destroy`) |

### `Machine.lean`

| Line | Function | Message | Class | Why |
| --- | --- | --- | --- | --- |
| 196 | `Frame.value` | used before it is defined | (s) | `checkDefinedBeforeUse` (`Check.lean`) checks every use is defined on every path; the dynamic counterpart, that every value defined at the frame's point (by the dataflow) is `some` in `fr.env`, is not in `Machine.violation`; the lemmas take it as `Defined fr v` for each use (`Progress/Expr.lean`), as no fact can be derived from `checkDefinedBeforeUse` (C1).  A machine invariant "every value the dataflow defines at the frame's point is `some`" is open (WorkWf below) |
| 197 | `Frame.value` | no value | (a)+(s) | `checkBody` (`value o.value` for every operand, place base and index) and `fr.env.size = fr.body.values.size` (`FrameWf.envSize`) |
| 200 | `Frame.valueTy` | no value | (a)+(s) | `checkBody`, and `fr.body` is the checked body of `prog.funcs[fr.func]` (`FrameWf.body`) |
| 212 | `Frame.define` | a value the body does not have | (a)+(s) | `checkBody` (`value result`, `value p` for block parameters) and `FrameWf.envSize` |
| 216 | `Frame.setRoot` | no root | (s) | the root exists in the body (`placeBase` looked it up first) and `fr.roots.size = fr.body.roots.size` (`FrameWf.rootsSize`) |
| 226 | `Frame.applyFlags` | no drop flag | (a)+(s) | `checkDrops` (`flag update.flag` against `drops.flags.size`) and `fr.flags.size = drops.flags.size` (`FrameWf.flagsSize`; `enter` makes it so, `Array.set` keeps it) |
| 232 | `Frame.next` | no statement to finish | (s) | `next` runs only while the frame is at a statement (`stepWork .define/.finish`, `statementWork`): `AtStatement` (`Progress/Work.lean`; open as an invariant: work nonempty ⇒ `fr.stmt` is a statement of `fr.block`) |
| 249, 254 | `emptyValue` | type nesting | (a) | `checkTypeTable` (fuel lemma, open) |
| 270 | `projectValue` | no field | (a)+(b) | `Verify.stepTy .field` checks `i < fields.size` of the product type; `hasType` makes a value of it `.agg` with as many parts |
| 272 | `projectValue` | no field of variant | (a)+(b) | as 270, given the variant matches |
| 273 | `projectValue` | a value of another variant projected as `variant` | (c) | nothing checks statically that a `ProjectValue` through `VariantField v i` happens only on a value that is variant `v`, and the invariant cannot know it: C2 |
| 276 | `projectValue` | no element | (a)+(b)/(c) | a constant index: `Verify.stepTy .index (.const i)` checks `i < len`, `hasType` gives `xs.size = len`.  A value index: nothing checks it against the length (a `CheckIndex` before it is the compiler's habit, not a checked rule): C4 |
| 278 | `projectValue` | step of a value of no matching shape | (a)+(b) | the step matches the type (`Verify.stepTy`), the value its type (`hasType`): `.field` on `.agg`, `.variantField` on `.variant`, `.index` on `.agg` |
| 284–285, 291–292 | `projectValue.indexValue`, `indexNat` | negative index; index of no integer | (a)+(b)+(s) | `Verify.stepTy .index (.value v)` (and `.checkIndex`, which is checked by the same `stepTy`) requires `v`'s type to be `usize` (unsigned); `hasType` makes the value `.int n` with `0 ≤ n` (`indexNat_returns`) |
| 332 | `refStep` | variant of no enum | (k) | `stepTy prog ty (.variantField ..)` succeeded just before, which requires `.enum` |
| 327, 329, 333, 335, 339, 346, 349, 353 | `refStep` | storage placements, field, variant, storage layout, memory layout, offsets | (a)/(c) | `variants[v]?` is (a) (`stepTy` first); the rest is layout data: C7 |
| 341, 361 | `refStep` | an entry step outside `walkPlace` | (k) | `refStep` is called only from `walkPlain`, which stops at an `.entry` step |
| 381 | `placeBase` | `expectSome` no root | (a)+(s) | `checkBody` (`root r` of each place base), `FrameWf.body` |
| 389 | `placeBase` | root names no location | (s) | `enter` makes every root but temporaries and capability representations `some`, and `define` resets only those: `FrameWf.rootsSome` |
| 393 | `placeBase` | no root | (s) | `FrameWf.rootsSize` |
| 398 | `placeBase` | capability target of no access | (a) | `Verify.baseTy .capabilityTarget` requires the carrier's type to be a capability, so `selectAccess` returns at once with that type |
| 399 | `placeBase` | access that is no reference | (b)+(s) | the carrier is defined (`Defined`) and of a capability type, so `.ref` (`hasType`, `own` clause) |
| 402 | `placeBase` | deref of no pointer | (b)+(s) | `Verify.baseTy .deref` requires a pointer type; the value is `.ptr` by `hasType` |
| 404 | `placeBase` | deref of a value of no pointer type | (a) | as 402 |
| 437 | `frameCopies` | sessions nested too deep | (b) | `heldCopies` passes `frames.length + 1024 ≥ 1024`; `Machine.violation` runs `frameViolation` with fuel 1024 on every frame, which is `some "sessions nested too deep"` for a deeper nesting.  (Preservation must then show nesting stays below 1024, which it does not in general: recursion through projections nests a session per level.  A finding for the preservation provers, not for this half) |
| 458 | `peelScalar` | type nesting | (a) | `checkTypeTable` (fuel lemma, open) |
| 470 | `toWord` | word of a value that is no scalar | (c) | the value is of a builtin's declared parameter type; nothing checks that the intrinsic declarations of the builtins (`IntrinsicKind.builtin`) take scalars where `intrinsic` takes words: C9 |
| 485, 487 | `ofWord` | type nesting; word as a non-scalar | (a); (c) | the result type of a builtin that returns a word: C9 |
| 508, 512 | `castValue` | type nesting | (c) | the fuel `types.size + 1` covers one chain of one-field products, but a cast peels the source's chain and then wraps the target's: C20 (proved reachable) |
| 518 | `zeroValue` | type nesting | (a) | `checkTypeTable_acyclic` (applying it: open) |
| 531, 533 | `zeroValue` | enum of no variants; zero of a capability/never/… | (c) | `zeroValue` runs for `Clear`'s parameter type and for immutable contract fields; nothing checks those types have a zero (no capability, no empty enum): C10 |
| 546–547 | `hexBytes` | no hex; odd length | (a) | `checkConst .bytes` (`checkWellFormed`): even length, lower-case hex digits |
| 573 | `constValue` | constant out of range | (a) | `checkConst .int` (its `fits` is `IntTy.fits`) |
| 578 | `constValue` | string constant out of range | (a) | `checkConst .int` for `String<N>` |
| 579 | `constValue` | integer constant of no integer type | (a) | `checkConst .int` |
| 586 | `constValue` | string constant longer than a word | (a) | `checkConst .bytes` (`len ≤ 32`) |
| 589, 591 | `constValue` | byte array constant of another element or length | (a) | `checkConst .bytes` (`elem` is `u8`, `n == len`) |
| 667 | `intrinsic` | arguments of another count | (a)/(c) | statements: `checkBody` (`prog.arity callee == args.size`); codec and locate calls: `checkWellFormed` arities; a destructor (`Item.call drop #[v]`): nothing checks a `dropImpl` takes one argument: C5 |
| 672–673, 783, 809 | `intrinsic` `word i` | `expectSome` parameter / argument `i` | (c) | a builtin's declaration must have the parameters `intrinsic` reads (`word 2` of `Mcopy` …): C9 |
| 692 | `intrinsic` | contract metadata of an unnamed contract | (c) | nothing checks `contractMetadata _ (some _)`: C11 |
| 752, 756, 759, 762, 788, 790, 850, 853, 854 | `intrinsic` | swap/bits/keccak/sha256 of a value of another shape | (b)+(c) | the arguments are of the declared parameter types (`Verify.expr .call`: `callArgCompatible`; `hasType`); the declarations' types are C9 |
| 746, 748, 752, … | `expectSome "argument" args[0]?` | (c) | C9 (declared arity) |
| 795 | `intrinsic` | `needs_drop` without a type argument | (c) | C9 |
| 801 | `intrinsic` | a successful halt outside its statement | (c) | `statementWork` handles `ReturnData`/`ReturnWord`/`Stop`/`SelfDestruct` called by a statement; `intrinsic` sees them only from an `Item.call` (an entry's `locate`, a codec's `get`/`set`, a destructor), which nothing keeps from being those builtins: C5 |
| 827 | `intrinsic` | clear of no access | (c) | `callArgCompatible` lets a *value* of the target be passed for a capability parameter (`_, some (.capability _ et) => actual == et`), which `materialize` turns into a reference for a body but not for an intrinsic; `Clear` then sees no `.ref`: C12 |
| 838 | `intrinsic` | clear of a place in calldata/code | (c) | as 466: C6 |
| 868 | `evalExpr` | a place expression as a value | (k) | `statementWork` matches `.load`/`.borrow`/`.makeView` before `.define result expr` |
| 889 | `evalExpr` | pointer cast of another shape | (a)+(b) | `Verify.expr .pointerCast`: the operand is a pointer or an integer as the target needs; `hasType` |
| 895 | `evalExpr` | array repeat of no array | (a) | `Verify.expr .arrayRepeat` (`kindOf ty = .array`) |
| 910 | `evalExpr` | code region of an unnamed root | (c) | C11 |
| 915 | `evalExpr` | a call as an expression | (k) | `statementWork` matches `.call` first |
| 936 | `enter` | no function | (a) | `checkFunc` of callees, codecs, locates, drop impls |
| 937 | `enter` | no body | (k) | `stepWork .call` enters only `.body ..`; `.invoke` items are made only for `.body` callees (`statementWork`) |
| 939 | `enter` | arguments of another count | (a)/(c) | as 667 |
| 941 | `enter` | no effect argument for provider | (c) | `Verify.expr .call` checks the effect arguments against `body.requirements` (`binding`), but `enter` looks up each `.provider` root's (and each `.effect` input's) `binding.provider` among them; nothing ties a body's provider roots and inputs to its `requirements`, and an `Item.call` (codec, locate, destructor) passes no effects at all: C13 |
| 968, 971 | `enter` | input root; argument | (a) | `checkBody` (`root r` of inputs; `i < paramCount = args.size`) |
| 979 | `enter` | session copy of no view | (c) | nothing checks that an input with `sessionCopy` targets a value of capability type: C14 |
| 986 | `enter` | input root with no cell | (a)+(k) | `checkWellFormed`: an input root is a local slot or parameter place, which `enter` makes cells for just before |
| 992 | `jump` | no block | (a) | `checkBody` (`successor`: `block s.block`) |
| 994 | `jump` | arguments of another count | (a) | `checkBody` (`successor`), `Verify.successor` |
| 1016 | `afterDropRead` | destructor's argument read as a tag | (k) | every `.call` read is given `.inr` (`afterPlace .dropRead`, `deliver .got .dropRead`, `readForDrop .value`) |
| 1020, 1021 | `afterDropRead` | variant fields of no enum; no variant | (k)+(b) | `.fields` reads are made by `destroy` only for an enum type; the tag is `< variants.size` (`loadEnumTag` checks it; `Value.tag` of a typed value) |
| 1040, 1058 | `laneWord`, `wholeElement` | no packed element | (k)+(s) | called on a `.entryLane` matched just before, or on the `r` of an `Item.got r _`, which `afterPlace`/`effectLocated` make only for `.entryLane`: the work-shape invariant (open: `WorkWf` below) |
| 1110 | `holdBorrow` | a borrow opened while one of the same value is open | (c) | nothing checks that a body ends (`End`) a `mut` borrow before the borrow statement runs again (a loop): the access checker's rule is not in `Program.check`: C15 |
| 1155–1156 | `deliver .located` | a location of no slot and offset | (c) | the value a `locate` returns: nothing checks `locate`'s result type is a pair of integers: C16 |
| 1163 | `deliver .got` | element of no packed element | (s) | the work-shape invariant (open: `WorkWf` below) |
| 1165, 1177, 1179 | `deliver .got` | `expect (v.get path)`, `expect (v.set path x)` | (c) | `v` is what the codec's `get` returns; nothing checks `get`'s result type is the entry type, so `path` (checked against the entry type) may not fit it: C16 |
| 1183 | `deliver .setWord` | `set` returned no word | (c) | C16 (`set`'s result type) |
| 1187 | `deliver` | an item that waits for no call | (s) | the work-shape invariant (open: `WorkWf` below): the item after a `.call` (and the head of the work of a frame with `pending = .item`) is one of `.located`, `.got`, `.setWord`, `.dropped` |
| 1198 | `stepWork .walk` | no entry location | (a) | `Verify.stepTy .entry` finds the entry of the same `collection` type (the walked type agrees with `pathTy`) |
| 1200 | `stepWork .walk` | entry of a collection outside contract state | (c) | nothing checks the place of an `Entry` step lies in a host space; a collection in a local (cell) reaches this: C8 |
| 1208 | `stepWork .call` | no function | (a) | as 936 |
| 1216 | `stepWork .call` | a call whose result nothing waits for | (s) | the work-shape invariant (open: `WorkWf` below) (every `.call` item is followed by the item that waits for it) |
| 1233 | `stepWork .dropParts` | no drop flag | (a)+(s) | `checkDrops` (`part.flags.forM flag`), `FrameWf.flagsSize` |
| 1239, 1242 | `partTy` | stepTy | (a) | `checkDrops` (`pathTy` of each part) |
| 1271 | `stepWork .destroy` | drop of a type with no fields | (c) | `destroy` reaches its last case for a type with `dropGlue` (or `fieldWise`) that is no enum, array or product: nothing checks the type table's `dropGlue`: C10 |
| 1289 | `stepWork` | a work item that waits for a call no call made | (s) | the work-shape invariant (open: `WorkWf` below) |
| 1300 | `statementWork` | no function | (a) | `checkBody` (`checkFunc` of callees) |
| 1325 | `statementWork` | intrinsic | (k) | `f.kind` was matched as `.intrinsic (.builtin name) ..` |
| 1365 | `statementWork .checkIndex` | index check of no array | (a) | `Verify.typing .checkIndex` (`stepTy array (.index index)`) |
| 1369, 1370 | `statementWork .drop` | no drop elaboration | (a)+(s) | `checkExecutable`: every `Drop` of a reached block before a diverging call has elaboration.  Dynamic: the frame is at a reached block (open: the frame is at a block `reachedBlocks` marks), not after a diverging call (a callee whose `mayReturn` is false does not return: for an intrinsic, `mayReturn` is taken as given) |
| 1400 | `execTerminator .branch` | branch on no bool | (a)+(b)+(s) | `Verify.terminator .branch` (`isBool`), `hasType`, `Defined` |
| 1404 | `execTerminator .matchEnum` | no case for the variant | (c) | `checkWellFormed` deliberately allows a match without a default that lists only some variants (`verify.rs` 566–594), so a checked program can reach it: C17 |
| 1409 | `execTerminator .unreachable` | reached `unreachable` | (c) | nothing checks an `Unreachable` terminator is unreachable: C18 |
| 1416 | `execTerminator .yield` | yield of the outermost frame | (c)/(d) | `checkWellFormed` puts `Yield` only in projections; the outermost frame runs an arm, `init`, or an entry helper (decode, `return_value`), and nothing checks those are not projections: C19 |
| 1419 | `execTerminator .yield` | a yield to a frame that made no call | (s)/(c) | the caller of a projection waits with `pending = .define` if the projection was called by a statement (`.invoke`); a projection called by an `Item.call` (codec, locate, destructor) has a caller with `pending = .item`: C19 |
| 1421 | `execTerminator .yield` | a session opened while one is open | (c) | C15 (a projection call in a loop without `End`) |
| 1429 | `execTerminator .return` | return with an access open | (c) | C15 (no checked rule that every access ends before `Return`) |
| 1436 | `execTerminator .return` | return to a frame that made no call | (s) | `MachineWf.callers`: every frame but the innermost has `pending = some _` |
| 1449 | `execTerminator .return` | return to a work item that is not there | (s) | the work-shape invariant (open: `WorkWf` below) (a caller with `pending = .item` has the waiting item at the head of its work) |
| 1454 | `step` | a machine with no frame | (s) | `MachineWf`: `m.frames ≠ []`.  Counterexample to the theorem as stated: `⟨[]⟩` has `Machine.violation = none` and steps to `malformed "a machine with no frame"` |
| 1456 | `step` | no block | (s) | `FrameWf.body` and `FrameWf.block` (`fr.block < fr.body.blocks.size`; `enter` starts at `body.entry`, `checkBody` checks it, `jump` goes to checked successors) |

### `Contract.lean` (class (d): outside `step`)

| Line | Function | Message | Why |
| --- | --- | --- | --- |
| 36 | `rootObject` | `expectSome` root provider | not checked: `Program.check` checks `rootProvider`'s type only if it is there |
| 49 | `entryEffects` | entry effect from a uses parameter | (a): `Program.check`'s `entryEffects` throws on `.usesParam` |
| 59 | `armEntry` | decoded message is no struct | not checked: the decode function's result type |
| 60 | `armEntry` | `expectSome` field | (a) only if the decoder's result is of `argsTy` (checked: `argFields` within `productFields argsTy`), which is not checked |
| 66 | `armEntry` | `return_value` returned | not checked: that `returnValue` cannot return (its `mayReturn`) |
| 114, 116 | `initEntry` | decoded arguments are no tuple; field | as 59, 60 |
| 107, 120 | `initEntry` | `expectSome` contract field, entry effect | (a): `entryEffects` checks `f < c.fields.size` |
| — | `callFunc` → `enter` | as `enter` | the plan check gives `init`/arms are bodies of their owner, arities match (`prog.arity` against `argFields.size`), the fields exist; not that their provider roots match `effects` (C13) or that they are not projections (C19) |

## Findings (class (c))

**Status on `main` (`f61c6d0`):** C1 fixed (`abc28e0`, bounded dataflow with a fixed-point
check); C2, C3, C4, C15, C17, C18 are no longer `malformed` but `SpecError.obligation`
(`c181512`); C6 rejected by the checker (`f61c6d0`); the structural (s) items of the machine
(a frame, callers waiting, frame sizes, root locations, waiting items, `got` references) are
checked by `Machine.violation` (`2b18b17`); C20 found after the inventory, open.

Concrete checked programs and well-typed machines reaching C2, C3, C17, C18 and the empty
machine are proved in `Fe/Sem/Theory/Progress/Counterexamples.lean`.

* **C1. `checkDefinedBeforeUse` is opaque to proofs.**  Its `while` loop elaborates to
  `Lean.Loop.forIn`, that is `repeatM`, whose implementation is `partial`: the kernel cannot
  unfold it (`decide +kernel` gets stuck there, see `Progress/Counterexamples.lean`), and no
  lemma can derive anything from `checkDefinedBeforeUse … = .ok ()`.  So `Program.check prog =
  .ok ()` gives *no* provable fact about definedness, which the `Frame.value` obligation (the most
  frequent site) needs.  Requested change: iterate with a bound (`for _ in [0:body.blocks.size +
  2] do`, as `reachedBlocks` does), and after the loop check that `ins` is a fixed point (for each
  block with `ins[b] = some start` and each successor, `ins[succ] = some next` with every value
  of `next` in `start ++ params ++ defined`), so that the "check ⇒ fact" lemma follows by
  unfolding without proving convergence.  (Round-robin iteration of this intersection problem
  does converge within the bound, so the change rejects no program the current check accepts.)
* **C2. Variant fields read through another variant.**  `ProjectValue v [VariantField 1 0]` on
  `v := EnumMake E 0 []` (or a `Load` of a place `r.(1).0` of a cell holding variant 0) passes
  `Program.check` (`Verify.stepTy .variantField` checks only that the variant has the field) and
  reaches `projectValue`'s "a value of variant 0 projected as variant 1" (or `readCell`'s
  `expect (v.get path)`).  `refHasType` deliberately types such a reference (`reach = some none`).
  The compiler only projects a variant's fields after matching it; neither the checker nor the
  invariant states it.  Options: make it `unsupported`/a Fe trap as MIR's behaviour dictates
  (MIR reads the payload bytes whatever the tag), or a path-sensitive "variant facts" invariant.
* **C3. Locals read or partly written before they are initialized.**  A body
  `r : local; v0 := Load r` passes `Program.check` (definite initialization of roots is not
  checked) and reaches `readCell`'s "read of cell before it is initialized"; `Store r.0 := x`
  before any whole store reaches `writeCell`'s "write into a part of cell … before it is
  initialized".  Needs a definite-initialization check of local slots in `Program.check` (and an
  invariant that a `.cell id path` reference the frame can still use reaches an initialized
  cell; `refHasType` accepts `cells[id] = some none`).
* **C4. Dynamic indices out of range.**  `ProjectValue a [Index v]` with `v ≥ len` reaches
  `projectValue`'s `expectSome "no element"`; a `Load`/`Store` of a cell place `a[v]` reaches
  `readCell`/`writeCell` `expect` ("no part").  `Program.check` does not require a `CheckIndex`
  of the same index and array type to dominate the use.  (Host places compute an address and do
  not fail.)
* **C5. Functions an `Item.call` calls.**  A type's `dropImpl` is checked to exist only
  (`checkTypeInfo`); `enter` then needs it to be a body of one parameter (or an intrinsic of one,
  `intrinsic` line 667), and an intrinsic `locate`/`get`/`set`/destructor that is a halting
  builtin reaches line 801.
* **C6. Stores into calldata or code.**  `Verify.mutation` accepts every `.deref` place; a
  `Store` through a `*calldata T` pointer (or `Clear` of one) reaches `storeRef`'s "store into
  calldata".
* **C7. Layout data.**  `TypeInfo.storage` (`slots`, `fields` placements, one per field) and
  `TypeInfo.memory` (`size`, product offsets one per field, enum offsets one per variant and
  field) are not checked; the storage/memory codecs and `refStep` assume them for every type a
  host place reaches.
* **C8. `Entry` outside contract state.**  A place whose `Entry` step applies to a collection in a
  cell (a local) reaches "an entry of a collection outside contract state"; one in memory with a
  codec reaches `stateRead`'s "slot of memory".
* **C9. Builtin declarations.**  `intrinsic` reads fixed parameter positions (`word 0..3`),
  `tyArgs[0]` for `NeedsDrop`, and expects scalar parameters and results; `Program.check` checks
  only that the declared types exist.
* **C10. Type-table consistency.**  `zeroValue` of a type with no zero (capability, empty enum),
  `destroy` of a scalar type with `dropGlue`.
* **C11. Unnamed contract roots.**  `contractMetadata _ none` and `codeRegionOffset/Len
  (.resolved (.manualContractRoot none))` pass the checker.
* **C12. A value passed for a builtin's access parameter.**  `callArgCompatible` accepts a value
  of the target for a capability parameter; `materialize` makes a cell for a body's parameter
  but `intrinsic` does not, and `Clear` then fails "clear of no access".
* **C13. Effects of the callee.**  `enter` looks up each `.provider` root with source
  `.usesParam`/`.contractField`, and each `.effect` input, by `binding.provider` among the
  effects the call passes (by `EffectArg.bindingIdx`); `Verify.expr .call` checks the effect
  arguments against `body.requirements` only.  No rule relates the two, and an `Item.call`
  passes no effects.
* **C14. Session copies.**  An input with `sessionCopy = true` whose target is not of a
  capability type reaches "session copy of no view".
* **C15. Accesses ended before they are reopened or the body returns.**  No rule of
  `Program.check` corresponds to the access checker's "`End` after the last use on every path":
  a loop around a `mut` borrow of a packed lane without `End` reaches `holdBorrow`'s "opened
  while one is open"; a projection call in such a loop reaches the yield's "session … opened
  while one is open"; a `Return` with a borrow or session open reaches "returns with an access
  still open".
* **C16. Codec and locate signatures.**  `checkWellFormed` checks the arities of `locate`, `get`
  and `set`, not their types: `locate` must return two integers, `get` an element of the entry
  type, `set` an integer.
* **C17. Matches that leave out variants.**  `checkWellFormed` (documented there) allows a
  `MatchEnum` without a default that lists only some variants; a checked program reaches "no case
  for variant".  Either check exhaustiveness or make the missing case `unreachable`-like.
* **C18. `Unreachable` terminators.**  Reached in a checked program whose entry block ends in
  `Unreachable`.  This is the compiler's obligation; it is a Fe trap in MIR (`invalid`)?  If so,
  the semantics could make it a Fe exit rather than `malformed`.
* **C20. `castValue`'s fuel.**  `ScalarCast` of `N4(N3(N2(N1(u8))))` to itself, in a table of
  six types, takes eight fuelled layers against fuel seven and fails `malformed "type nesting"`
  (`Counterexamples.cast_malformed`, from a machine satisfying `Machine.Invariant`).  An
  interpreter bug: give the cast fuel for both chains, or peel and wrap in separate passes.
* **C19. Projections where the semantics wants a plain body.**  Nothing checks that recv arms,
  `init`, entry helpers, codecs, locates and destructors are not projections (`.body _ true ..`):
  a yield there reaches "a yield of the outermost frame" or "a yield to a frame that made no
  call".

## Against the redesigned invariant (store typing, announced 2026-11-23)

`main` is replacing `Machine.violation` with a store typing: each cell has a declared type,
`hasType` is structural (no fuel), references are typed along their path against the declared
type, a cell holds nothing or a value of its type, every root is checked, effect arguments are
typed, frames are tied to `prog.funcs[fr.func]`, and host and entry-lane references are typed.
Here is what each class (b) entry and each structural gap becomes under it:

* (b) "no cell" (`readCell`/`writeCell`), "access that is no reference", "deref of no pointer",
  `Value.tag`, `intTyOf` on an integer operand, `zipExact` of a typed value, the store-back's
  `readCell`: covered by the typing of values, references and cells.
* `Frame.valueTy`, `define`, `jump`, `stepTy`, `placeBase` lookups: covered by "frames tied to the
  program", which makes the body's checks (`check_funcs`) apply.
* Still not covered (sent to the owner): definedness of SSA values (with C1); the work-item shape
  (`WorkWf`); `MachineWf` (a frame, callers waiting); the frame's array sizes, `rootsSome`,
  being at a reached block; the bound on session nesting (today it comes only from
  `frameViolation`'s fuel 1024).  Not coverable by any invariant (path-sensitive or dynamic):
  C2, C3, C4, C15, C17, C18.  Checker gaps: C5–C14, C16, C19, and the acyclic-depth lemma.

## What is proved (`Fe/Sem/Theory/Progress/*.lean`)

Every lemma concludes `NoMal x st r s` (the run of `x` from `st`, `r`, `s` is not
`.error (.malformed _)`) or `Returns` (the run succeeds with a given result), from checker facts,
typing facts and the structural invariant.

* Framework (`Progress.lean`): `NoMal.bind`, `NoMal.bind_returns`, `NoMal.of_returns`,
  `NoMal.pure`, `NoMal.unsupported`, `NoMal.liftHost`, `not_noMal_malformed`, `runI_bind_eq`.
* Check facts (`CheckFacts.lean`): `check_funcs` (every body passes `checkBody`,
  `checkDefinedBeforeUse`, `checkExecutable`, `typing`, `checkWellFormed`; the type table passes
  `checkTypeTable`), `typing_blocks` (each `define`'s `BodyCtx.expr` and each block's
  `BodyCtx.terminator` is `.ok ()`), `forIn_array_ok`, `Except.bind_ok`.
* Pure helpers (`Pure.lean`): `Frame.value_returns`, `Frame.valueTy_returns`, `typeInfo_returns`,
  `intTyOf_returns`, `intTy?_of_hasType_int`, `Value.get_of_reach`, `Value.set_of_reach`,
  `readCell_returns`, `writeCell_noMal`, `indexNat_returns`, `projectValue_noMal` (under
  `StepFits`), `binaryValue_noMal`, `unaryValue_noMal`, `liftOp_noMal`.
* Expressions (`Expr.lean`, `Project.lean`, `Enum.lean`): `Forward`, `StructuralRepack`,
  `CodeRegionRef`, `CodeRegionOffset/Len` (named root), `AggregateMake`, `EnumMake`,
  `ArrayRepeat`, `Unary`, `Binary`, `PointerCast`, `ProjectValue` along fields and constant
  indices (`projectValue_path_noMal`), `GetEnumTag`/`IsEnumVariant` (`enumTag_noMal`,
  `loadEnumTag_noMal` under `TagReadable`).
* Frames and terminators (`Terminator.lean`): `Frame.define_returns`, `Frame.applyFlags_returns`,
  `Frame.next_noMal`, `jump_noMal`, `Goto`, `Branch`, `Fail`, `Return` (no access open, the caller
  waiting on a statement's call), `MatchEnum` of an enum value with a case for its variant;
  `evalExpr_frame` (`evalExpr` returns the frame it is given), `statementWork_define_noMal` (a
  `define` of an evaluated expression).
* Places and statements (`Place.lean`): `placeBase` of a root, a capability target and a deref;
  `Load`, `Borrow`, `MakeView`, `Store`, `End`.
* Work items (`Work.lean`): `define`, `finish`, `storeBacks []`, `release`, `dropParts _ _ []`,
  `dropPart` with no checks, the outermost `unwind`.
* `step` (`Step.lean`): `step_noMal`, the dispatch: a machine with a frame at a block of its body
  does not fail `malformed` if the item, statement or terminator it does does not.
* Counterexamples (`Counterexamples.lean`): checked programs reaching C2, C3, C17, C18, from
  machines that satisfy the store-typing `Machine.Invariant` (`c2_invariant` …); the empty
  machine (now a violation, `2b18b17`).
* Constants (`Const.lean`): `constValue_noMal` (a constant `checkConst` accepts), `hexBytes_returns`,
  `dynStringLiteral_noMal`.
* The type table (`CheckFacts.lean`, `Fuel.lean`): `checkTypeTable_acyclic` (no chain of
  `types.size` containments from a type of the table), `check_parts` (the parts of every type are
  in the table), `peelScalar_check_noMal` (in a checked program `peelScalar` has fuel enough);
  `castValue` does not (C20).
* Shape (`Shape.lean`): `Machine.Shaped` (FrameWf for every frame and suspended frame, a frame,
  callers waiting) and its preservation by `Frame.define`, `setRoot`, `applyFlags`, `next`,
  `jump`, `placeBase`, `readForDrop`; by replacing, pushing and popping frames; and by the steps
  `Goto`, `Branch`, `MatchEnum`, `Return` (to a statement's call or a slide), `Yield`, a
  `define` of an evaluated expression, `Load`/`Borrow`/`MakeView`/`Store`, `End`, and the items
  `finish`, `define`, `storeBacks`, `release`, `dropParts`, `dropPart`.  Since `2b18b17`
  `Machine.violation` checks the same shape (`frameShapeViolation`); `Shaped` states it as a
  Prop the lemmas use.

**Open** (not proved): `ScalarCast` (false: C20), `toWord`/`ofWord` (C9 for their non-scalar
cases), and the codecs, `zeroValue`, `emptyValue` (apply `checkTypeTable_acyclic` as for
`peelScalar`), the cell and
host forms of `refStep`/`walkPlain`, `afterPlace`, `deliver`, `enter`, calls (`statementWork` of
`.call`, `Item.call`, `Item.invoke`), `intrinsic`, drops (`dropParts` with parts, `destroy`,
`readForDrop`), store-backs (`storeBackItems`), `unwind` of an inner frame (`heldCopies`),
`yield`, `checkIndex`; the structural invariant for work items (`WorkWf`: the head of the
innermost frame's work is no item that waits for a call; each `.call` item is followed by its
waiting item; a frame with `pending = .item` has its waiting item at the head of its work; the
`r` of `.got r _` is an `.entryLane`; work nonempty ⇒ the frame is at a statement) and the
definedness invariant (partly in `Machine.violation` since `2b18b17`: `Item.waits`, the `got`
reference); the preservation of `Shaped` by `enter`, calls, `deliver`, `afterPlace`, `destroy`,
`unwind`, and `Return` to a work item; the "check ⇒ defined at use" lemma from the bounded
`checkDefinedBeforeUse` of `abc28e0` (C1 is fixed there; the lemma needs invariants of its
nested `for` loops over the mutable `ins`).

## The theorem as stated

With only `Program.check prog = .ok ()` and `Machine.violation … = none` as `main` stood at
`daf57a3`, no-`malformed` is false:
`⟨[]⟩` steps to "a machine with no frame", and a frame whose `body` is not its function's (or
whose `block` is out of range) steps to "no block".  The statement needs the structural invariant
below (`MachineWf`), which `enter` establishes and `step` should preserve; and the (c) sites above
are either excluded by new checker rules or carried as named hypotheses.  Since `1540638`,
`2b18b17` and `abc28e0` on `main`, the invariant (`Machine.Invariant`) covers the machine's
shape and the store typing, and the checker's definedness is bounded; C2, C3, C17 and C18 are
still reached from machines satisfying `Machine.Invariant` (`Counterexamples.lean`), and are to
become `SpecError.obligation`s.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-! ## The run framework -/

/-- `x`, run from `st`, `r`, `s`, does not fail with `malformed`. -/
def NoMal {α : Type} (x : InterpM ρ σ α) (st : InterpState) (r : ρ) (s : σ) : Prop :=
  ∀ (what : String) (s' : σ), runI x st r s ≠ some (.ok (.error (.malformed what), s'))

/-- `x` run from `st`, `r`, `s` succeeds with `a`, leaving `st'` and `s'`. -/
def Returns {α : Type} (x : InterpM ρ σ α) (st : InterpState) (r : ρ) (s : σ) (a : α)
    (st' : InterpState) (s' : σ) : Prop :=
  runI x st r s = some (.ok (.ok (a, st'), s'))

theorem runI_bind_eq {α β : Type} (x : InterpM ρ σ α) (f : α → InterpM ρ σ β) (st : InterpState)
    (r : ρ) (s : σ) :
    runI (x >>= f) st r s =
      match runI x st r s with
      | some (.ok (.ok (a, st₁), s₁)) => runI (f a) st₁ r s₁
      | some (.ok (.error e, s₁)) => some (.ok (.error e, s₁))
      | some (.error e) => some (.error e)
      | none => none := by
  unfold runI
  simp only [StateT.run, ExceptT.run, ReaderT.run, bind, StateT.bind, ExceptT.bind, ExceptT.mk,
    ExceptT.bindCont, ReaderT.bind, Option.bind]
  cases hx : x st r s with
  | none => rfl
  | some res =>
    cases res with
    | error e => rfl
    | ok p =>
      obtain ⟨e?, s₁⟩ := p
      cases e? with
      | error e => rfl
      | ok q => rfl

/-- A bind does not fail `malformed` if its first part does not, and its second does not after
    any success of the first. -/
theorem NoMal.bind {α β : Type} {x : InterpM ρ σ α} {f : α → InterpM ρ σ β} {st : InterpState}
    {r : ρ} {s : σ} (hx : NoMal x st r s)
    (hf : ∀ a st₁ s₁, Returns x st r s a st₁ s₁ → NoMal (f a) st₁ r s₁) :
    NoMal (x >>= f) st r s := by
  intro what s' h
  rw [runI_bind_eq] at h
  split at h
  · exact hf _ _ _ (by assumption) what s' h
  · rename_i e s₁ heq
    cases h
    exact hx what s' heq
  · cases h
  · cases h

/-- A bind whose first part is known to return. -/
theorem NoMal.bind_returns {α β : Type} {x : InterpM ρ σ α} {f : α → InterpM ρ σ β}
    {st : InterpState} {r : ρ} {s : σ} {a : α} {st₁ : InterpState} {s₁ : σ}
    (hx : Returns x st r s a st₁ s₁) (hf : NoMal (f a) st₁ r s₁) : NoMal (x >>= f) st r s := by
  intro what s' h
  rw [runI_bind_eq, hx] at h
  exact hf what s' h

theorem NoMal.of_returns {α : Type} {x : InterpM ρ σ α} {st : InterpState} {r : ρ} {s : σ}
    {a : α} {st' : InterpState} {s' : σ} (h : Returns x st r s a st' s') : NoMal x st r s := by
  intro what s'' h'
  rw [Returns] at h
  rw [h] at h'
  cases h'

theorem Returns.pure {α : Type} (a : α) (st : InterpState) (r : ρ) (s : σ) :
    Returns (pure a : InterpM ρ σ α) st r s a st s := by
  simp [Returns, runI, Pure.pure, StateT.pure, ExceptT.pure, ExceptT.mk, StateT.run, ExceptT.run,
    ReaderT.run, ReaderT.pure]

theorem NoMal.pure {α : Type} (a : α) (st : InterpState) (r : ρ) (s : σ) :
    NoMal (pure a : InterpM ρ σ α) st r s :=
  NoMal.of_returns (Returns.pure a st r s)

theorem Returns.bind {α β : Type} {x : InterpM ρ σ α} {f : α → InterpM ρ σ β} {st : InterpState}
    {r : ρ} {s : σ} {a : α} {st₁ : InterpState} {s₁ : σ} {b : β} {st₂ : InterpState} {s₂ : σ}
    (hx : Returns x st r s a st₁ s₁) (hf : Returns (f a) st₁ r s₁ b st₂ s₂) :
    Returns (x >>= f) st r s b st₂ s₂ := by
  rw [Returns, runI_bind_eq, hx]
  exact hf

theorem runI_unsupported {α : Type} (what : String) (st : InterpState) (r : ρ) (s : σ) :
    runI (Fe.Sem.unsupported what : InterpM ρ σ α) st r s =
      some (.ok (.error (.unsupported what), s)) := rfl

theorem runI_malformed {α : Type} (what : String) (st : InterpState) (r : ρ) (s : σ) :
    runI (malformed what : InterpM ρ σ α) st r s = some (.ok (.error (.malformed what), s)) := rfl

theorem runI_obligation {α : Type} (o : Obligation) (what : String) (st : InterpState) (r : ρ)
    (s : σ) : runI (obligation o what : InterpM ρ σ α) st r s =
      some (.ok (.error (.obligation o what), s)) := rfl

theorem NoMal.obligation {α : Type} (o : Obligation) (what : String) (st : InterpState) (r : ρ)
    (s : σ) : NoMal (Fe.Sem.obligation o what : InterpM ρ σ α) st r s := by
  intro w s' h
  rw [runI_obligation] at h
  cases h

theorem NoMal.unsupported {α : Type} (what : String) (st : InterpState) (r : ρ) (s : σ) :
    NoMal (Fe.Sem.unsupported what : InterpM ρ σ α) st r s := by
  intro w s' h
  rw [runI_unsupported] at h
  cases h

theorem not_noMal_malformed {α : Type} (what : String) (st : InterpState) (r : ρ) (s : σ) :
    ¬ NoMal (malformed what : InterpM ρ σ α) st r s :=
  fun h => h what s (runI_malformed what st r s)

theorem runI_liftHost_eq {α : Type} (m : Fe.M ρ σ α) (st : InterpState) (r : ρ) (s : σ) :
    runI (Fe.Sem.liftHost m : InterpM ρ σ α) st r s =
      match m r s with
      | none => none
      | some (.error e) => some (.error e)
      | some (.ok (a, s₁)) => some (.ok (.ok (a, st), s₁)) := by
  show ((fun a => Except.ok (a, st)) <$> m) r s = _
  simp only [Functor.map, StateT.map, bind, ExceptT.bind, ExceptT.mk]
  cases m r s with
  | none => rfl
  | some e => cases e with
    | error e => rfl
    | ok p => rfl

theorem NoMal.liftHost {α : Type} (m : Fe.M ρ σ α) (st : InterpState) (r : ρ) (s : σ) :
    NoMal (Fe.Sem.liftHost m : InterpM ρ σ α) st r s := by
  intro w s' h
  rw [runI_liftHost_eq] at h
  split at h <;> cases h

theorem Returns.expectSome {α : Type} (what : String) (a : α) (st : InterpState) (r : ρ) (s : σ) :
    Returns (Fe.Sem.expectSome what (some a) : InterpM ρ σ α) st r s a st s :=
  Returns.pure a st r s

theorem Returns.expect {α : Type} (a : α) (st : InterpState) (r : ρ) (s : σ) :
    Returns (Fe.Sem.expect (.ok a) : InterpM ρ σ α) st r s a st s :=
  Returns.pure a st r s

end Fe.Sem
