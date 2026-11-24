# fe-spec

A formal executable semantics of the Fe language in Lean 4: a definitional interpreter for Fe's
normalized semantic IR, which the Fe compiler serializes as JSON (`fe build --emit spec-ir`,
crate `fe-spec-ir`, on the Fe branch `spec-ir-v2`): a library file of the types and functions
contracts share, and a file per contract, linked by key when loaded.

```
lake build    # the libraries: Fe (the semantics and its theory) and FeSpecProofs
lake test     # entry tests on the reference host, codec and arithmetic tests, loader tests
```

Lean 4.35.0, no dependencies.

## What is here

| Path | Contents |
| --- | --- |
| `Fe/IR` | The IR as closed inductive types, the JSON reader and link step, the well-formedness checker (`Program.check`), and `fe_library`/`fe_program`, which load a library and a contract file as Lean constants |
| `Fe/Sem` | The interpreter: values, arithmetic, host codecs, the small-step machine (`step`, `run`), contract entry semantics, and the typing invariant |
| `Fe/Host` | The host interface, a reference host, Keccak-256 and SHA-256 |
| `Fe/Sem/Theory` | Theorems about the semantics: integer ranges, codec round-trips and frame rules, preservation and no-`malformed` lemmas |
| `Fe/Sem/Lemmas` | Lemmas and tactics for running the machine symbolically on a loaded program |
| `FeSpecProofs` | Correspondence proofs for fixture programs on any host |
| `fixtures` | Serialized programs (`library.json` and one file per contract, each with its provenance: compiler commit, source and bytecode hashes) and their Fe sources |
| `Tools`, `scripts` | The corpus probe and the fixture sync script (through `fe build`) |

`docs/design.md` is the full description: the IR format, the value and place model, the
machine, the host interface, the entry semantics, the differences from the exported shallow
models and from bytecode, coverage, the proofs, the frontend obligations, the metatheory tables
(what is proved and what is open), and open questions for the compiler.

## What it is checked against

The proofs repository (`fe-equivm-proofs`, branch `fe-spec-final`) depends on this package. It
supplies an EVMLean host and an audit that runs each call three ways: this interpreter, the
exported shallow model, and compiled bytecode on EVMLean. It also proves that FeScalarStore's
runtime and deployment bytecode refine this interpreter's semantics.
