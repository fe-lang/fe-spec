# fe-spec

A formal executable semantics of the Fe language in Lean 4: a definitional interpreter for Fe's
normalized semantic IR, which the Fe compiler serializes as JSON (`crates/lean-export`,
`export_ir`).

```
lake build    # the package
lake test     # entry tests on the reference host
```

See `docs/design.md` for the IR format, the value and place model, the host interface, the entry
semantics, the differences from the exported shallow models and the coverage.
