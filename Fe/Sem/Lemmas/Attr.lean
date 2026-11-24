import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# Simp sets of the proof library

* `fe_prog`: the lookup lemmas `fe_program` generates for a loaded program;
* `fe_sem`: the lemmas that run interpreter computations (`Fe/Sem/Lemmas/*`).

`fe_run` (`Fe/Sem/Lemmas/Tactic.lean`) uses both with `simp only`, so that symbolic execution
does not depend on the default simp set.
-/

register_simp_attr fe_prog
register_simp_attr fe_sem
