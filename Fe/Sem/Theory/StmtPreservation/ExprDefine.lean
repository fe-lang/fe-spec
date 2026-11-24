import Fe.Sem.Theory.StmtPreservation.Statements
import Fe.Sem.Theory.StmtPreservation.Depth

/-!
# `Define` of an expression, from the expression theorem on `main`

`ExprSound` (`Statements.lean`) asks of an expression that `evalExpr` keep the frame and the
interpreter state and give a value of the result's type at `typeFuel`.  The typing half follows
from `evalExpr_typed` (`ExprPreservation.lean`) under `TypeDepth`; what is left is `ExprKeeps`,
that `evalExpr` returns the frame it was given and writes no state.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- `evalExpr` returns the frame it was given and keeps the interpreter state. -/
def ExprKeeps (prog : Program) (host : Host ρ σ) (fr : Frame) (expr : Expr) : Prop :=
  ∀ st r s v fr' st' s', RunsTo (evalExpr prog host fr expr) st r s (v, fr') st' s' →
    fr' = fr ∧ st' = st

theorem cellsTyped_of_ok {prog : Program} {st : InterpState} (h : CellsOk prog st) :
    CellsTyped prog st :=
  fun id w ty hw hty => ⟨_, h.2 id w ty hw hty⟩

/-- `ExprSound` from the expression theorem: an expression of every form but `Const`,
    `ScalarCast` and `CodeRegionRef` the typing rules accept, in a table with `IntWidths`,
    `EnumCounts` and `TypeDepth`, given `ExprKeeps`, in a state whose cells are typed. -/
theorem exprSound_of_typed (prog : Program) (host : Host ρ σ) (widths : IntWidths prog)
    (counts : EnumCounts prog) (hdepth : TypeDepth prog) (fr : Frame) (e : Expr)
    (he : match e with
      | .const _ | .scalarCast .. | .codeRegionRef _ => False
      | _ => True)
    (name : String) (func : Func) (result : ValueId)
    (hty : (BodyCtx.mk prog name func fr.body).expr result e = .ok ())
    (hkeeps : ExprKeeps prog host fr e) : ExprSound prog host fr e result := by
  intro st r s v fr' st' s' hrun hcells henv
  obtain ⟨hfr, hst⟩ := hkeeps _ _ _ _ _ _ _ hrun
  subst fr' st'
  refine ⟨rfl, rfl, fun info hinfo => ?_⟩
  exact typed_typeFuel hdepth (evalExpr_typed prog host widths counts fr e he name func result info
    hty hinfo st r s v fr st s' (fun i x info hx hi => ⟨_, henv i x info hx hi⟩)
    (cellsTyped_of_ok hcells) hrun)

end Fe.Sem
