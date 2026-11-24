import Fe.Sem.Lemmas.Run
import Fe.Sem.Lemmas.Layout
import Fe.Sem.Lemmas.Machine
import Fe.Sem.Lemmas.Arith

/-!
# Symbolic execution tactics

On a goal about a run from an interpreter state, `((run prog host m).run s).run = …`, of a
loaded program (`fe_program`, whose lookup lemmas are the simp set `fe_prog`):

* `fe_look`: resolve the innermost frame's block and statement (`step` and the lookups only).
* `fe_simp`: do the statement or terminator found: the interpreter's definitions, the monad
  lemmas (`fe_sem`), and the array and arithmetic facts they need, with `simp only`.
* `fe_step`: one machine step: `go_run`, then `fe_look`, then `fe_simp`; a call of an intrinsic
  is unfolded by `dsimp` (Lean generates no equations for `intrinsic`'s match on an array
  literal, so `simp` cannot unfold it), and `fe_simp` again.
* `fe_run`: `fe_step` (or, where no `run` heads the goal, `fe_simp`) until neither applies: the
  machine returned, or it stopped at a branch on a symbolic condition, which the user splits, or
  at a host operation, under which the proof continues with `bind_congr`.

`fe_look` runs before the definitions are unfolded so that `simp` meets a concrete statement:
unfolding `statementWork` on a statement still behind a lookup unfolds all of its cases, and
costs ten times as much.
-/

namespace Fe.Sem

open Lean Meta Simp

/-- Whether `e` is closed: no free or meta variables, so that evaluating it is safe and
    terminates on the program's data. -/
private def closed (e : Lean.Expr) : Bool := !e.hasFVar && !e.hasMVar && !e.hasLooseBVars

/-- A `BEq` test of closed values (derived `BEq` on IR constructors), by evaluation. -/
simproc_decl fe_closed_beq (BEq.beq _ _) := fun e => do
  unless closed e do return .continue
  let r ← withTransparency .all <| whnf e
  if r.isConstOf ``Bool.true || r.isConstOf ``Bool.false then
    return .done { expr := r }
  return .continue

/-- Whether the closed proposition `c` holds, with its proof, by evaluating `decide` with an
    instance synthesized afresh (the instance in the goal may have been transported by `simp`
    through `propext`, where evaluation gets stuck). -/
private def decideClosed (c : Lean.Expr) : MetaM (Option (Bool × Lean.Expr)) := do
  unless closed c do return none
  let .some inst ← trySynthInstance (mkApp (mkConst ``Decidable) c) | return none
  let d ← withTransparency .all <| whnf (mkApp2 (mkConst ``Decidable.decide) c inst)
  let refl := fun (b : Name) => mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst b)
  if d.isConstOf ``Bool.true then
    return some (true, mkApp3 (mkConst ``of_decide_eq_true) c inst (refl ``Bool.true))
  if d.isConstOf ``Bool.false then
    return some (false, mkApp3 (mkConst ``of_decide_eq_false) c inst (refl ``Bool.false))
  return none

/-- `decide` of a closed proposition, by evaluation. -/
simproc_decl fe_closed_decide (Decidable.decide _) := fun e => do
  let_expr Decidable.decide c inst := e | return .continue
  let some (b, h) ← decideClosed c | return .continue
  if b then
    return .done { expr := mkConst ``Bool.true, proof? := some (mkApp3 (mkConst ``decide_eq_true) c inst h) }
  return .done { expr := mkConst ``Bool.false, proof? := some (mkApp3 (mkConst ``decide_eq_false) c inst h) }

/-- A conditional on a closed decidable proposition, by evaluating the decision. -/
simproc_decl fe_closed_ite (ite _ _ _) := fun e => do
  let_expr ite α c inst t f := e | return .continue
  let some (b, h) ← decideClosed c | return .continue
  let u ← getLevel α
  if b then
    return .done { expr := t, proof? := some (mkApp6 (mkConst ``if_pos [u]) c inst h α t f) }
  return .done { expr := f, proof? := some (mkApp6 (mkConst ``if_neg [u]) c inst h α t f) }

/-- A dependent conditional on a closed decidable proposition, by evaluating the decision. -/
simproc_decl fe_closed_dite (dite _ _ _) := fun e => do
  let_expr dite α c inst t f := e | return .continue
  let some (b, h) ← decideClosed c | return .continue
  let u ← getLevel α
  if b then
    return .done { expr := mkApp t h, proof? := some (mkApp6 (mkConst ``dif_pos [u]) c inst h α t f) }
  return .done { expr := mkApp f h, proof? := some (mkApp6 (mkConst ``dif_neg [u]) c inst h α t f) }

/-- The lookups of `step` only. -/
syntax "fe_look" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic
macro_rules | `(tactic| fe_look) => `(tactic| fe_look [fe_sem])
macro_rules | `(tactic| fe_look [$ts,*]) => `(tactic| simp only [fe_closed_beq, fe_closed_decide, fe_closed_ite, fe_closed_dite, $ts,*, fe_prog, fe_sem,
  step, Option.bind_eq_bind, Option.bind_some, pure_bind, bind_assoc, List.getElem?_toArray,
  List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil])

/-- The interpreter's definitions for the statement or terminator at hand. -/
syntax "fe_simp" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic
macro_rules | `(tactic| fe_simp) => `(tactic| fe_simp [fe_sem])
macro_rules | `(tactic| fe_simp [$ts,*]) => `(tactic| simp only [fe_closed_beq, fe_closed_decide, fe_closed_ite, fe_closed_dite, $ts,*,
  -- monad and program
  fe_prog, fe_sem, pure_bind, bind_assoc, Option.bind_eq_bind, Option.bind_some,
  Bool.false_eq_true, Bool.true_and, Bool.and_true, Bool.and_false, Bool.false_and, Bool.not_true,
  Bool.not_false, and_self, and_true, true_and, and_false, false_and, not_true_eq_false,
  not_false_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq, beq_self_eq_true, decide_true, decide_false, ite_true, ite_false, dite_true, dite_false,
  -- arrays and lists of literals
  Array.getElem?_setIfInBounds, Array.size_setIfInBounds, Array.getElem?_set, Array.size_set, Array.size_replicate, Array.getElem?_replicate,
  Array.size_push, Array.getElem?_push, Array.getElem_set, List.getElem?_toArray,
  List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, List.size_toArray, List.length_cons,
  List.length_nil, List.foldlM_toArray', List.foldlM_nil, List.foldlM_cons, Array.foldlM_empty,
  List.mapM_toArray, List.mapM_nil, List.mapM_cons, List.forM_toArray', List.forM_nil,
  List.forM_cons, List.find?_toArray, List.find?_cons, List.find?_nil, List.zip_toArray,
  List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.map_toArray, List.map_cons,
  List.map_nil, Option.orElse_eq_orElse, Option.orElse_some, Option.orElse_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.isSome_some, Option.isSome_none, Option.bind_none,
  -- the machine
  execStatement, statementWork, stepWork, enter, projectValue, evalExpr, execTerminator, jump, Frame.value, Frame.valueTy,
  Frame.define, Frame.next, Frame.applyFlags, typeInfo, intTyOf, intTy?, constValue,
  binaryValue, unaryValue, liftOp, materialize, enumTag, Value.tag, loadEnumTag, scalarArgs, toWord, wordMod, heldCopies, workCopies, List.any_cons, List.any_nil,
  List.foldl_cons, List.foldl_nil, List.foldl_toArray', Array.append_empty, Array.empty_append, Bool.or_false,
  Bool.false_or, List.all_toArray, List.all_cons, List.all_nil, Array.isEmpty_empty, List.isEmpty_toArray, List.isEmpty_nil,
  Array.map_empty,
  List.zip_nil_left, zipExact,
  -- (not `intrinsic` or `peelScalar`: Lean cannot generate the equations of their matches on
  -- array literals, `#[a, b]`, so `simp` fails on them; see docs/design.md)
  -- places and cells
  wholeRef, packedLane?, selectAccess, indexNat, fieldTys, unitValue, placeBase, walkPlain, afterPlace, loadRef, storeRef, refStep, stepTy, pinRef, pinnedSpace,
  readCell, writeCell, Value.get, Value.set, Array.getElem_push_eq, Array.getElem?_push_size, Array.size_setIfInBounds, Nat.lt_irrefl,
  Nat.lt_add_one, Nat.lt_add_right_iff_pos, Nat.zero_lt_one, Nat.add_lt_add_iff_left,
  Nat.add_assoc, Nat.add_left_cancel_iff, Nat.add_eq_left, Nat.left_eq_add, Nat.reduceLT, Nat.reduceEqDiff,
  Array.size_push, Nat.lt_add_one, List.isEmpty_nil, List.cons_append, List.nil_append, List.append_nil,
  Array.set!_eq_setIfInBounds, List.setIfInBounds_toArray, List.set_cons_zero, List.set_cons_succ,
  -- arithmetic
  IntTy.arith, IntTy.checked, IntTy.min, IntTy.max, IntTy.bitwise, IntTy.shr,
  IntTy.shl, IntTy.pattern, IntTy.ofPattern, IntTy.wrap, IntTy.compare, IntTy.neg, IntTy.bitNot,
  Int.sub_zero, Int.reducePow, Int.reduceSub, Int.reduceAdd, Int.reduceNeg, Nat.reducePow, Nat.reduceSub,
  Nat.reduceAdd, Nat.reduceMul, Nat.ToInt.natCast_ofNat, Int.reduceMod, Int.reduceToNat, Nat.reduceMod])

/-- One machine step. -/
syntax "fe_step" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic
macro_rules | `(tactic| fe_step) => `(tactic| fe_step [fe_sem])
/-- A call of an intrinsic, unfolded by `dsimp`, then `fe_simp`. -/
syntax "fe_intrinsic" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic
macro_rules | `(tactic| fe_intrinsic [$ts,*]) => `(tactic| dsimp only [intrinsic] <;> fe_simp [$ts,*])
macro_rules
  | `(tactic| fe_step [$ts,*]) =>
    `(tactic| (rw [go_run]; fe_look [$ts,*]; fe_simp [$ts,*]; try fe_intrinsic [$ts,*]))

/-- Machine steps while there is a run to unfold. -/
syntax "fe_run" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic
macro_rules | `(tactic| fe_run) => `(tactic| fe_run [fe_sem])
macro_rules | `(tactic| fe_run [$ts,*]) => `(tactic| repeat (first | fe_step [$ts,*] | fe_simp [$ts,*]))

end Fe.Sem

namespace Fe.Sem

open Lean Elab Tactic Meta

/-- Whether the goal's next machine (the first `run _ _ m` in it) has one frame, at the start of
    block `b` with no work items: the head of a loop, where an induction hypothesis applies. -/
def atBlockStart (b : Nat) : TacticM Bool := do
  let goal ← instantiateMVars (← getMainTarget)
  let some e := goal.find? (fun e => e.isAppOfArity ``run 5) | return false
  let m := e.appArg!
  let_expr Machine.mk frames := m | return false
  let_expr List.cons _ fr rest := frames | return false
  unless rest.isAppOf ``List.nil do return false
  let args := fr.getAppArgs
  unless fr.isAppOf ``Frame.mk && args.size ≥ 4 do return false
  let some blk := (← whnfR args[2]!).rawNatLit? <|> (args[2]!.nat?) | return false
  let some stmt := (← whnfR args[3]!).rawNatLit? <|> (args[3]!.nat?) | return false
  let workEmpty := args.size > 9 && (args[9]!.isAppOf ``List.nil)
  return blk == b && stmt == 0 && workEmpty

/-- `fe_run_to b [lemmas]`: at least one machine step, then steps until the machine is at the
    start of block `b` (`atBlockStart`), or no step applies. -/
syntax "fe_run_to " num (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

elab_rules : tactic
  | `(tactic| fe_run_to $b:num $[[$ts,*]]?) => do
    let stepTac ← match ts with
      | some ts => `(tactic| fe_step [$ts,*])
      | none => `(tactic| fe_step)
    evalTactic stepTac
    let mut fuel := 10000
    while fuel > 0 do
      fuel := fuel - 1
      if ← atBlockStart b.getNat then return
      try evalTactic stepTac catch _ => return

end Fe.Sem
