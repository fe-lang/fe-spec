import Lean.Elab.Command
import Lean.Elab.Deriving.ToExpr
import Lean.Meta.Tactic.Simp.Attr
import Fe.IR.Json
import Fe.Sem.Lemmas.Attr

/-!
# Programs as Lean constants

`fe_program p from "fixtures/x.json"` reads a serialized program at elaboration time, with the
same reader as the runtime (`Program.ofJson`), and adds it to the environment as constants the
kernel and `simp` can work with:

* `p.ty_i : TypeInfo` for each type `i`, `p.fn_i : Func` for each function `i`;
* for a function with a body, `p.fn_i_body : Body` and `p.fn_i_blk_j : Block` for each block `j`;
* `p.contractPlan : Contract`;
* `p : Program`, assembled from them, so that no single term holds the whole program.

and `rfl` lemmas, in the simp set `fe_prog`, that reduce a lookup with a literal index to the named
constant without unfolding the rest of the program:

* `p.ty_i_eq` and `p.contractPlan_eq`: a type and the contract plan unfold to their literals;
* `p.types_get_i : p.types[i]? = some p.ty_i`, `p.funcs_get_i : p.funcs[i]? = some p.fn_i`,
  `p.types_size`, `p.funcs_size`, `p.contract_eq : p.contract = p.contractPlan`;
* `p.fn_i_kind : p.fn_i.kind = .body … p.fn_i_body` (or the intrinsic it is), `p.fn_i_name`;
* for each body, its fields (`p.fn_i_body_values : p.fn_i_body.values = #[…]`, and so on for
  `inputs`, `roots`, `entry`, `unsafeSplits`, `drops`, `entries`), and its blocks
  (`p.fn_i_body_blocks_get_j : p.fn_i_body.blocks[j]? = some p.fn_i_blk_j`,
  `p.fn_i_body_blocks_size`);
* for each block, its fields (`p.fn_i_blk_j_params`, `_statements`, `_terminator`).

Each lemma is checked by the kernel alone (`Eq.refl`), with no elaborator unfolding.  A path is
resolved against the package root, the nearest directory above the source file that holds a
`lakefile.toml` (or `lakefile.lean`).
-/

namespace Fe.IR

open Lean Elab Command Meta

-- `ToExpr` for every inductive type of the IR modules, each after the types its constructors
-- mention, one type per `deriving` (a list of several types is taken as one mutual group).
-- The IR grows upstream; a type added there is picked up here.
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in [`Fe.IR.Types, `Fe.IR.Body, `Fe.IR.Program] do
    let some idx := env.getModuleIdx? mod | throwError "fe_program: no module {mod}"
    for name in env.header.moduleData[idx.toNat]!.constNames do
      if let some (.inductInfo info) := env.find? name then
        unless info.isUnsafe || name.isInternal do names := names.push name
  let deps := fun (n : Name) => Id.run do
    let some (.inductInfo info) := env.find? n | return #[]
    let mut out := #[]
    for c in info.ctors do
      if let some ci := env.find? c then
        -- Through the IR's abbreviations (`Path`) too.
        let used := ci.type.getUsedConstants.flatMap fun d =>
          match env.find? d with
          | some (.defnInfo dv) => #[d] ++ dv.value.getUsedConstants
          | _ => #[d]
        for d in used do
          if d != n && names.contains d && !out.contains d then out := out.push d
    return out
  let mut done : Array Name := #[]
  let mut progress := true
  while progress do
    progress := false
    for n in names do
      if !done.contains n && (deps n).all done.contains then
        elabCommand (← `(deriving instance ToExpr for $(mkIdent n)))
        done := done.push n
        progress := true
  if done.size != names.size then
    throwError "fe_program: no order for {names.filter (!done.contains ·)}"

namespace Load

/-- The package root: the nearest directory at or above `dir` with a Lake configuration. -/
partial def packageRoot (dir : System.FilePath) : IO (Option System.FilePath) := do
  if (← (dir / "lakefile.toml").pathExists) || (← (dir / "lakefile.lean").pathExists) then
    return some dir
  match dir.parent with
  | some parent => if parent == dir then return none else packageRoot parent
  | none => return none

/-- An array literal of the named constants. -/
def arrayOf (ty : Lean.Expr) (elems : Array Name) : Lean.Expr :=
  toExpr.go elems.toList
where
  toExpr.go (l : List Name) : Lean.Expr :=
    mkApp2 (mkConst ``List.toArray [0]) ty (l.foldr (fun n acc =>
      mkApp3 (mkConst ``List.cons [0]) ty (mkConst n) acc) (mkApp (mkConst ``List.nil [0]) ty))

def addDefn (name : Name) (type value : Lean.Expr) : CoreM Unit := do
  let decl := Declaration.defnDecl {
    name, levelParams := [], type, value, hints := .regular 1, safety := .safe }
  addAndCompile decl

/-- Add `name : type`, an equation proved by `Eq.refl` and checked by the kernel, as a `simp`
    lemma. -/
def addRflSimpType (name : Name) (type : Lean.Expr) : MetaM Unit := do
  let value ← forallTelescope type fun xs body => do
    let some (α, lhs, _) := body.eq? | throwError "fe_program: {name} is no equation"
    mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α lhs)
  addDecl (Declaration.thmDecl { name, levelParams := [], type, value })
  let some ext ← getSimpExtension? `fe_prog | throwError "fe_program: no simp set `fe_prog`"
  addSimpTheorem ext name (post := true) (inv := false) .global (prio := eval_prio default)

/-- `addRflSimpType` of `lhs = rhs`. -/
def addRflSimpEq (name : Name) (lhs rhs : Lean.Expr) : MetaM Unit := do
  addRflSimpType name (← mkEq lhs rhs)

/-- `addRflSimpType` of a statement given as syntax, elaborated against the constants already
    added. -/
def addRflSimp (name : Name) (stmt : Term) : TermElabM Unit := do
  let type ← Term.elabTerm stmt (some (mkSort .zero))
  Term.synthesizeSyntheticMVarsNoPostponing
  addRflSimpType name (← instantiateMVars type)

/-- The arguments of a constructor application, by the constructor's binder names. -/
def ctorArgs (e : Lean.Expr) : MetaM (Array (Name × Lean.Expr)) := do
  let .const c _ := e.getAppFn | throwError "fe_program: no constructor application"
  let info ← getConstInfoCtor c
  let names ← forallTelescope info.type fun xs _ => xs.mapM (·.fvarId!.getUserName)
  pure (names.zip e.getAppArgs)

/-- `e`, a constructor application, with its argument named `arg` replaced by `v`. -/
def replaceArg (e : Lean.Expr) (arg : Name) (v : Lean.Expr) : MetaM Lean.Expr := do
  let args ← ctorArgs e
  let some idx := args.findIdx? (·.1 == arg) | throwError "fe_program: no argument {arg}"
  pure (mkAppN e.getAppFn (e.getAppArgs.set! idx v))

end Load

open Load in
/-- `fe_program p from "path.json"`: the program serialized at `path` (relative to the package
    root) as the constant `p : Fe.IR.Program`, with its parts as constants and lookup lemmas. -/
syntax (name := feProgram) "fe_program " ident " from " str : command

open Load in
@[command_elab feProgram] def elabFeProgram : CommandElab := fun stx => do
  let `(fe_program $id:ident from $path:str) := stx | throwUnsupportedSyntax
  let base := (← getCurrNamespace) ++ id.getId
  let file := System.FilePath.mk (← getFileName)
  let root ← match ← packageRoot (file.parent.getD ".") with
    | some root => pure root
    | none => pure "."
  let full := root / path.getString
  unless ← full.pathExists do
    throwErrorAt path "fe_program: no file {full}"
  let text ← IO.FS.readFile full
  let prog ← match Program.ofJson text with
    | .ok prog => pure prog
    | .error e => throwErrorAt path "fe_program: {full} is no serialized program: {e}"
  let n := fun (s : String) => base ++ Name.mkSimple s
  let nId := fun (s : String) => mkIdent (n s)
  let pId := mkIdent base
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxRecDepth := 100000 }) do
    -- The parts.
    let tyNames := (List.range prog.types.size).toArray.map fun i => n s!"ty_{i}"
    for h : i in [0:prog.types.size] do
      addDefn tyNames[i]! (mkConst ``TypeInfo) (toExpr prog.types[i])
    let mut fnNames := #[]
    for h : i in [0:prog.funcs.size] do
      let f := prog.funcs[i]
      let fnName := n s!"fn_{i}"
      fnNames := fnNames.push fnName
      match f.kind with
      | .body .. =>
        let body := match f.kind with | .body _ _ _ _ body => body | _ => default
        let blkNames := (List.range body.blocks.size).toArray.map fun j => n s!"fn_{i}_blk_{j}"
        for h : j in [0:body.blocks.size] do
          addDefn blkNames[j]! (mkConst ``Block) (toExpr body.blocks[j])
        addDefn (n s!"fn_{i}_body") (mkConst ``Body)
          (← replaceArg (toExpr body) `blocks (arrayOf (mkConst ``Block) blkNames))
        let kindE ← replaceArg (toExpr f.kind) `body (mkConst (n s!"fn_{i}_body"))
        addDefn fnName (mkConst ``Func) (← replaceArg (toExpr f) `kind kindE)
      | .intrinsic .. => addDefn fnName (mkConst ``Func) (toExpr f)
    addDefn (n "contractPlan") (mkConst ``Contract) (toExpr prog.contract)
    let progE ← replaceArg (toExpr prog) `types (arrayOf (mkConst ``TypeInfo) tyNames)
    let progE ← replaceArg progE `funcs (arrayOf (mkConst ``Func) fnNames)
    addDefn base (mkConst ``Program) (← replaceArg progE `contract (mkConst (n "contractPlan")))
    -- The lookup lemmas.
    addRflSimp (n "types_size") (← `(($pId).types.size = $(quote prog.types.size)))
    addRflSimp (n "funcs_size") (← `(($pId).funcs.size = $(quote prog.funcs.size)))
    addRflSimp (n "contract_eq") (← `(($pId).contract = $(nId "contractPlan")))
    -- The contract plan is small: it unfolds to its literal, so that `find?` on its arms reduces.
    addRflSimpEq (n "contractPlan_eq") (mkConst (n "contractPlan")) (toExpr prog.contract)
    for i in [0:prog.types.size] do
      addRflSimp (n s!"types_get_{i}") (← `(($pId).types[$(quote i)]? = some $(nId s!"ty_{i}")))
      let tyE := mkConst (n s!"ty_{i}")
      let info := prog.types[i]!
      -- A type is small: it unfolds to its literal, so that a `match` on it reduces.
      addRflSimpEq (n s!"ty_{i}_eq") tyE (toExpr info)
      addRflSimp (n s!"types_getElem_{i}")
        (← `(∀ h : $(quote i) < ($pId).types.size, ($pId).types[$(quote i)]'h = $(nId s!"ty_{i}")))
    for h : i in [0:prog.funcs.size] do
      let fn := nId s!"fn_{i}"
      addRflSimp (n s!"funcs_get_{i}") (← `(($pId).funcs[$(quote i)]? = some $fn))
      addRflSimp (n s!"funcs_getElem_{i}")
        (← `(∀ h : $(quote i) < ($pId).funcs.size, ($pId).funcs[$(quote i)]'h = $fn))
      addRflSimp (n s!"fn_{i}_name") (← `(($fn).name = $(quote prog.funcs[i].name)))
      match prog.funcs[i].kind with
      | .body _ _ _ _ body =>
        let b := nId s!"fn_{i}_body"
        let bE := mkConst (n s!"fn_{i}_body")
        addRflSimpEq (n s!"fn_{i}_kind") (mkApp (mkConst ``Func.kind) (mkConst (n s!"fn_{i}")))
          (← replaceArg (toExpr prog.funcs[i].kind) `body bE)
        addRflSimp (n s!"fn_{i}_body_blocks_size")
          (← `(($b).blocks.size = $(quote body.blocks.size)))
        -- The other fields as the literals they are.
        for (field, value) in ← ctorArgs (toExpr body) do
          unless field == `blocks do
            addRflSimpEq (n s!"fn_{i}_body_{field}") (mkApp (mkConst (``Body ++ field)) bE) value
        for h : j in [0:body.blocks.size] do
          let blk := nId s!"fn_{i}_blk_{j}"
          let blkE := mkConst (n s!"fn_{i}_blk_{j}")
          let block := body.blocks[j]
          addRflSimp (n s!"fn_{i}_body_blocks_get_{j}") (← `(($b).blocks[$(quote j)]? = some $blk))
          addRflSimp (n s!"fn_{i}_body_blocks_getElem_{j}")
            (← `(∀ h : $(quote j) < ($b).blocks.size, ($b).blocks[$(quote j)]'h = $blk))
          for (field, value) in ← ctorArgs (toExpr block) do
            addRflSimpEq (n s!"fn_{i}_blk_{j}_{field}") (mkApp (mkConst (``Block ++ field)) blkE)
              value
      | .intrinsic .. =>
        addRflSimpEq (n s!"fn_{i}_kind") (mkApp (mkConst ``Func.kind) (mkConst (n s!"fn_{i}")))
          (toExpr prog.funcs[i].kind)

end Fe.IR
