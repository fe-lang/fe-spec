import Lean.Elab.Command
import Lean.Elab.Deriving.ToExpr
import Lean.Meta.Tactic.Simp.Attr
import Fe.IR.Json
import Fe.Sem.Lemmas.Attr

/-!
# Programs as Lean constants

`fe_library lib from "fixtures/library.json"` reads a serialized library at elaboration time, with
the runtime reader (`Library.ofJson`), and adds it to the environment as constants the kernel and
`simp` can work with; `fe_program p from "fixtures/x.json" using lib` reads a contract file linked
against that library (`Program.link`, which also refuses a contract serialized with another
library) and adds the contract's own entries the same way.  Each type and function is a constant
named by its key, under `ty` or `fn` of the library's or the program's namespace:

* `lib.ty.«key» : TypeInfo`, `lib.fn.«key» : Func`; for a function with a body,
  `lib.fn.«key».body : Body` and `lib.fn.«key».blk_j : Block` for each block `j`; and
  `lib.ty.«key».id` and `lib.fn.«key».id`, the entry's index in every program that has it
  (`callFunc p host lib.fn.«key».id args`), reducible;
* `lib : Library`, the library's tables of these constants, `lib.file`, the path of its file
  relative to the root of its package, `lib.digest`, what identifies the text loaded (a program
  loaded against `lib` refuses a library file whose text changed since), and
  `lib.provenance : Provenance`, what the file records of the compiler and the sources;
* `p.ty.«key»`, `p.fn.«key»`, … for the contract's own entries that the library does not
  have (an entry of the contract's ingot that another contract's library also has, such as a
  workspace member's function another member calls, is the library's, `lib.…`: which it is
  depends on the library the program is loaded against), `p.contractPlan : Contract`,
  `p.provenance : Provenance` (with the hashes of the bytecode the same compiler run produced;
  `Program.link` has checked that the library's is the one the contract file records), and
  `p : Program`, whose tables list the library's constants followed by the contract's, so that
  no single term holds the whole program and two programs share the library's constants;
* `p.extends : lib.Extends p`.

and `rfl` lemmas, in the simp set `fe_prog`, that reduce a lookup to the named constant without
unfolding the rest of the program:

* `c.eq` for each type constant `c`, and `p.contractPlan_eq`: a type and the contract plan
  unfold to their literals; `c.id_eq` for each function constant: its index as a literal;
* `p.types_get_i : p.types[i]? = some c` for each index `i` of the program's own types (and
  `types_getElem_i`), the same for `funcs`, `p.types_size`, `p.funcs_size`,
  `p.contract_eq : p.contract = p.contractPlan`;
* for each function constant `c`: `c.kind_eq : c.kind = .body … c.body` (or the intrinsic it
  is), `c.name_eq`; for each body its fields (`c.body.values_eq : c.body.values = #[…]`, and so on
  for `inputs`, `roots`, `entry`, `unsafeSplits`, `drops`, `entries`, `requirements`), and its
  blocks (`c.body.blocks_get_j : c.body.blocks[j]? = some c.blk_j`, `c.body.blocks_size`); for
  each block its fields (`c.blk_j.params_eq`, `_statements_eq`, `_terminator_eq`).

The lookups of a library's entries are stated once, for every program that extends the
library: `lib.types_get_i : ∀ prog, lib.Extends prog → prog.types[i]? = some c` (and
`types_getElem_i`, `funcs_get_i`, `funcs_getElem_i`), in `fe_prog`.  `simp` discharges the
hypothesis with `p.extends` (also in `fe_prog`) for a loaded program, and with `h` for any
`prog` given `h : lib.Extends prog` (`fe_run [h]`), so that a lemma about a library function is
stated and proved once for every program that extends the library.

Each lemma is checked by the kernel alone, with no elaborator unfolding.  A path is resolved
against the package root, the nearest directory above the source file that holds a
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

/-- The nearest directory at or above the absolute directory `dir` with a Lake configuration. -/
partial def packageRootOf (dir : System.FilePath) : IO (Option System.FilePath) := do
  if (← (dir / "lakefile.toml").pathExists) || (← (dir / "lakefile.lean").pathExists) then
    return some dir
  match dir.parent with
  | some parent => if parent == dir then return none else packageRootOf parent
  | none => return none

/-- The package root: the nearest directory at or above `dir` with a Lake configuration.  `dir`
    is made absolute first, so that a relative one (a file elaborated from a subdirectory) does
    not stop below the root. -/
def packageRoot (dir : System.FilePath) : IO (Option System.FilePath) := do
  packageRootOf (← IO.FS.realPath dir)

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

/-- The name of the constant of the type with key `key` under `ns`. -/
def tyName (ns : Name) (key : String) : Name := ns ++ `ty ++ Name.mkSimple key

/-- The name of the constant of the function with key `key` under `ns`. -/
def fnName (ns : Name) (key : String) : Name := ns ++ `fn ++ Name.mkSimple key

/-- `name ++ "_" ++ suffix` as a last component. -/
def suffixed (name : Name) (suffix : String) : Name := name ++ Name.mkSimple suffix

/-- The root of the package of the module being elaborated. -/
def currentRoot : CommandElabM System.FilePath := do
  let file := System.FilePath.mk (← getFileName)
  pure ((← packageRoot (file.parent.getD ".")).getD ".")

/-- The file `path` names, relative to the root of the package of the module being elaborated. -/
def resolvePath (path : TSyntax `str) : CommandElabM System.FilePath := do
  let full := (← currentRoot) / path.getString
  unless ← full.pathExists do
    throwErrorAt path "no file {full}"
  pure full

/-- The root of the package of the module that declares `name`: the module's `.olean` lies in
    the package's build directory.  The module being elaborated if it declares `name`. -/
def declaringRoot (name : Name) : CommandElabM System.FilePath := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? name | currentRoot
  let olean ← findOLean env.header.moduleNames[idx.toNat]!
  pure ((← packageRoot (olean.parent.getD ".")).getD ".")

/-- What identifies a library file's text: its length and hash. -/
def textDigest (text : String) : String := s!"{text.utf8ByteSize}:{hash text}"

/-- Add `c.id : Nat := i`, reducible, and `c.id_eq : c.id = i` in `fe_prog`. -/
def addId (c : Name) (i : Nat) : MetaM Unit := do
  addAndCompile (Declaration.defnDecl {
    name := c ++ `id, levelParams := [], type := mkConst ``Nat, value := mkNatLit i,
    hints := .abbrev, safety := .safe })
  setReducibleAttribute (c ++ `id)
  addRflSimpEq (c ++ `id_eq) (mkConst (c ++ `id)) (mkNatLit i)

/-- Add a constant for each type and function of `types` and `funcs`, each named by its key under
    `ns`, with the lemmas about its parts, and for each `c` its index `c.id` (reducible) in every
    program that has it, counted from `tyFrom` and `fnFrom`. -/
def addEntries (ns : Name) (types : Array (String × TypeInfo)) (funcs : Array (String × Func))
    (tyFrom fnFrom : Nat) : TermElabM Unit := do
  for h : i in [0:types.size] do
    let (key, info) := types[i]
    let c := tyName ns key
    addId c (tyFrom + i)
    addDefn c (mkConst ``TypeInfo) (toExpr info)
    -- A type is small: it unfolds to its literal, so that a `match` on it reduces.
    addRflSimpEq (c ++ `eq) (mkConst c) (toExpr info)
  for h : i in [0:funcs.size] do
    let (key, f) := funcs[i]
    let c := fnName ns key
    let cE := mkConst c
    addId c (fnFrom + i)
    let kindE ← match f.kind with
      | .body _ _ _ _ body =>
        let blkNames := (List.range body.blocks.size).toArray.map fun j => suffixed c s!"blk_{j}"
        for h : j in [0:body.blocks.size] do
          addDefn blkNames[j]! (mkConst ``Block) (toExpr body.blocks[j])
        let b := c ++ `body
        let bE := mkConst b
        addDefn b (mkConst ``Body)
          (← replaceArg (toExpr body) `blocks (arrayOf (mkConst ``Block) blkNames))
        addRflSimp (b ++ `blocks_size)
          (← `(($(mkIdent b)).blocks.size = $(quote body.blocks.size)))
        -- The other fields as the literals they are.
        for (field, value) in ← ctorArgs (toExpr body) do
          unless field == `blocks do
            addRflSimpEq (suffixed b s!"{field}_eq") (mkApp (mkConst (``Body ++ field)) bE) value
        for h : j in [0:body.blocks.size] do
          let blk := mkIdent blkNames[j]!
          addRflSimp (suffixed b s!"blocks_get_{j}")
            (← `(($(mkIdent b)).blocks[$(quote j)]? = some $blk))
          addRflSimp (suffixed b s!"blocks_getElem_{j}")
            (← `(∀ h : $(quote j) < ($(mkIdent b)).blocks.size,
              ($(mkIdent b)).blocks[$(quote j)]'h = $blk))
          for (field, value) in ← ctorArgs (toExpr body.blocks[j]) do
            addRflSimpEq (suffixed blkNames[j]! s!"{field}_eq")
              (mkApp (mkConst (``Block ++ field)) (mkConst blkNames[j]!)) value
        replaceArg (toExpr f.kind) `body bE
      | .intrinsic .. => pure (toExpr f.kind)
    addDefn c (mkConst ``Func) (← replaceArg (toExpr f) `kind kindE)
    addRflSimpEq (c ++ `name_eq) (mkApp (mkConst ``Func.name) cE) (toExpr f.name)
    addRflSimpEq (c ++ `kind_eq) (mkApp (mkConst ``Func.kind) cE) kindE

/-- `stmt`, a term of `Nat → α → Prop` with no metavariables left. -/
def template (stmt : Term) : TermElabM Lean.Expr := do
  let e ← Term.elabTerm stmt none
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- Add, for each `i` from `fromTy`, the lemmas `p.types_get_i : p.types[i]? = some tys[i]` and
    `p.types_getElem_i`, and the same for `funcs` from `fromFn`. -/
def addLookups (p : Ident) (n : Name → Name) (tys fns : Array Name) (fromTy fromFn : Nat) :
    TermElabM Unit := do
  let lookups := [
    (← template (← `(fun (i : Nat) (c : TypeInfo) => ($p).types[i]? = some c)), "types_get", tys,
      fromTy),
    (← template (← `(fun (i : Nat) (c : TypeInfo) =>
      ∀ h : i < ($p).types.size, ($p).types[i]'h = c)), "types_getElem", tys, fromTy),
    (← template (← `(fun (i : Nat) (c : Func) => ($p).funcs[i]? = some c)), "funcs_get", fns,
      fromFn),
    (← template (← `(fun (i : Nat) (c : Func) =>
      ∀ h : i < ($p).funcs.size, ($p).funcs[i]'h = c)), "funcs_getElem", fns, fromFn)]
  for (stmt, lemma, names, start) in lookups do
    for h : i in [start:names.size] do
      addRflSimpType (n (.mkSimple s!"{lemma}_{i}")) (stmt.beta #[mkNatLit i, mkConst names[i]])

/-- Add `name : stmt.beta #[i, c]`, whose statement is `∀ prog, lib.Extends prog → … = c` about
    index `i`, proved by `proof` (`Library.Extends.types_get_of` or a sibling) applied to `prog`,
    the hypothesis, and `Eq.refl` of the library's own lookup `lib.<table>[i]? = some c`, as a
    `simp` lemma of `fe_prog`. -/
def addExtendsSimp (name : Name) (stmt : Lean.Expr) (proof lib : Name) (i : Nat)
    (elemTy c : Name) : MetaM Unit := do
  let type := stmt.beta #[mkNatLit i, mkConst c]
  let some_ := mkApp2 (mkConst ``Option.some [0]) (mkConst elemTy) (mkConst c)
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) (mkConst elemTy)) some_
  let value ← forallTelescope type fun xs _ =>
    mkLambdaFVars xs (mkAppN (mkConst proof)
      (#[mkConst lib, xs[0]!, xs[1]!, mkNatLit i, mkConst c, refl] ++ xs.extract 2 xs.size))
  addDecl (Declaration.thmDecl { name, levelParams := [], type, value })
  let some ext ← getSimpExtension? `fe_prog | throwError "fe_library: no simp set `fe_prog`"
  addSimpTheorem ext name (post := true) (inv := false) .global (prio := eval_prio default)

/-- Add `name : ∀ prog, lib.Extends prog → prog.target = target`, `target` the library's target as
    a literal, as a `simp` lemma of `fe_prog`. -/
def addExtendsTarget (name : Name) (lib : Ident) (target : Lean.Expr) : TermElabM Unit := do
  let stmt ← template (← `(fun (t : Target) => ∀ prog : Program, Library.Extends $lib prog →
    prog.target = t))
  let type := stmt.beta #[target]
  let value ← forallTelescope type fun xs _ =>
    mkLambdaFVars xs (mkApp3 (mkConst ``Library.Extends.target) (mkConst lib.getId) xs[0]! xs[1]!)
  addDecl (Declaration.thmDecl { name, levelParams := [], type, value })
  let some ext ← getSimpExtension? `fe_prog | throwError "fe_library: no simp set `fe_prog`"
  addSimpTheorem ext name (post := true) (inv := false) .global (prio := eval_prio default)

/-- `prov` as a term. -/
def provenanceExpr (prov : Provenance) : MetaM Lean.Expr := do
  let bytes := fun (b : ByteArray) => mkApp (mkConst ``ByteArray.mk) (toExpr b.data)
  let byteArray := mkConst ``ByteArray
  let optBytes := fun
    | some b => mkApp2 (mkConst ``Option.some [0]) byteArray (bytes b)
    | none => mkApp (mkConst ``Option.none [0]) byteArray
  let source := fun (s : SourceHash) =>
    mkApp2 (mkConst ``SourceHash.mk) (toExpr s.path) (bytes s.keccak256)
  let sourceTy := mkConst ``SourceHash
  let sources ← mkListLit sourceTy (prov.sources.toList.map source)
  pure <| mkAppN (mkConst ``Provenance.mk) #[toExpr prov.compilerVersion,
    toExpr prov.compilerCommit, mkApp2 (mkConst ``List.toArray [0]) sourceTy sources,
    toExpr prov.settings, optBytes prov.creation, optBytes prov.runtime]

/-- Add `name : Provenance`, the provenance `json` records. -/
def addProvenance (name : Name) (json : Json) (what : String) : MetaM Unit := do
  if json.isNull then throwError "{what} records no provenance"
  match Provenance.ofJson json with
  | .ok prov => addDefn name (mkConst ``Provenance) (← provenanceExpr prov)
  | .error e => throwError "{what}: no provenance: {e}"

end Load

open Load in
/-- `fe_library lib from "path.json"`: the library serialized at `path` (relative to the package
    root) as the constant `lib : Fe.IR.Library`, with its parts as constants and lookup lemmas. -/
syntax (name := feLibrary) "fe_library " ident " from " str : command

open Load in
@[command_elab feLibrary] def elabFeLibrary : CommandElab := fun stx => do
  let `(fe_library $id:ident from $path:str) := stx | throwUnsupportedSyntax
  let base := (← getCurrNamespace) ++ id.getId
  let full ← resolvePath path
  let text ← IO.FS.readFile full
  let file ← match Library.ofJson text with
    | .ok file => pure file
    | .error e => throwErrorAt path "fe_library: {full} is no serialized library: {e}"
  let lib := file.library
  let lId := mkIdent base
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxRecDepth := 100000 }) do
    addEntries base (file.typeKeys.zip lib.types) (file.funcKeys.zip lib.funcs) 0 0
    let tyNames := file.typeKeys.map (tyName base)
    let fnNames := file.funcKeys.map (fnName base)
    addDefn base (mkConst ``Library) (mkApp3 (mkConst ``Library.mk) (toExpr lib.target)
      (arrayOf (mkConst ``TypeInfo) tyNames) (arrayOf (mkConst ``Func) fnNames))
    -- The target of every program that extends the library.
    addExtendsTarget (base ++ `target_eq) lId (toExpr lib.target)
    -- Where the file is, relative to the root of this package, and what its text was, so that a
    -- program loaded against the library reads the same text.
    addDefn (base ++ `file) (mkConst ``String) (toExpr path.getString)
    addDefn (base ++ `digest) (mkConst ``String) (toExpr (textDigest text))
    addProvenance (base ++ `provenance) file.provenance s!"fe_library: {full}"
    addRflSimp (base ++ `types_size) (← `(($lId).types.size = $(quote lib.types.size)))
    addRflSimp (base ++ `funcs_size) (← `(($lId).funcs.size = $(quote lib.funcs.size)))
    -- The lookups in every program that extends the library.
    let lookups := [
      (← template (← `(fun (i : Nat) (c : TypeInfo) =>
        ∀ prog : Program, Library.Extends $lId prog → prog.types[i]? = some c)),
        "types_get", ``Library.Extends.types_get_of, ``TypeInfo, tyNames),
      (← template (← `(fun (i : Nat) (c : TypeInfo) => ∀ prog : Program,
        Library.Extends $lId prog → ∀ h : i < prog.types.size, prog.types[i]'h = c)),
        "types_getElem", ``Library.Extends.types_getElem_of, ``TypeInfo, tyNames),
      (← template (← `(fun (i : Nat) (c : Func) =>
        ∀ prog : Program, Library.Extends $lId prog → prog.funcs[i]? = some c)),
        "funcs_get", ``Library.Extends.funcs_get_of, ``Func, fnNames),
      (← template (← `(fun (i : Nat) (c : Func) => ∀ prog : Program,
        Library.Extends $lId prog → ∀ h : i < prog.funcs.size, prog.funcs[i]'h = c)),
        "funcs_getElem", ``Library.Extends.funcs_getElem_of, ``Func, fnNames)]
    for (stmt, lemma, proof, elemTy, names) in lookups do
      for h : i in [0:names.size] do
        addExtendsSimp (suffixed base s!"{lemma}_{i}") stmt proof base i elemTy names[i]

open Load in
/-- `fe_program p from "path.json" using lib`: the contract serialized at `path` (relative to
    the package root), linked against the library `lib` (loaded by `fe_library`), as the constant
    `p : Fe.IR.Program`, with its own parts as constants and lookup lemmas. -/
syntax (name := feProgram) "fe_program " ident " from " str " using " ident : command

open Load in
@[command_elab feProgram] def elabFeProgram : CommandElab := fun stx => do
  let `(fe_program $id:ident from $path:str using $libId:ident) := stx | throwUnsupportedSyntax
  let base := (← getCurrNamespace) ++ id.getId
  let libName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo libId
  let string := fun (field : Name) => do
    match (← getEnv).find? (libName ++ field) with
    | some (.defnInfo { value := .lit (.strVal value), .. }) => pure value
    | _ => throwErrorAt libId "fe_program: {libName} is no library loaded by `fe_library`"
  let libPath := (← declaringRoot (libName ++ `file)) / (← string `file)
  let libText ← IO.FS.readFile libPath
  unless textDigest libText == (← string `digest) do
    throwErrorAt libId "fe_program: {libPath} is not the file {libName} was loaded from: it \
      changed since"
  let full ← resolvePath path
  let linked ← match Program.link libText (← IO.FS.readFile full) with
    | .ok linked => pure linked
    | .error e => throwErrorAt path "fe_program: {full} does not link against {libName}: {e}"
  let prog := linked.program
  let (nTy, nFn) := (linked.libraryTypes, linked.libraryFuncs)
  let n := fun (s : String) => base ++ Name.mkSimple s
  let pId := mkIdent base
  let lId := mkIdent libName
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxRecDepth := 100000 }) do
    let own := fun {α} (keys : Array String) (entries : Array α) (from_ : Nat) =>
      (keys.extract from_ keys.size).zip (entries.extract from_ entries.size)
    addEntries base (own linked.typeKeys prog.types nTy) (own linked.funcKeys prog.funcs nFn) nTy
      nFn
    let tyNames := (linked.typeKeys.extract 0 nTy).map (tyName libName) ++
      (linked.typeKeys.extract nTy linked.typeKeys.size).map (tyName base)
    let fnNames := (linked.funcKeys.extract 0 nFn).map (fnName libName) ++
      (linked.funcKeys.extract nFn linked.funcKeys.size).map (fnName base)
    addDefn (n "contractPlan") (mkConst ``Contract) (toExpr prog.contract)
    addProvenance (n "provenance") linked.provenance s!"fe_program: {full}"
    let progE ← replaceArg (toExpr prog) `types (arrayOf (mkConst ``TypeInfo) tyNames)
    let progE ← replaceArg progE `funcs (arrayOf (mkConst ``Func) fnNames)
    addDefn base (mkConst ``Program) (← replaceArg progE `contract (mkConst (n "contractPlan")))
    -- The program's tables start with the library's.
    let extendsTy ← Term.elabTerm (← `(Library.Extends $lId $pId)) (some (mkSort .zero))
    -- `lib.<field>.toList <+: p.<field>.toList`, witnessed by the program's own entries.
    let prefixOf := fun (elemTy : Name) (names : Array Name) (libSize : Nat) (field : Name) => do
      let elem := mkConst elemTy
      let listTy := mkApp (mkConst ``List [0]) elem
      let toList := fun e => mkApp2 (mkConst ``Array.toList [0]) elem e
      let rest := toList (arrayOf elem (names.extract libSize names.size))
      let whole := toList (mkApp (mkConst (``Program ++ field)) (mkConst base))
      let libList := toList (mkApp (mkConst (``Library ++ field)) (mkConst libName))
      let pred ← withLocalDeclD `t listTy fun t => do
        mkLambdaFVars #[t] (← mkEq (← mkAppM ``HAppend.hAppend #[libList, t]) whole)
      pure (mkApp2 (mkConst ``Exists [1]) listTy pred,
        mkApp4 (mkConst ``Exists.intro [1]) listTy pred rest
          (mkApp2 (mkConst ``Eq.refl [1]) listTy whole))
    let (tyProp, tyProof) ← prefixOf ``TypeInfo tyNames nTy `types
    let (fnProp, fnProof) ← prefixOf ``Func fnNames nFn `funcs
    let targetProp ← mkEq (mkApp (mkConst ``Program.target) (mkConst base))
      (mkApp (mkConst ``Library.target) (mkConst libName))
    let targetProof ← mkEqRefl (mkApp (mkConst ``Program.target) (mkConst base))
    let rest := mkApp4 (mkConst ``And.intro) fnProp targetProp fnProof targetProof
    let value := mkApp4 (mkConst ``And.intro) tyProp (mkAnd fnProp targetProp) tyProof rest
    addDecl (Declaration.thmDecl { name := n "extends", levelParams := [], type := extendsTy, value })
    -- With it, `simp` discharges the hypothesis of the library's lookups (`lib.types_get_i`), which
    -- are this program's lookups of the library's entries.
    let some ext ← getSimpExtension? `fe_prog | throwError "fe_program: no simp set `fe_prog`"
    addSimpTheorem ext (n "extends") (post := true) (inv := false) .global (prio := eval_prio default)
    -- The lookup lemmas.
    addRflSimp (n "types_size") (← `(($pId).types.size = $(quote prog.types.size)))
    addRflSimp (n "funcs_size") (← `(($pId).funcs.size = $(quote prog.funcs.size)))
    addRflSimp (n "contract_eq") (← `(($pId).contract = $(mkIdent (n "contractPlan"))))
    -- The contract plan is small: it unfolds to its literal, so that `find?` on its arms reduces.
    addRflSimpEq (n "contractPlan_eq") (mkConst (n "contractPlan")) (toExpr prog.contract)
    addLookups pId (base ++ ·) tyNames fnNames nTy nFn

end Fe.IR
