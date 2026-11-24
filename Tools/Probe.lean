import Tests.Support
import Fe.IR.Check

/-!
# The coverage probe

`lake exe fe-spec-probe LIBRARY.json FILE.json…` runs each serialized contract, linked against
the library file `LIBRARY.json`, on the reference host: `init`
with zero-filled arguments, then each recv arm with zero-filled arguments of its ABI head's
shape, each call bounded in steps (`runBounded`; a call that does not finish counts as diverging), and prints the outcome class of each:
`returned`, `reverted`, `panicked(code)`, `static`, `trap`, `oob`, `unsupported(what)`,
`malformed(what)`, `obligation(what)` or `diverged-under-fuel`, and a summary.  With
`--patterns` (after `--checked`), each arm also runs with every argument word 1, 32, 255 and all
ones.
-/

open Fe.IR Fe.Sem Fe.Host Tests

/-- The ABI head words of a value of `ty`: a word for each scalar it holds. -/
def headWords (prog : Program) : Nat → TypeId → Nat
  | 0, _ => 1
  | fuel + 1, ty =>
    match prog.types[ty]? with
    | some { kind := .tuple fields, .. } => fields.foldl (· + headWords prog fuel ·) 0
    | some { kind := .struct fields, .. } =>
      match fields with
      | #[field] => headWords prog fuel field.ty
      | _ => fields.foldl (· + headWords prog fuel ·.ty) 0
    | some { kind := .array elem len, .. } => len * headWords prog fuel elem
    | _ => 1

def classify {α : Type} : Outcome α → String
  | .ok .. => "returned"
  | .exit (.stop ..) => "returned"
  | .exit (.revert _) => "reverted"
  | .exit (.panic code) => s!"panicked({code})"
  | .exit .static => "static"
  | .exit .trap => "trap"
  | .exit .oob => "oob"
  | .spec (.unsupported what) => s!"unsupported({what})"
  | .spec (.malformed what) => s!"malformed({what})"
  | .spec (.obligation o what) => s!"obligation({repr o}: {what})"
  | .diverged => "diverged-under-fuel"

def fuel : Nat := 1000000

def main (args : List String) : IO UInt32 := do
  -- `--checked`: check after every step that every value is of its type.
  let (checked, args) := match args with
    | "--checked" :: rest => (true, rest)
    | rest => (false, rest)
  -- `--patterns`: also run each arm with every argument word 1, 32, 255 and all ones.
  let (patterns, args) := match args with
    | "--patterns" :: rest => ([1, 32, 255, 2 ^ 256 - 1], rest)
    | rest => ([], rest)
  let (library, args) ← match args with
    | library :: rest => pure (library, rest)
    | [] => throw (IO.userError "usage: fe-spec-probe [--checked] [--patterns] LIBRARY.json FILE.json…")
  let mut counts : Std.HashMap String Nat := {}
  for path in args do
    let prog ← loadProgram library path
    if let .error what := prog.check then
      IO.println s!"{path} check: {what}"
      counts := counts.insert "check failed" (counts.getD "check failed" 0 + 1)
    let runner : Runner Reference.Env Reference.World :=
      if checked then runChecked prog Reference.host fuel else runBounded fuel prog Reference.host
    let initWords := headWords prog 64 prog.contract.init.argsTy
    let creation : ByteArray := ⟨#[0xfe, 0xfe, 0xfe, 0xfe]⟩
    let code := creation ++ ⟨Array.replicate (32 * initWords) 0⟩
    let init := classify (exec (initEntry prog Reference.host runner)
      { code, codeRegionLen := creation.size } {})
    IO.println s!"{path} init: {init}"
    let initKey := (init.takeWhile (· != '(')).toString
    counts := counts.insert initKey (counts.getD initKey 0 + 1)
    for arm in prog.contract.runtime.arms do
      let words := headWords prog 64 arm.argsTy
      let data := calldata (arm.selector.getD 0) (List.replicate words 0)
      let o := classify (exec (runtime prog Reference.host runner)
        { calldata := data } {})
      IO.println s!"{path} {arm.name}: {o}"
      let key := (o.takeWhile (· != '(')).toString
      counts := counts.insert key (counts.getD key 0 + 1)
      for w in patterns do
        let o := classify (exec (runtime prog Reference.host runner)
          { calldata := calldata (arm.selector.getD 0) (List.replicate words w) } {})
        IO.println s!"{path} {arm.name} [{w}]: {o}"
        let key := (o.takeWhile (· != '(')).toString
        counts := counts.insert key (counts.getD key 0 + 1)
  for (k, n) in counts.toList do
    IO.println s!"summary {k}: {n}"
  pure 0
