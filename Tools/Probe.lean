import Tests.Support

/-!
# The coverage probe

`lake exe fe-spec-probe FILE.json…` runs each serialized contract on the reference host: `init`
with zero-filled arguments, then each recv arm with zero-filled arguments of its ABI head's
shape, each call bounded in steps, and prints the outcome class of each:
`returned`, `reverted`, `panicked(code)`, `static`, `trap`, `oob`, `unsupported(what)`,
`malformed(what)` or `diverged-under-fuel`, and a summary.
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
  | .spec .outOfFuel => "diverged-under-fuel"
  | .spec (.pendingCall ..) => "malformed(a pending call escaped)"
  | .diverged => "diverged"

def fuel : Nat := 1000000

def main (args : List String) : IO UInt32 := do
  let mut counts : Std.HashMap String Nat := {}
  for path in args do
    let prog ← loadProgram path
    let initWords := headWords prog 64 prog.contract.init.argsTy
    let creation : ByteArray := ⟨#[0xfe, 0xfe, 0xfe, 0xfe]⟩
    let code := creation ++ ⟨Array.replicate (32 * initWords) 0⟩
    let init := classify (execWith { fuel := some fuel } (initEntry prog Reference.host)
      { code, codeRegionLen := creation.size } {})
    IO.println s!"{path} init: {init}"
    let initKey := (init.takeWhile (· != '(')).toString
    counts := counts.insert initKey (counts.getD initKey 0 + 1)
    for arm in prog.contract.runtime.arms do
      let words := headWords prog 64 arm.argsTy
      let data := calldata (arm.selector.getD 0) (List.replicate words 0)
      let o := classify (execWith { fuel := some fuel } (runtime prog Reference.host)
        { calldata := data } {})
      IO.println s!"{path} {arm.name}: {o}"
      let key := (o.takeWhile (· != '(')).toString
      counts := counts.insert key (counts.getD key 0 + 1)
  for (k, n) in counts.toList do
    IO.println s!"summary {k}: {n}"
  pure 0
