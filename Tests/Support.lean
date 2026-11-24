import Fe.IR.Json
import Fe.IR.Check
import Fe.Sem.Bounded
import Fe.Host.Reference

/-!
# Test support

Running a serialized contract's entries on the reference host, and the ABI words the tests
build calldata from.
-/

namespace Tests

open Fe.IR Fe.Sem Fe.Host

/-- How a run of an entry ends: as Fe ends it, or with the specification giving up. -/
inductive Outcome (α : Type) where
  | ok (a : α) (world : Reference.World)
  | exit (e : Fe.Exit Reference.World)
  | spec (e : SpecError)
  | diverged

def Outcome.describe {α : Type} (show_ : α → String) : Outcome α → String
  | .ok a _ => s!"ok {show_ a}"
  | .exit (.revert data) => s!"revert {data.toList}"
  | .exit (.panic code) => s!"panic {code}"
  | .exit .static => "static"
  | .exit .trap => "trap"
  | .exit .oob => "oob"
  | .exit (.stop data _) => s!"stop {data.toList}"
  | .spec e => s!"spec error {repr e}"
  | .diverged => "diverged"

def execWith {α : Type} (state : InterpState) (m : InterpM Reference.Env Reference.World α)
    (env : Reference.Env) (world : Reference.World) : Outcome α :=
  match Fe.M.exec ((m.run state).run) env world with
  | none => .diverged
  | some (.error e) => .exit e
  | some (.ok (.error e, _)) => .spec e
  | some (.ok (.ok (a, _), w)) => .ok a w

def exec {α : Type} (m : InterpM Reference.Env Reference.World α) (env : Reference.Env)
    (world : Reference.World) : Outcome α :=
  execWith {} m env world

/-- The contract file `path` linked against the library file `library`. -/
def loadProgram (library path : System.FilePath) : IO Program := do
  match Program.ofJson (← IO.FS.readFile library) (← IO.FS.readFile path) with
  | .ok program => pure program
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- The fixture `fixtures/<name>.json`, linked against `fixtures/library.json`. -/
def loadFixture (name : String) : IO Program :=
  loadProgram "fixtures/library.json" s!"fixtures/{name}.json"

/-- The 32-byte big-endian word of `n`. -/
def word (n : Nat) : ByteArray := natBytes n 32

/-- The calldata of a call of the function with selector `selector` on the words `args`. -/
def calldata (selector : Nat) (args : List Nat) : ByteArray :=
  args.foldl (fun data arg => data ++ word arg) (natBytes selector 4)

/-- Deploy: run `initEntry` on creation code `creation` followed by the encoded arguments. -/
def deploy (prog : Program) (args : List Nat) (env : Reference.Env := {}) (world : Reference.World := {}) :
    Outcome ByteArray :=
  let creation : ByteArray := ⟨#[0xfe, 0xfe, 0xfe, 0xfe]⟩
  let code := args.foldl (fun data arg => data ++ word arg) creation
  exec (initEntry prog Reference.host) { env with code, codeRegionLen := creation.size } world

/-- Call the deployed contract with `calldata`, in a world whose storage is `world`'s. -/
def call (prog : Program) (calldata : ByteArray) (world : Reference.World) (env : Reference.Env := {}) :
    Outcome Empty :=
  exec (runtime prog Reference.host) { env with calldata } { world with memory := ByteArray.empty }

/-- The deployed code a deployment's result makes: a stand-in for the runtime code region,
    followed by the immutable fields' words `initEntry` returns. -/
def deployedCode (immutables : ByteArray) : ByteArray := ⟨#[0xfe, 0xfe, 0xfe, 0xfe]⟩ ++ immutables

/-- Call the contract a deployment returned `immutables` for, in a world whose storage is
    `world`'s. -/
def callDeployed (prog : Program) (immutables : ByteArray) (calldata : ByteArray)
    (world : Reference.World) (env : Reference.Env := {}) : Outcome Empty :=
  call prog calldata world { env with code := deployedCode immutables }

end Tests
