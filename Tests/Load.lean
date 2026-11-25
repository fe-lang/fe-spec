import Tests.Support
import Fe.Host.Keccak
import FeSpecProofs.Programs.ScalarStore
import FeSpecProofs.Programs.Ints
import FeSpecProofs.Programs.Enums
import FeSpecProofs.Programs.Loops
import FeSpecProofs.Programs.LaneHolds
import FeSpecProofs.Programs.Erc20

/-!
# The loader against the runtime reader

Each program `fe_program` loads at elaboration time equals what `Program.ofJson` reads from the
same file at run time.
-/

namespace Tests

open Fe.IR

/-- For each fixture, whether the loaded constant equals the runtime reader's program, and
    whether the loaded library equals the library reader's. -/
def loadChecks : IO (List (String × Bool)) := do
  let loaded : List (String × Program) := [
    ("scalar_store", Fe.Proofs.scalarStore), ("ints", Fe.Proofs.ints),
    ("enums", Fe.Proofs.enums), ("loops", Fe.Proofs.loops),
    ("lane_holds", Fe.Proofs.laneHolds), ("erc20", Fe.Proofs.erc20)]
  let programs ← loaded.mapM fun (name, prog) => do
    pure (s!"fe_program fixtures/{name}.json", (← loadFixture name) == prog)
  let library ← match Library.ofJson (← IO.FS.readFile "fixtures/library.json") with
    | .ok file => pure file.library
    | .error e => throw (IO.userError s!"fixtures/library.json: {e}")
  -- Each loaded program's provenance names its source by the hash of `fixtures/<name>.fe`, and
  -- the library's is the one the contract file records.
  let sources ← [("scalar_store", Fe.Proofs.scalarStore.provenance),
      ("erc20", Fe.Proofs.erc20.provenance), ("loops", Fe.Proofs.loops.provenance)].mapM
    fun (name, prov) => do
      let text ← IO.FS.readBinFile s!"fixtures/{name}.fe"
      pure (s!"provenance of fixtures/{name}.json: the source's hash",
        prov.sources.map (·.keccak256.data) == #[(Fe.Host.Keccak.keccak256 text).data])
  let bytecode := (s!"provenance of fixtures/scalar_store.json: bytecode hashes",
    Fe.Proofs.scalarStore.provenance.creation.isSome &&
      Fe.Proofs.scalarStore.provenance.runtime.isSome)
  -- A contract file does not link against a library without one of the library ingots it
  -- records, nor against a library one of whose entries refers to the contract's.
  let libText ← IO.FS.readFile "fixtures/library.json"
  let contract ← IO.FS.readFile "fixtures/scalar_store.json"
  let other := match Lean.Json.parse libText with
    | .ok json =>
      let provenance := json.getObjValD "provenance"
      let ingots := provenance.getObjValD "ingots"
      let core := (ingots.getObjValD "core").setObjVal! "arithmetic" "unchecked"
      (json.setObjVal! "provenance"
        (provenance.setObjVal! "ingots" (ingots.setObjVal! "core" core))).compress
    | .error _ => ""
  let unclosed := libText.replace "{\"$ty\":\"u256\"}"
    "{\"$ty\":\"scalar_store::FeScalarStoreMsg::Get\"}"
  -- A contract entry the library has is the library's if it is the same, and refused if not.
  let withEntry := fun (change : Lean.Json → Lean.Json) =>
    match Lean.Json.parse libText, Lean.Json.parse contract with
    | .ok lib, .ok file =>
      let entry := ((lib.getObjValD "funcs").getArr?.toOption.getD #[])[0]!
      let funcs := (file.getObjValD "funcs").getArr?.toOption.getD #[]
      (file.setObjVal! "funcs" (.arr (funcs.push (change entry)))).compress
    | _, _ => ""
  let same := withEntry id
  let twice := match Lean.Json.parse same with
    | .ok file =>
      let funcs := (file.getObjValD "funcs").getArr?.toOption.getD #[]
      (file.setObjVal! "funcs" (.arr (funcs.push funcs.back!))).compress
    | .error _ => ""
  let differs := withEntry fun entry => entry.setObjVal! "mayReturn" (.bool false)
  let sameLinked := match Program.link libText same, Program.link libText contract with
    | .ok linked, .ok plain => linked.program == plain.program && linked.funcKeys == plain.funcKeys
    | _, _ => false
  let shared := [
    ("link takes a contract entry equal to the library's as the library's", sameLinked),
    ("link refuses a contract entry that differs from the library's",
      !(Program.link libText differs).toBool),
    ("link refuses a library entry twice in the contract file",
      !(Program.link libText twice).toBool)]
  -- A missing compiler is refused, even if both lack it.
  let noCompiler := fun (text : String) (path : List String) =>
    match Lean.Json.parse text with
    | .ok json =>
      let rec clear : Lean.Json → List String → Lean.Json
        | json, [] => json.setObjVal! "compiler" .null
        | json, field :: rest => json.setObjVal! field (clear (json.getObjValD field) rest)
      (clear json path).compress
    | .error _ => ""
  let compilerless := !(Program.link (noCompiler libText ["provenance"])
    (noCompiler contract ["provenance", "library"])).toBool
  let refused := shared ++ [("link refuses a provenance without a compiler", compilerless)] ++ [
    (s!"link refuses a library with another ingot", (Program.link libText contract).toBool &&
      !(Program.link other contract).toBool),
    (s!"link refuses a library entry that refers to the contract's", unclosed != libText &&
      !(Program.link unclosed contract).toBool)]
  pure (("fe_library fixtures/library.json", library == Fe.Proofs.lib) :: bytecode ::
    refused ++ programs ++ sources)

end Tests
