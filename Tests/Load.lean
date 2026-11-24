import Tests.Support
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
  pure (("fe_library fixtures/library.json", library == Fe.Proofs.lib) :: programs)

end Tests
