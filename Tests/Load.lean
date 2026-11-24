import Tests.Support
import Proofs.Programs.ScalarStore
import Proofs.Programs.Ints
import Proofs.Programs.Enums
import Proofs.Programs.Loops
import Proofs.Programs.LaneHolds
import Proofs.Programs.Erc20

/-!
# The loader against the runtime reader

Each program `fe_program` loads at elaboration time equals what `Program.ofJson` reads from the
same file at run time.
-/

namespace Tests

open Fe.IR

/-- For each fixture, whether the loaded constant equals the runtime reader's program. -/
def loadChecks : IO (List (String × Bool)) := do
  let loaded : List (String × Program) := [
    ("fixtures/scalar_store.json", Fe.Proofs.scalarStore), ("fixtures/ints.json", Fe.Proofs.ints),
    ("fixtures/enums.json", Fe.Proofs.enums), ("fixtures/loops.json", Fe.Proofs.loops),
    ("fixtures/lane_holds.json", Fe.Proofs.laneHolds), ("fixtures/erc20.json", Fe.Proofs.erc20)]
  loaded.mapM fun (path, prog) => do
    pure (s!"fe_program {path}", (← loadProgram path) == prog)

end Tests
