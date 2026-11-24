import Fe.Sem.Theory.StmtPreservation.Monad

/-!
# States the invariant does not survive a step from

`Machine.violation` types a reference into a cell by what the cell holds now, and records no type
for the cell.  So two references to one cell may claim different types, as long as the value the
cell holds has both: here a local slot of type `u256` holds `3`, and the frame's value `v0 : mut
u8` is a reference to it, of type `mut u8` since `3` fits `u8`.  A store of `300 : u256` into the
slot (the work item a `Store` statement makes) is well-typed by the invariant, and the step leaves
`v0` reaching `300`, no `u8`.

The state is not one a checked program reaches (the checker gives no `mut u8` into a `u256`), but
the invariant does not exclude it, so it is not inductive for stores into cells: preservation of a
cell store needs a type for every cell, and a reference into a cell to be of the type the cell's
type has at its path (a store typing), not of the type of what the cell holds.  The same holds of a
cell that holds nothing yet, which any reference into it is typed to.

The frame's body is not the program's: the invariant does not tie a frame to its function's body,
which is a second reason checker facts about the body do not follow from it.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

variable {ρ σ : Type}

/-- A type of the counterexample's program. -/
def ceTy (name : String) (kind : TyKind) : TypeInfo :=
  { name, kind, memory := none, storage := none, pinned := none, dynString := false,
    dropGlue := false, needsDrop := false, dropImpl := none }

def ceInitBody : Body :=
  { paramCount := 0, inputs := #[], values := #[], roots := #[],
    blocks := #[{ params := #[], statements := #[], terminator := .return none }], entry := 0,
    unsafeSplits := #[], drops := none, entries := #[], requirements := #[] }

def ceProg : Program :=
  { version := 0, target := { name := "evm", usizeBits := 256 },
    types := #[ceTy "u8" (.int 8 false), ceTy "u256" (.int 256 false), ceTy "mut u8" (.capability .«mut» 0),
      ceTy "()" (.tuple #[])],
    funcs := #[{ name := "init", mayReturn := true, kind := .body .«init» false false 3 ceInitBody }],
    contract := ⟨none, #[], 0, ⟨0, false, 3, #[], none, #[]⟩, default⟩ }

def ceBody : Body :=
  { ceInitBody with
    values := #[{ ty := 2, «mutable» := false, definition := .entryParam 0, name := none }],
    roots := #[{ kind := .localSlot none, ty := 1, space := .memory, «mutable» := true }] }

def ceFrame : Frame :=
  { func := 0, body := ceBody, block := 0, stmt := 0, env := #[some (.ref (.cell 0 []))],
    roots := #[some (.cell 0 [])], borrows := #[], pending := none, sessions := #[],
    work := [.walk (.cell 0 []) 1 [] (.store 1 (.int 300))] }

def ceBefore : Machine := { frames := [ceFrame] }
def ceAfter : Machine := { frames := [{ ceFrame with work := [.finish] }] }

theorem ceBefore_typed : Machine.violation ceProg #[some (.int 3)] ceBefore = none := by decide +kernel
theorem ceAfter_untyped : Machine.violation ceProg #[some (.int 300)] ceAfter ≠ none := by decide +kernel

theorem ceStep (host : Host ρ σ) (r : ρ) (s : σ) :
    RunsTo (step ceProg host ceBefore) { cells := #[some (.int 3)] } r s (.inl ceAfter)
      { cells := #[some (.int 300)] } s := by
  rfl

/-! ## A borrow the fuel does not survive

`typeFuel` is meant to be enough for any chain of references, but a reference typed at fuel
`typeFuel` need not be at `typeFuel - 1`, and a borrow turns a reference the invariant types at
`typeFuel` (a work item's place, `itemRefs`) into an access value, typed at `typeFuel` only if the
reference is at `typeFuel - 1`.  Here the type table is `t0 = mut t0` (which `checkTypeTable`
accepts: a capability contains no type) and `t1 = u8`; cell 0 holds `[&c0[1], &c0[2], &c0[3],
&c1]` and cell 1 nothing yet, so `typeFuel = 3 * 3 = 9`, and `&c0[0]` is a `t0` at fuel 9 and
not at 8.  A borrow of the place `c0[0]` (of type `t0`, defining `v0 : t0`) breaks the invariant.

The chain goes through cell 0 four times, through references into its parts, which nothing
excludes; `typeFuel`'s bound counts each cell once (and a capability costs two units of fuel).  A fuel-free typing (structural over the
value, with references typed by a store typing) has neither problem.
-/

def fuelProg : Program :=
  { ceProg with types := #[ceTy "mut t0" (.capability .«mut» 0), ceTy "u8" (.int 8 false)] }

def fuelCells : Array (Option Value) :=
  #[some (.agg #[.ref (.cell 0 [.index 1]), .ref (.cell 0 [.index 2]), .ref (.cell 0 [.index 3]),
    .ref (.cell 1 [])]), none]

def fuelBody : Body :=
  { ceInitBody with
    values := #[{ ty := 0, «mutable» := false, definition := .entryParam 0, name := none }] }

def fuelFrame : Frame :=
  { func := 0, body := fuelBody, block := 0, stmt := 0, env := #[none], roots := #[],
    borrows := #[], pending := none, sessions := #[],
    work := [.walk (.cell 0 [.index 0]) 0 [] (.borrow 0 0 false)] }

def fuelBefore : Machine := { frames := [fuelFrame] }
def fuelAfter : Machine :=
  { frames := [{ fuelFrame with work := [.define 0 (.ref (.cell 0 [.index 0]))] }] }

theorem fuelBefore_typed : Machine.violation fuelProg fuelCells fuelBefore = none := by
  decide +kernel
theorem fuelAfter_untyped : Machine.violation fuelProg fuelCells fuelAfter ≠ none := by
  decide +kernel

theorem fuelStep (host : Host ρ σ) (r : ρ) (s : σ) :
    RunsTo (step fuelProg host fuelBefore) { cells := fuelCells } r s (.inl fuelAfter)
      { cells := fuelCells } s := by
  rfl

end Fe.Sem
