import Fe.Sem.Theory.StmtPreservation.Basic
import Fe.Sem.Theory.StmtPreservation.Monad

/-!
# The two states the old invariant did not survive a step from, under the store typing

Both were found against the invariant that typed a reference into a cell by what the cell held
now (before `1540638`).  With the store typing (`InterpState.tys`, `refHasType` by `cellPathTy`),
both are settled.

1. *Two types for one cell.*  A local slot of type `u256` holds `3`, and the frame's value
   `v0 : mut u8` is a reference to it.  A store of `300 : u256` into the slot (the work item a
   `Store` statement makes) left `v0` reaching `300`, no `u8`.  Now the state before the step is
   ill-typed whatever type the store typing gives the cell (`ceBefore_untyped`): the root needs
   the cell to be a `u256`, the reference a `u8`.  The step itself is unchanged (`ceStep`).

2. *A borrow the fuel did not survive.*  A reference typed at `typeFuel` became an access value
   typed only at `typeFuel - 1`.  References are now typed without fuel, and the borrow's result
   `v0` is typed by the very check the walk's place was (`fuelBefore_typed`,
   `fuelAfter_typed`, `fuelStep`, on a table with an array type for the cell, so that a
   reference into its elements has a type).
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

/-- Whatever type the cell has, the state before the store is ill-typed. -/
theorem ceBefore_untyped (ty : TypeId) :
    Machine.violation ceProg { cells := #[some (.int 3)], tys := #[ty] } ceBefore ≠ none := by
  intro h
  obtain ⟨-, hfr⟩ := (violation_eq_none _ _ _).1 h
  have hok := hfr ceFrame (by simp [ceBefore])
  have hroot := hok.roots 0 (.cell 0 []) _ rfl rfl
  have henv := hok.env 0 _ _ rfl rfl
  simp [refHasType, cellPathTy, ceBody, ceFrame, ceProg, typeFuel, hasType, ceTy] at hroot henv
  rw [hroot] at henv
  exact absurd henv (by decide)

theorem ceStep (host : Host ρ σ) (r : ρ) (s : σ) :
    RunsTo (step ceProg host ceBefore) { cells := #[some (.int 3)], tys := #[1] } r s
      (.inl ceAfter) { cells := #[some (.int 300)], tys := #[1] } s := by
  rfl

/-! ## A borrow

The cell is an array of four `t0 = mut t0` references into itself; the borrow of its element 0
defines `v0 : t0`.  Before and after are well-typed.
-/

def fuelProg : Program :=
  { ceProg with types := #[ceTy "mut t0" (.capability .«mut» 0), ceTy "u8" (.int 8 false),
      ceTy "[t0; 4]" (.array 0 4)] }

def fuelCells : Array (Option Value) :=
  #[some (.agg #[.ref (.cell 0 [.index 1]), .ref (.cell 0 [.index 2]), .ref (.cell 0 [.index 3]),
    .ref (.cell 0 [.index 0])])]

def fuelTys : Array TypeId := #[2]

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

theorem fuelBefore_typed :
    Machine.violation fuelProg { cells := fuelCells, tys := fuelTys } fuelBefore = none := by
  decide +kernel
theorem fuelAfter_typed :
    Machine.violation fuelProg { cells := fuelCells, tys := fuelTys } fuelAfter = none := by
  decide +kernel

theorem fuelStep (host : Host ρ σ) (r : ρ) (s : σ) :
    RunsTo (step fuelProg host fuelBefore) { cells := fuelCells, tys := fuelTys } r s
      (.inl fuelAfter) { cells := fuelCells, tys := fuelTys } s := by
  rfl

end Fe.Sem
