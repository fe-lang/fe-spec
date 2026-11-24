import Fe.Sem.Theory.StmtPreservation.Monad

/-!
# A store the invariant does not survive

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

end Fe.Sem
