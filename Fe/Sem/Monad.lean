import Fe.Host.Host
import Fe.Sem.Value
import Fe.Sem.Int

/-!
# The interpreter's monad

The interpreter runs in `InterpM ρ σ`: the host's model monad `Fe.M ρ σ`, under the
interpreter's own failures (`SpecError`) and its own state (the cells).

* A Fe outcome is an `Exit σ` of `Fe.M` (revert, panic, static, trap, oob, a successful halt
  with the host world), or a result.
* A `SpecError` is the specification giving up: a construct it does not define yet
  (`unsupported`), or a program that breaks the IR's invariants (`malformed`).  It is a layer
  of its own, so that it can never be mistaken for a Fe revert or panic.

`InterpM` is an `abbrev`, so that `partial_fixpoint` finds the order of its monad.
-/

namespace Fe.Sem

open Fe.IR Fe.Host

inductive SpecError where
  | unsupported (what : String)
  | malformed (what : String)
  deriving Repr, BEq, Inhabited

/-- The interpreter's state: the cells that hold frame-local roots, by number.  A cell holds
    nothing before its root is initialized. -/
structure InterpState where
  cells : Array (Option Value) := #[]
  deriving Repr, Inhabited

abbrev InterpM (ρ σ : Type) := StateT InterpState (ExceptT SpecError (Fe.M ρ σ))

variable {ρ σ α : Type}

/-- A host operation, in the interpreter. -/
def liftHost (m : Fe.M ρ σ α) : InterpM ρ σ α :=
  fun s => ExceptT.mk ((fun a => Except.ok (a, s)) <$> m)

def unsupported (what : String) : InterpM ρ σ α := throwThe SpecError (.unsupported what)

def malformed (what : String) : InterpM ρ σ α := throwThe SpecError (.malformed what)

/-- A step that a well-formed program always makes. -/
def expect (e : Except String α) : InterpM ρ σ α :=
  match e with
  | .ok a => pure a
  | .error what => malformed what

def expectSome (what : String) : Option α → InterpM ρ σ α
  | some a => pure a
  | none => malformed what

/-- An arithmetic failure, as the exit it is. -/
def liftOp (r : OpResult α) : InterpM ρ σ α :=
  match r with
  | .ok a => pure a
  | .error (.panic code) => liftHost (Fe.M.panic code)
  | .error .revertEmpty => liftHost (Fe.M.revert ByteArray.empty)

def newCell (v : Option Value) : InterpM ρ σ Nat := do
  let s ← get
  set { s with cells := s.cells.push v }
  pure s.cells.size

def readCell (id : Nat) (path : List CellStep) : InterpM ρ σ Value := do
  match (← get).cells[id]? with
  | some (some v) => expect (v.get path)
  | some none => malformed s!"read of cell {id} before it is initialized"
  | none => malformed s!"no cell {id}"

def writeCell (id : Nat) (path : List CellStep) (x : Value) : InterpM ρ σ Unit := do
  let s ← get
  match s.cells[id]? with
  | some (some v) =>
    let v ← expect (v.set path x)
    set { s with cells := s.cells.set! id (some v) }
  | some none =>
    if path.isEmpty then set { s with cells := s.cells.set! id (some x) }
    else malformed s!"write into a part of cell {id} before it is initialized"
  | none => malformed s!"no cell {id}"

end Fe.Sem
