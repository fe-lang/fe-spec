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
  /-- Internal to the machine, never the outcome of a run: the statement in progress needs the
      result of a call of `func` on `args` (`Fe.Sem.callFor`); the machine makes the call and
      does the statement again. -/
  | pendingCall (func : Nat) (args : Array Value)
  /-- A run bounded by `InterpState.fuel` did not finish: not an outcome of the program. -/
  | outOfFuel
  deriving Repr, BEq, Inhabited

/-- The interpreter's state: the cells that hold frame-local roots, by number.  A cell holds
    nothing before its root is initialized. -/
structure InterpState where
  cells : Array (Option Value) := #[]
  /-- The calls the statement in progress has made so far (`Fe.Sem.callFor`). -/
  calls : Nat := 0
  /-- A bound on the steps of each call the entry code makes, for tools that must finish; none
      for the semantics proper. -/
  fuel : Option Nat := none
  deriving Repr, Inhabited

abbrev InterpM (ρ σ : Type) := StateT InterpState (ExceptT SpecError (Fe.M ρ σ))

variable {ρ σ α : Type}

/-- A host operation, in the interpreter. -/
def liftHost (m : Fe.M ρ σ α) : InterpM ρ σ α :=
  fun s => ExceptT.mk ((fun a => Except.ok (a, s)) <$> m)

section
variable {m : Type → Type} [Monad m] [MonadExceptOf SpecError m]

def unsupported (what : String) : m α := throwThe SpecError (.unsupported what)

def malformed (what : String) : m α := throwThe SpecError (.malformed what)

/-- A step that a well-formed program always makes. -/
def expect (e : Except String α) : m α :=
  match e with
  | .ok a => pure a
  | .error what => malformed what

def expectSome (what : String) : Option α → m α
  | some a => pure a
  | none => malformed what

/-- The pairs of `a` and `b`, which a well-formed program gives the same number of parts. -/
def zipExact {β : Type} (what : String) (a : Array α) (b : Array β) : m (Array (α × β)) :=
  if a.size == b.size then pure (a.zip b)
  else malformed s!"{what}: {a.size} parts against {b.size}"

end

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

/-- Write `x` at `path` of cell `id`.  A cell that holds nothing yet takes only a whole
    value: the verifier allows a store into an uninitialized place only to a whole local slot
    (`verify_mutation`'s `allow_local_initialization`), and definite assignment rejects a
    field-by-field initialization. -/
def writeCell (id : Nat) (path : List CellStep) (x : Value) : InterpM ρ σ Unit := do
  let s ← get
  if h : id < s.cells.size then
    match s.cells[id] with
    | some v =>
      let v ← expect (v.set path x)
      set { s with cells := s.cells.set id (some v) h }
    | none =>
      if path.isEmpty then set { s with cells := s.cells.set id (some x) h }
      else malformed s!"write into a part of cell {id} before it is initialized"
  else malformed s!"no cell {id}"

end Fe.Sem
