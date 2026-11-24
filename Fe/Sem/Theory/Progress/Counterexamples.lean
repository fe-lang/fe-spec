import Fe.Sem.Theory.Progress
import Fe.Host.Reference

/-!
# Checked programs that reach the specification's limits

Concrete witnesses for findings of `Fe/Sem/Theory/Progress.lean`: each program passes
`Program.check`, each machine satisfies `Machine.Invariant`, and one `step` of it fails.  C2, C3,
C17 and C18 fail with `SpecError.obligation` since `c181512` (they failed `malformed` before:
the findings that made the owner add the class); C20 (`castValue`'s fuel) still fails
`malformed`.  The machines are the ones `enter` makes for the program's `init` body, stepped to
the statement in question (stated directly, with the values the earlier statements define).
-/

namespace Fe.Sem.Counterexamples

open Fe.IR Fe.Host

/-- A type with no layout data. -/
def ty (name : String) (kind : TyKind) : TypeInfo :=
  { name, kind, memory := none, storage := none, pinned := none, dynString := false,
    dropGlue := false, needsDrop := false, dropImpl := none }

/-- `()`, `u8`, `enum E { A, B(u8) }`. -/
def types : Array TypeInfo := #[
  ty "()" (.tuple #[]),
  ty "u8" (.int 8 false),
  ty "E" (.enum #[⟨some "A", #[]⟩, ⟨some "B", #[1]⟩])]

/-- A program whose only function is the `init` body `body`, of result `()`. -/
def program (body : Body) : Program where
  version := 0
  target := ⟨"evm", 256⟩
  types := types
  funcs := #[{ name := "init", mayReturn := true, kind := .body .init false false 0 body }]
  contract := {
    name := some "C", fields := #[], codeSlotCount := 0,
    init := { func := 0, payable := true, argsTy := 0, argFields := #[], decode := none, effects := #[] },
    runtime := { rootProvider := none, arms := #[] } }

def body (values : Array ValueInfo) (roots : Array RootInfo) (blocks : Array Block) : Body where
  paramCount := 0
  inputs := #[]
  values := values
  roots := roots
  blocks := blocks
  entry := 0
  unsafeSplits := #[]
  drops := none
  entries := #[]
  requirements := #[]

def frame (b : Body) (stmt : Nat) (env : Array (Option Value)) (roots : Array (Option Ref)) : Frame :=
  { func := 0, body := b, block := 0, stmt, env, roots, borrows := #[], pending := none,
    sessions := #[] }

/-! ## C2: a variant's field projected from a value of another variant

```
v0 : E  := EnumMake E 0 []
v1 : u8 := ProjectValue v0 [VariantField 1 0]
return
```
-/

def c2Body : Body := body
  #[⟨2, false, .statement 0 0, none⟩, ⟨1, false, .statement 0 1, none⟩] #[]
  #[{ params := #[], terminator := .return none, statements := #[
      ⟨0, .define 0 (.enumMake 2 0 #[])⟩,
      ⟨1, .define 1 (.projectValue ⟨0, .copy⟩ #[.variantField 1 0])⟩] }]

/-- A check that succeeds. -/
theorem ok_of_matches {x : Except String Unit} (h : (x matches .ok ()) = true) : x = .ok () := by
  cases x <;> simp_all

/-- The parts of `Program.check` for a program of one `init` body, but `checkDefinedBeforeUse`:
    that one is a `while` loop, which elaborates to `repeatM`, a `partial` (opaque) definition,
    so neither the kernel nor a proof can unfold it (finding C1).  `#eval` gives `.ok ()` for each
    body below. -/
def CheckedButDefinedness (b : Body) : Prop :=
  (program b).types.zipIdx.forM (fun (info, i) => checkTypeInfo (program b) i info) = .ok () ∧
  checkTypeTable (program b) = .ok () ∧
  checkBody (program b) "init" b = .ok () ∧
  checkExecutable (program b) (program b).funcs[0]! b = .ok () ∧
  (BodyCtx.mk (program b) "init" (program b).funcs[0]! b).typing = .ok () ∧
  (BodyCtx.mk (program b) "init" (program b).funcs[0]! b).checkWellFormed = .ok ()

theorem c2_checked : CheckedButDefinedness c2Body :=
  ⟨ok_of_matches (by decide +kernel), ok_of_matches (by decide +kernel),
    ok_of_matches (by decide +kernel), ok_of_matches (by decide +kernel),
    ok_of_matches (by decide +kernel), ok_of_matches (by decide +kernel)⟩

def c2Machine : Machine := ⟨[frame c2Body 1 #[some (.variant 0 #[]), none] #[]]⟩

theorem c2_typed : (Machine.violation (program c2Body) {} c2Machine).isNone = true := by
  decide +kernel

/-- The step fails: "a value of variant 0 projected as variant 1". -/
theorem c2_obligation {ρ σ : Type} (host : Host ρ σ) (r : ρ) (s : σ) :
    ∃ o what, runI (step (program c2Body) host c2Machine) {} r s =
      some (.ok (.error (.obligation o what), s)) := ⟨_, _, rfl⟩

/-! ## C3: a local slot read before it is initialized

```
r0 : u8 (local slot, mutable)
v0 : u8 := Load r0
return
```
The frame is as `enter` makes it (`r0` a fresh cell holding nothing); two steps: the `Load` makes
its walk, the walk reads the cell.
-/

def c3Body : Body := body
  #[⟨1, false, .statement 0 0, none⟩]
  #[⟨.localSlot (some "x"), 1, .memory, true⟩]
  #[{ params := #[], terminator := .return none, statements := #[
      ⟨0, .define 0 (.load ⟨.root 0, #[], 1⟩ .copy)⟩] }]

theorem c3_checked : CheckedButDefinedness c3Body :=
  ⟨ok_of_matches (by decide +kernel), ok_of_matches (by decide +kernel),
    ok_of_matches (by decide +kernel), ok_of_matches (by decide +kernel),
    ok_of_matches (by decide +kernel), ok_of_matches (by decide +kernel)⟩

def c3Machine : Machine := ⟨[frame c3Body 0 #[none] #[some (.cell 0 [])]]⟩

def c3State : InterpState := ⟨#[none], #[1]⟩

theorem c3_typed : (Machine.violation (program c3Body) c3State c3Machine).isNone = true := by
  decide +kernel

/-- Two steps fail: "read of cell 0 before it is initialized". -/
theorem c3_obligation {ρ σ : Type} (host : Host ρ σ) (r : ρ) (s : σ) :
    ∃ o what, runI (runFuel (program c3Body) host 2 c3Machine) c3State r s =
      some (.ok (.error (.obligation o what), s)) := ⟨_, _, rfl⟩

/-! ## C17: a match that lists no case for the variant

```
block 0: v0 : E := EnumMake E 0 []; match v0 { 1 => block 1 }
block 1: return
```
-/

def c17Body : Body := body
  #[⟨2, false, .statement 0 0, none⟩] #[]
  #[{ params := #[], statements := #[⟨0, .define 0 (.enumMake 2 0 #[])⟩],
      terminator := .matchEnum ⟨0, .copy⟩ 2 #[⟨1, ⟨1, #[]⟩⟩] none },
    { params := #[], statements := #[], terminator := .return none }]

theorem c17_checked : CheckedButDefinedness c17Body :=
  ⟨ok_of_matches (by decide +kernel), ok_of_matches (by decide +kernel),
    ok_of_matches (by decide +kernel), ok_of_matches (by decide +kernel),
    ok_of_matches (by decide +kernel), ok_of_matches (by decide +kernel)⟩

def c17Machine : Machine := ⟨[frame c17Body 1 #[some (.variant 0 #[])] #[]]⟩

theorem c17_typed : (Machine.violation (program c17Body) {} c17Machine).isNone = true := by
  decide +kernel

/-- The step fails: "no case for variant 0". -/
theorem c17_obligation {ρ σ : Type} (host : Host ρ σ) (r : ρ) (s : σ) :
    ∃ o what, runI (step (program c17Body) host c17Machine) {} r s =
      some (.ok (.error (.obligation o what), s)) := ⟨_, _, rfl⟩

/-! ## C18: an `Unreachable` terminator reached -/

def c18Body : Body := body #[] #[] #[{ params := #[], statements := #[], terminator := .unreachable }]

theorem c18_checked : CheckedButDefinedness c18Body :=
  ⟨ok_of_matches (by decide +kernel), ok_of_matches (by decide +kernel),
    ok_of_matches (by decide +kernel), ok_of_matches (by decide +kernel),
    ok_of_matches (by decide +kernel), ok_of_matches (by decide +kernel)⟩

def c18Machine : Machine := ⟨[frame c18Body 0 #[] #[]]⟩

theorem c18_typed : (Machine.violation (program c18Body) {} c18Machine).isNone = true := by
  decide +kernel

theorem c18_obligation {ρ σ : Type} (host : Host ρ σ) (r : ρ) (s : σ) :
    ∃ o what, runI (step (program c18Body) host c18Machine) {} r s =
      some (.ok (.error (.obligation o what), s)) := ⟨_, _, rfl⟩

/-! ## No frame

`step` of the empty machine is `malformed`; since `2b18b17` the invariant rules the machine out
(`Machine.violation` checks the machine's shape). -/

theorem empty_malformed {ρ σ : Type} (prog : Program) (host : Host ρ σ) (st : InterpState) (r : ρ)
    (s : σ) : ∃ what, runI (step prog host ⟨[]⟩) st r s = some (.ok (.error (.malformed what), s)) :=
  ⟨_, rfl⟩

end Fe.Sem.Counterexamples

namespace Fe.Sem.Counterexamples

open Fe.IR

/-- Each counterexample machine satisfies the redesigned invariant (`Machine.Invariant`: no
    violation, and every frame runs the body of its function). -/
theorem frame_ofProgram (b : Body) (stmt : Nat) (env : Array (Option Value))
    (roots : Array (Option Ref)) : Frame.ofProgram (program b) 1024 (frame b stmt env roots) :=
  ⟨⟨_, .init, false, false, 0, rfl, rfl⟩, fun _ h => by simp [frame] at h⟩

theorem c2_invariant : Machine.Invariant (program c2Body) {} c2Machine :=
  ⟨Option.isNone_iff_eq_none.mp c2_typed, fun fr h => by
    simp [c2Machine] at h; subst h; exact frame_ofProgram _ _ _ _⟩

theorem c3_invariant : Machine.Invariant (program c3Body) c3State c3Machine :=
  ⟨Option.isNone_iff_eq_none.mp c3_typed, fun fr h => by
    simp [c3Machine] at h; subst h; exact frame_ofProgram _ _ _ _⟩

theorem c17_invariant : Machine.Invariant (program c17Body) {} c17Machine :=
  ⟨Option.isNone_iff_eq_none.mp c17_typed, fun fr h => by
    simp [c17Machine] at h; subst h; exact frame_ofProgram _ _ _ _⟩

theorem c18_invariant : Machine.Invariant (program c18Body) {} c18Machine :=
  ⟨Option.isNone_iff_eq_none.mp c18_typed, fun fr h => by
    simp [c18Machine] at h; subst h; exact frame_ofProgram _ _ _ _⟩

end Fe.Sem.Counterexamples

namespace Fe.Sem.Counterexamples

open Fe.IR

/-! ## Whole checks

Since `abc28e0` `checkDefinedBeforeUse` is a bounded loop, so the kernel runs all of
`Program.check`. -/

theorem c2_check : (program c2Body).check = .ok () := ok_of_matches (by decide +kernel)
theorem c3_check : (program c3Body).check = .ok () := ok_of_matches (by decide +kernel)
theorem c17_check : (program c17Body).check = .ok () := ok_of_matches (by decide +kernel)
theorem c18_check : (program c18Body).check = .ok () := ok_of_matches (by decide +kernel)

/-! ## C20: `castValue` runs out of fuel on a cast between nested newtypes

`castValue` peels the one-field products of the source type, then wraps those of the target
type, one fuel unit a layer, with fuel `types.size + 1`.  A cast of `N4 = N4(N3(N2(N1(u8))))`
to itself takes eight layers with a table of six types (fuel 7), and fails `malformed "type
nesting"`; `Verify.expr .scalarCast` accepts it (both are scalars through one-field products).
The fuel must cover both chains (`2 * (types.size + 1)`), or the cast peel and wrap in two
fuelled passes.

```
v0 : N4 := N4(N3(N2(N1(7))))
v1 : N4 := ScalarCast v0 N4
```
-/

def castTypes : Array TypeInfo := #[ty "()" (.tuple #[]), ty "u8" (.int 8 false),
  ty "N1" (.struct #[⟨some "x", 1⟩]), ty "N2" (.struct #[⟨some "x", 2⟩]),
  ty "N3" (.struct #[⟨some "x", 3⟩]), ty "N4" (.struct #[⟨some "x", 4⟩])]

def castBody : Body := body
  #[⟨5, false, .statement 0 0, none⟩, ⟨5, false, .statement 0 1, none⟩] #[]
  #[{ params := #[], terminator := .return none, statements := #[
      ⟨0, .define 0 (.const (.value (.struct 5 #[.struct 4 #[.struct 3 #[.struct 2 #[.int 1 ⟨7⟩]]]])))⟩,
      ⟨1, .define 1 (.scalarCast ⟨0, .copy⟩ 5)⟩] }]

def castProg : Program := { program castBody with types := castTypes }

def castMachine : Machine :=
  ⟨[frame castBody 1 #[some (.agg #[.agg #[.agg #[.agg #[.int 7]]]]), none] #[]]⟩

/- `castProg.check` evaluates to `.ok ()` (`#eval`), but the kernel's reduction of it gets stuck
   (in the constant's check, as far as I can tell: the programs above, which have no constant,
   reduce), so it is not stated as a theorem. -/

theorem cast_invariant : Machine.Invariant castProg {} castMachine :=
  ⟨Option.isNone_iff_eq_none.mp (by decide +kernel), fun fr h => by
    simp [castMachine] at h; subst h
    exact ⟨⟨_, .init, false, false, 0, rfl, rfl⟩, fun _ h => by simp [frame] at h⟩⟩

theorem cast_malformed :
    (match runI (step castProg Fe.Host.Reference.host castMachine) {} default default with
      | some (.ok (.error (.malformed _), _)) => true
      | _ => false) = true := by decide +kernel

end Fe.Sem.Counterexamples
