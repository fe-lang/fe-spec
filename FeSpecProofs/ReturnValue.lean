import FeSpecProofs.Programs.Library
import Fe.Sem.Lemmas.Tactic
import Fe.Sem.Contract

/-!
# The ABI return of a `u256`, once for every program

`<Evm as ContractHost>::return_value<Sol, u256>` is a library function: every contract linked
against the fixtures' library has it at the same index.  `returnValue_u256_spec` runs it once,
for any program that extends the library (`lib.Extends prog`), and FeScalarStore's `get` entry
and ERC20's `totalSupply` entry use that one theorem for their return.
-/

namespace Fe.Proofs

open Fe.IR Fe.Sem Fe.Host

variable {ρ σ : Type}

/-- The index of `<Evm as ContractHost>::return_value<Sol, u256>`. -/
abbrev returnValueU256 : FuncId :=
  lib.fn.«<std::evm::effects::Evm as core::contracts::ContractHost>::return_value<std::abi::sol::Sol, u256>».id

/-- A call of any function but `returnValueU256` unfolds to its run, so that `fe_simp` with this
    lemma leaves the calls of `returnValueU256` to `returnValue_u256_spec`. -/
theorem callFunc_ne_returnValue {prog : Program} {host : Host ρ σ} {func : FuncId}
    {args : Array Value} {effects : Array (Nat × Ref)} {runner : Runner ρ σ}
    (_ : func ≠ returnValueU256) :
    callFunc prog host func args effects runner =
      (do runner { frames := [← enter prog host func args effects] }) := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- Returning a `u256` word `x`, with the root object `Evm` the entry code passes by reference
    (cell `c`, which the call does not read), in any program that extends the library: halts with
    `x` as a 32-byte big-endian word (`return_word`). -/
theorem returnValue_u256_spec (prog : Program) (h : lib.Extends prog) (host : Host ρ σ)
    (c x : Nat) (s : InterpState) :
    ((callFunc prog host returnValueU256 #[.ref (.cell c []), .int (x : Int)]).run s).run =
      (Fe.M.stop (natBytes (x % 2 ^ 256) 32) :
        Fe.M ρ σ (Except SpecError (Value × InterpState))) := by
  fe_simp [callFunc, h]
  fe_run [h, halt]

end Fe.Proofs
