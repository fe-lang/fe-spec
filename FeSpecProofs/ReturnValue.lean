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
  lib.fn.«<std::evm::effects::Evm as core::contracts::ContractHost>::return_value<std::abi::sol::Sol, u256>(mut self)».id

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
    (cell `c`, which the call does not read), in any program that extends the library: a 32-byte
    buffer, zeroed, then `x` big-endian, read back and returned. -/
theorem returnValue_u256_spec (prog : Program) (h : lib.Extends prog) (host : Host ρ σ)
    (c x : Nat) (s : InterpState) :
    ((callFunc prog host returnValueU256 #[.ref (.cell c []), .int (x : Int)]).run s).run =
      ((do
        let buffer ← host.alloc 32
        host.memWrite (buffer % 2 ^ 256) ⟨Array.replicate 32 0⟩
        host.memWrite (buffer % 2 ^ 256) (natBytes (x % 2 ^ 256) 32)
        let data ← host.memRead (buffer % 2 ^ 256) 32
        Fe.M.stop data) : Fe.M ρ σ (Except SpecError (Value × InterpState))) := by
  fe_simp [callFunc, h]
  fe_run [h]
  apply bind_congr; intro p
  fe_run [h, Nat.mod_mod]
  apply bind_congr; intro u
  fe_run [h, Nat.mod_mod, storeBytes_int prog host _ lib.ty.«u256».id lib.ty.«u256» 256 false
    ⟨32, none⟩ (by simp only [fe_prog, h]) rfl rfl]
  have e1 : ∀ p : Nat, (p % 2 ^ 256 + 0) % 2 ^ 256 = p % 2 ^ 256 := by intro p; omega
  simp only [e1]
  apply bind_congr; intro u2
  fe_run [h, Nat.mod_mod]
  apply bind_congr; intro d
  fe_run [h, Nat.mod_mod, halt]

end Fe.Proofs
