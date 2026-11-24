import FeSpecProofs.Programs.Erc20
import FeSpecProofs.EntryLemmas
import Fe.Sem.Contract

/-!
# FeERC20: arm entries on a generic host

`armEntry` of an arm: the non-payable check, `decode_runtime_args` (which reads the calldata size
and checks the message's head, empty for `TotalSupply`), the body, and
`<Evm as ContractHost>::return_value<Sol, u256>`: a fresh 32-byte buffer (`alloc`, zeroed), the
ABI word written into it, and `return_data` of it.  The golden model's `recv_TotalSupply_entry`
does the same host operations (`nonPayable`, `decode_runtime_args_Evm_Sol_TotalSupply`,
`recv_TotalSupply`, `Evm_return_value_Sol_u256`); it is the shape of FeScalarStore's `get`
entry (`FeSpecProofs/ScalarStore.lean`, `Shallow.getEntry`) at slot 2.

* `totalSupply_entry_spec`: the `totalSupply()` entry is `Shallow.totalSupplyEntry`.
-/

namespace Fe.Proofs.ERC20

open Fe.IR Fe.Sem Fe.Host

variable {ρ σ : Type}

/-- The entry plan of the `totalSupply` arm. -/
def totalSupplyPlan : ArmPlan := erc20.contract.runtime.arms[5]!

theorem totalSupplyPlan_eq : totalSupplyPlan =
    { name := "recv_TotalSupply", func := erc20.fn.«erc20::FeERC20::recv0::arm5».id,
      payable := false, fallback := false, selector := some 404098525,
      signature := some "totalSupply()", argsTy := erc20.ty.«erc20::Erc20Msg::TotalSupply».id,
      argFields := #[], decode := some erc20.fn.«core::contracts::decode_runtime_args<std::evm::effects::Evm, std::abi::sol::Sol, erc20::Erc20Msg::TotalSupply>».id,
      retTy := some lib.ty.«u256».id, returnValue := some lib.fn.«<std::evm::effects::Evm as core::contracts::ContractHost>::return_value<std::abi::sol::Sol, u256>».id,
      effects := #[{
        provider := 0, ty := erc20.ty.«erc20::TokenStore».id,
        source := ProviderSource.contractField 0 }] } := rfl

set_option maxRecDepth 100000 in
/-- The root object `Evm`: a struct of the empty `Private` seal. -/
theorem emptyValue_evm :
    (emptyValue erc20 118 lib.ty.«std::evm::effects::Evm».id : InterpM ρ σ Value) = pure (.agg #[.agg #[]]) := by
  simp only [emptyValue, typeInfo, fe_prog, expectSome_some, pure_bind, List.mapM_toArray,
    List.mapM_cons, List.mapM_nil, map_pure, bind_pure_comp]

namespace Shallow

/-- The `totalSupply` arm's entry as host operations. -/
def totalSupplyEntry (host : Host ρ σ) {α : Type} : Fe.M ρ σ α := do
  let callValue ← host.ctx .callValue
  if callValue ≠ 0 then Fe.M.revert .empty else
  let _callDataSize ← host.ctx .callDataSize
  let supply ← host.sload 2
  let buffer ← host.alloc 32
  host.memWrite (buffer % 2 ^ 256) ⟨Array.replicate 32 0⟩
  host.memWrite (buffer % 2 ^ 256) (natBytes (supply % 2 ^ 256) 32)
  let data ← host.memRead (buffer % 2 ^ 256) 32
  Fe.M.stop data

end Shallow

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- The entry of the `totalSupply` arm on any host is `Shallow.totalSupplyEntry`. -/
theorem totalSupply_entry_spec (host : Host ρ σ) (s : InterpState) :
    ((armEntry erc20 host totalSupplyPlan).run s).run = Shallow.totalSupplyEntry host := by
  rw [totalSupplyPlan_eq]
  fe_simp [armEntry, nonPayable, Shallow.totalSupplyEntry]
  apply bind_congr; intro cv
  by_cases hcv : cv = 0
  · fe_simp [hcv, rootObject, emptyValue_evm, callFunc]
    fe_run
    apply bind_congr; intro size
    fe_run
    fe_simp [entryEffects, fieldRef, callFunc]
    fe_run [placementLane, loadState_int erc20 host _ .storage 2 lib.ty.«u256».id lib.ty.«u256» 256 false
      (by simp only [fe_prog]) (by simp only [fe_prog]), stateRead]
    apply bind_congr; intro w
    fe_run [Nat.mod_mod]
    apply bind_congr; intro p
    fe_run [Nat.mod_mod]
    apply bind_congr; intro u
    fe_run [Nat.mod_mod, storeBytes_int erc20 host _ lib.ty.«u256».id lib.ty.«u256» 256 false ⟨32, none⟩
      (by simp only [fe_prog]) rfl rfl]
    have e1 : ∀ p : Nat, (p % 115792089237316195423570985008687907853269984665640564039457584007913129639936 + 0) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = p % 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
      intro p; omega
    simp only [e1]
    apply bind_congr; intro u2
    fe_run [Nat.mod_mod]
    apply bind_congr; intro d
    fe_run [Nat.mod_mod, halt]
  · fe_simp [hcv]

end Fe.Proofs.ERC20
