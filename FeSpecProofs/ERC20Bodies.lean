import FeSpecProofs.Programs.Erc20
import FeSpecProofs.EntryLemmas

/-!
# FeERC20: the arm bodies on a generic host

`tests/fixtures/erc20.fe`: `struct TokenStore { balances: StorageMap<Address, u256>,
allowances: StorageMap<Address, StorageMap<Address, u256>>, total_supply: u256 }`, the contract
field `store: TokenStore` at slot 0.  Each arm body takes the field as an effect argument, the
storage reference the entry code passes.

* `totalSupply_spec`: `store.total_supply` is one `sload` of slot 2.
-/

namespace Fe.Proofs.ERC20

open Fe.IR Fe.Sem Fe.Host

variable {ρ σ : Type}

/-- Where the entry code puts the contract field `store` (a `TokenStore`): slot 0 of storage.
    Its fields are at slots 0 (`balances`), 1 (`allowances`) and 2 (`total_supply`), the
    golden model's `Layout.TokenStore`. -/
def storeRef : Ref := .host .storage 0 none

example : erc20.fn_15.name = "recv arm 5 of recv block 0 of contract `FeERC20`" := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `TotalSupply -> u256 uses (store) { store.total_supply }` (function 15): one `sload` of
    slot 2, read as a `u256`; the golden model's `recv_TotalSupply` is
    `load Field.store.total_supply`. -/
theorem totalSupply_spec (host : Host ρ σ) (s : InterpState) :
    (callFunc erc20 host 15 #[] #[(0, storeRef)]).result s =
      (fun w => .ok (Value.int ((w % 2 ^ 256 : Nat) : Int))) <$> host.sload 2 := by
  fe_simp [InterpM.result, callFunc, storeRef]
  fe_run [placementLane, loadState_int erc20 host 66 .storage 2 3 erc20.ty_3 256 false
    (by simp only [fe_prog]) (by simp only [fe_prog]), stateRead]
  rw [map_bind, map_eq_pure_bind]
  apply bind_congr; intro w
  fe_run [Nat.mod_mod]
  simp only [map_pure, Except.map]

end Fe.Proofs.ERC20
