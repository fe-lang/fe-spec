import FeSpecProofs.Programs.Erc20
import FeSpecProofs.EntryLemmas

/-!
# FeERC20: the arm bodies on a generic host

`tests/fixtures/erc20.fe`: `struct TokenStore { balances: StorageMap<Address, u256>,
allowances: StorageMap<Address, StorageMap<Address, u256>>, total_supply: u256 }`, the contract
field `store: TokenStore` at slot 0.  Each arm body takes the field as an effect argument, the
storage reference the entry code passes.

* `totalSupply_spec`: `store.total_supply` is one `sload` of slot 2.
* `balanceOf_spec`: `store.balances[owner]` is an `sload` of the slot
  `keccak256(owner ‖ 0)` (`Shallow.mappingSlot`), the host's `keccak256` of the 64 bytes
  `std::evm::layout::mapping_slot` writes to fresh memory.
* `allowance_spec`: `store.allowances[owner][spender]` is an `sload` of
  `keccak256(spender ‖ keccak256(owner ‖ 1))`, Solidity's nested mapping slot.
-/

namespace Fe.Proofs.ERC20

open Fe.IR Fe.Sem Fe.Host

variable {ρ σ : Type}

/-- Where the entry code puts the contract field `store` (a `TokenStore`): slot 0 of storage.
    Its fields are at slots 0 (`balances`), 1 (`allowances`) and 2 (`total_supply`), the
    golden model's `Layout.TokenStore`. -/
def storeRef : Ref := .host .storage 0 none

example : erc20.fn.«erc20::FeERC20::recv0::arm5».name = "recv arm 5 of recv block 0 of contract `FeERC20`" := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `TotalSupply -> u256 uses (store) { store.total_supply }` (`recv0::arm5`): one `sload` of
    slot 2, read as a `u256`; the golden model's `recv_TotalSupply` is
    `load Field.store.total_supply`. -/
theorem totalSupply_spec (host : Host ρ σ) (s : InterpState) :
    (callFunc erc20 host erc20.fn.«erc20::FeERC20::recv0::arm5».id #[] #[(0, storeRef)]).result s =
      (fun w => .ok (Value.int ((w % 2 ^ 256 : Nat) : Int))) <$> host.sload 2 := by
  fe_simp [InterpM.result, callFunc, storeRef]
  fe_run [placementLane, loadState_int erc20 host _ .storage 2 lib.ty.«u256».id lib.ty.«u256» 256 false
    (by simp only [fe_prog]) (by simp only [fe_prog]), stateRead]
  rw [map_bind, map_eq_pure_bind]
  apply bind_congr; intro w
  fe_run [Nat.mod_mod]
  simp only [map_pure, Except.map]

namespace Shallow

/-- `std::evm::layout::mapping_slot<Address>(root, key)` (the golden model's
    `mapping_slot_Address`, which `StorageMap::locate` calls): a fresh 64-byte buffer
    (`MemBuffer::new_uninit`, not zeroed), the key's word at its start, the map's root slot
    after it, and the host's `keccak256` of the 64 bytes.  The result is Solidity's
    `keccak256(key ‖ slot)`. -/
def mappingSlot (host : Host ρ σ) (key root : Nat) : Fe.M ρ σ Nat := do
  let p ← host.alloc 64
  host.memWrite (p % 2 ^ 256) (natBytes key 32)
  host.memWrite ((p % 2 ^ 256 + 32) % 2 ^ 256) (natBytes root 32)
  let data ← host.memRead (p % 2 ^ 256) 64
  let h ← host.keccak256 data
  pure (h % 2 ^ 256)

end Shallow

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `BalanceOf { owner } -> u256 uses (store) { store.balances[owner] }` (`recv0::arm3`): the
    golden model's `StorageMap_locate_Address_u256 Field.store.balances 0 owner` and a `load`
    of the slot it gives, on any host. -/
theorem balanceOf_spec (host : Host ρ σ) (s : InterpState) (owner : Int) :
    (callFunc erc20 host erc20.fn.«erc20::FeERC20::recv0::arm3».id #[.agg #[.int owner]] #[(0, storeRef)]).result s =
      (fun w => .ok (Value.int ((w % 2 ^ 256 : Nat) : Int))) <$> (do
        let slot ← Shallow.mappingSlot host (owner % 2 ^ 256).toNat 0
        host.sload slot) := by
  fe_simp [InterpM.result, callFunc, storeRef, Shallow.mappingSlot]
  fe_run
  simp only [map_bind]
  apply bind_congr; intro p
  fe_run
  simp only [map_bind]
  apply bind_congr; intro u1
  apply bind_congr; intro u2
  apply bind_congr; intro d
  apply bind_congr; intro h
  fe_run [readForDrop, afterDropRead, lib.fn.«<core::ptr::MemBuffer as core::ops::Drop>::drop(own self)», List.range_succ, List.range_zero,
    List.singleton_append, List.append_assoc, List.filter_toArray', List.filter_cons,
    List.filter_nil, bne_self_eq_false, loadState_int erc20 host _ .storage _ lib.ty.«u256».id lib.ty.«u256» 256 false
    (by simp only [fe_prog]) (by simp only [fe_prog]), stateRead]
  rw [map_bind, map_eq_pure_bind]
  apply bind_congr; intro w
  fe_run [Nat.mod_mod]
  simp only [map_pure, Except.map]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- `Allowance { owner, spender } -> u256 uses (store) { store.allowances[owner][spender] }`
    (`recv0::arm4`): the golden model's `StorageMap_locate_Address_StorageMap_Address_u256` at
    slot 1 and `owner`, then `StorageMap_locate_Address_u256` at that slot and `spender`, and a
    `load`, on any host. -/
theorem allowance_spec (host : Host ρ σ) (s : InterpState) (owner spender : Int) :
    (callFunc erc20 host erc20.fn.«erc20::FeERC20::recv0::arm4».id #[.agg #[.int owner], .agg #[.int spender]] #[(0, storeRef)]).result s =
      (fun w => .ok (Value.int ((w % 2 ^ 256 : Nat) : Int))) <$> (do
        let inner ← Shallow.mappingSlot host (owner % 2 ^ 256).toNat 1
        let slot ← Shallow.mappingSlot host (spender % 2 ^ 256).toNat inner
        host.sload slot) := by
  fe_simp [InterpM.result, callFunc, storeRef, Shallow.mappingSlot]
  fe_run
  simp only [map_bind]
  apply bind_congr; intro p
  fe_run
  simp only [map_bind]
  apply bind_congr; intro u1
  apply bind_congr; intro u2
  apply bind_congr; intro d
  apply bind_congr; intro h
  fe_run [readForDrop, afterDropRead, lib.fn.«<core::ptr::MemBuffer as core::ops::Drop>::drop(own self)», List.range_succ, List.range_zero,
    List.singleton_append, List.append_assoc, List.filter_toArray', List.filter_cons,
    List.filter_nil, bne_self_eq_false]
  try simp only [map_bind]
  apply bind_congr; intro p2
  fe_run [readForDrop, afterDropRead, lib.fn.«<core::ptr::MemBuffer as core::ops::Drop>::drop(own self)», List.range_succ, List.range_zero,
    List.singleton_append, List.append_assoc, List.filter_toArray', List.filter_cons,
    List.filter_nil, bne_self_eq_false]
  try simp only [map_bind]
  apply bind_congr; intro u3
  apply bind_congr; intro u4
  apply bind_congr; intro d2
  apply bind_congr; intro h2
  fe_run [readForDrop, afterDropRead, lib.fn.«<core::ptr::MemBuffer as core::ops::Drop>::drop(own self)», List.range_succ, List.range_zero,
    List.singleton_append, List.append_assoc, List.filter_toArray', List.filter_cons,
    List.filter_nil, bne_self_eq_false, loadState_int erc20 host _ .storage _ lib.ty.«u256».id lib.ty.«u256» 256 false
    (by simp only [fe_prog]) (by simp only [fe_prog]), stateRead]
  rw [map_bind, map_eq_pure_bind]
  apply bind_congr; intro w
  fe_run [Nat.mod_mod]
  simp only [map_pure, Except.map]

end Fe.Proofs.ERC20
