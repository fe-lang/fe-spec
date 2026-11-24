import FeSpecProofs.ERC20Entries

/-!
# FeERC20: the runtime dispatcher on a generic host

`runtime` (`Fe/Sem/Contract.lean`) of FeERC20, which has no fallback arm: calldata shorter than
a selector reverts with no data, each of the six selectors goes to its arm's entry, any other
selector reverts with no data.  The golden model's `runtime` (`golden/erc20.lean`) tests the
same selectors.

* `dispatch_spec`: the dispatcher, with each arm's entry as `armEntry`.
* `runtime_spec`: the same with the `totalSupply()` entry as host operations
  (`Shallow.totalSupplyEntry`).
-/

namespace Fe.Proofs.ERC20

open Fe.IR Fe.Sem Fe.Host

variable {ρ σ : Type}

/-- The entry plan of arm `i`, in the order of `msg Erc20Msg`. -/
def armPlan (i : Nat) : ArmPlan := erc20.contract.runtime.arms[i]!

/-- FeERC20's runtime entry on any host: the selector picks the arm. -/
theorem dispatch_spec (host : Host ρ σ) (s : InterpState) :
    ((runtime erc20 host).run s).run = (do
      let size ← host.ctx .callDataSize
      if size < 4 then Fe.M.revert .empty else
      let word ← host.callDataRead 0 32
      let selector := bytesNat word / 2 ^ 224
      if selector = 0xa9059cbb then ((armEntry erc20 host (armPlan 0)).run s).run
      else if selector = 0x095ea7b3 then ((armEntry erc20 host (armPlan 1)).run s).run
      else if selector = 0x23b872dd then ((armEntry erc20 host (armPlan 2)).run s).run
      else if selector = 0x70a08231 then ((armEntry erc20 host (armPlan 3)).run s).run
      else if selector = 0xdd62ed3e then ((armEntry erc20 host (armPlan 4)).run s).run
      else if selector = 0x18160ddd then ((armEntry erc20 host totalSupplyPlan).run s).run
      else Fe.M.revert .empty) := by
  simp only [runtime, go_bind, go_liftHost, bind_assoc, pure_bind]
  apply bind_congr; intro size
  by_cases hsize : size < 4
  · simp [hsize, fe_prog, go_liftHost, Fe.M.revert, Fe.M.fail]
  · simp only [hsize, ite_false, go_bind, go_liftHost, bind_assoc, pure_bind]
    apply bind_congr; intro word
    generalize bytesNat word / 2 ^ 224 = sel
    by_cases h0 : sel = 0xa9059cbb
    · simp [h0, fe_prog, armPlan]
    by_cases h1 : sel = 0x095ea7b3
    · simp [h1, fe_prog, armPlan]
    by_cases h2 : sel = 0x23b872dd
    · simp [h2, fe_prog, armPlan]
    by_cases h3 : sel = 0x70a08231
    · simp [h3, fe_prog, armPlan]
    by_cases h4 : sel = 0xdd62ed3e
    · simp [h4, fe_prog, armPlan]
    by_cases h5 : sel = 0x18160ddd
    · simp [h5, fe_prog, totalSupplyPlan]
    have h0' := Ne.symm h0
    have h1' := Ne.symm h1
    have h2' := Ne.symm h2
    have h3' := Ne.symm h3
    have h4' := Ne.symm h4
    have h5' := Ne.symm h5
    simp [h0, h1, h2, h3, h4, h5, h0', h1', h2', h3', h4', h5', fe_prog, Fe.M.revert, Fe.M.fail]

/-- FeERC20's runtime entry on any host, with the `totalSupply()` entry as host operations. -/
theorem runtime_spec (host : Host ρ σ) (s : InterpState) :
    ((runtime erc20 host).run s).run = (do
      let size ← host.ctx .callDataSize
      if size < 4 then Fe.M.revert .empty else
      let word ← host.callDataRead 0 32
      let selector := bytesNat word / 2 ^ 224
      if selector = 0xa9059cbb then ((armEntry erc20 host (armPlan 0)).run s).run
      else if selector = 0x095ea7b3 then ((armEntry erc20 host (armPlan 1)).run s).run
      else if selector = 0x23b872dd then ((armEntry erc20 host (armPlan 2)).run s).run
      else if selector = 0x70a08231 then ((armEntry erc20 host (armPlan 3)).run s).run
      else if selector = 0xdd62ed3e then ((armEntry erc20 host (armPlan 4)).run s).run
      else if selector = 0x18160ddd then Shallow.totalSupplyEntry host
      else Fe.M.revert .empty) := by
  rw [dispatch_spec, totalSupply_entry_spec]

end Fe.Proofs.ERC20
