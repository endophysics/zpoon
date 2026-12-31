module

import Zcash.Chain.Historical.Monetary.ActiveSprout

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Monetary
open Zcash.Validation.Historical

private def balance (state : State) (amount : Int) : State :=
  { state with sprout := { state.sprout with valueBalance := amount } }

private def holding (tag : TaggedLeaf) (amount : UInt64) : SproutHolding :=
  ⟨tag, ⟨0, amount, 0, 0⟩⟩

-- A five-unit withdrawal leaves change, and the negative inherited
-- discrepancy is still outside the opened assets after the freeze. This
-- exercises inventory arithmetic, not proof-system or worker execution.
example (state : State) (inventory : Inventory) (input change : TaggedLeaf) :
    let before := balance state 9
    let live := balance state 4
    let frozen := balance live 4
    let atCut : SproutInventory := [holding input 13]
    let atFreeze : SproutInventory := [holding change 8]
    openedAssetValue before inventory atCut - openedAssetValue frozen inventory atFreeze = 5 ∧
      FrozenSproutBoundary frozen atFreeze (-4) ∧
      assetValue frozen inventory = openedAssetValue frozen inventory atFreeze - 4 := by
  dsimp only
  have atCut : FrozenSproutBoundary (balance state 9) [holding input 13] (-4) := by
    change (9 : Int) = 13 - 4
    decide
  have agreement : OpenedAgreement (balance state 9) inventory [holding input 13]
      (balance state 4) inventory [holding change 8] 0 := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [balance, utxoValue]
    · simp [balance]
    · simp [balance]
    · simp [balance]
    · change (8 : Int) - 13 = 4 - 9
      decide
  have frozen := (agreement.boundary atCut).transport (after := balance (balance state 4) 4) rfl
  have projected := frozen.assetProjection inventory
  have projectedCut := atCut.assetProjection inventory
  have withdrawn : assetValue (balance state 9) inventory - assetValue (balance (balance state 4) 4) inventory = 5 := by
    simp only [assetValue, balance, utxoValue]
    omega
  exact ⟨by omega, frozen, by omega⟩

-- A genuine source occurrence with a fixed unspent opening cannot be
-- omitted from a complete inventory, whatever the public pool amount.
example {primitives notes witnesses} {base : Path} {tag : TaggedLeaf}
    {cutOpenings : SproutInventory.CutOpenings} {opening : SproutInventory.CutOpening}
    (created : tag.Created base) (selected : cutOpenings tag = some opening)
    (unspent : base.state.sprout.nullifiers[opening.nullifier]? = none) :
    ¬ CompleteOpenedCut primitives base notes witnesses [] cutOpenings := by
  intro complete
  obtain ⟨actual, chosen, live⟩ := complete.sproutLive created
  have same := Option.some.inj (chosen.symm.trans selected)
  exact List.not_mem_nil (live.mpr (same.symm ▸ unspent))
