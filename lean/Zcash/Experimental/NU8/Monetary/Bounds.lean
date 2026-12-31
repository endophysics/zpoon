module

public import Zcash.Experimental.NU8.Monetary.History
public import Zcash.Chain.Historical.SeedProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Chain Zcash.Chain.Historical
open Zcash.Validation.Historical (sourceBlockSubsidy)
open Zcash.Chain.Historical.Monetary (Inventory OpeningLookup)

/-- Relative noninflation permits any certified signed cut discrepancy. -/
theorem AccountingResult.relativeBound {cut initial tip live skipped loss seed bound}
    (h : AccountingResult cut initial tip live skipped loss seed)
    (initialBound : assetValue cut initial ≤ bound) :
    assetValue tip live ≤ bound + scheduled cut tip + seed := by
  have exactValue := h.exactAssets
  have skipped := h.skippedNonnegative
  rw [h.lossZero,Int.add_zero] at exactValue
  omega

/-- The signed discrepancies carry over independently of the seed audit. -/
theorem AccountingResult.deficit {cut initial tip live skipped loss seed}
    (h : AccountingResult cut initial tip live skipped loss seed) :
    ledgerDeficit tip live = ledgerDeficit cut initial + skipped := h.coordinates.deficit

/-- An absolute scheduled-only bound additionally needs seed backing on
this very certified predecessor and a nonnegative initial deficit. No
proof of the insecure historical prefix's issuance is inferred. -/
theorem absoluteBound {m p base notes witnesses subsequent past edges atActivation choice recent tip live g k}
    (cut : Historical.Monetary.CertifiedCut (Selection.primitives m) p base notes witnesses)
    (historical : Prefix m p base notes witnesses subsequent past edges atActivation)
    (activation : AtActivation past)
    (modern : InventoryHistory (p := p) m past atActivation choice
      (Historical.Monetary.cutAuthority notes witnesses subsequent)
      (historic := historical.openingAt) recent tip live)
    (seed : Seed.Certificate g (Seed.entries past) past.state k)
    (noExcess : 0 ≤ Historical.Monetary.ledgerDeficit base.state (Inventory.initial notes)) :
    assetValue tip live ≤ scheduledTotal (sourceBlockSubsidy tip.profile.consensus) tip.height := by
  have old := historical.accounting cut
  have current := modern.accounting
  have deficit := old.deficit
  simp only [ledgerDeficit_embed,Historical.Monetary.ledgerDeficit] at deficit noExcess
  have skipped := old.skippedNonnegative
  have modernSkip := current.skippedNonnegative
  have value := current.issuance
  have supply := seed.logical_supply
  rw [activation.storedReserve] at supply
  have deployment : tip.profile = past.state.profile := current.profile
  rw [deployment]
  unfold scheduled at value
  change assetValue tip live + modernSkipped recent = assetValue (Acceptance.embed past.state) atActivation +
    (scheduledTotal (sourceBlockSubsidy past.state.profile.consensus) tip.height -
      scheduledTotal (sourceBlockSubsidy past.state.profile.consensus) past.state.height) at value
  rw [assetValue_embed] at value
  omega

/-- All opened and physical contributions are nonnegative on a modern tip.
The admissible signed ranges are retained for each installed public pool,
both lockboxes, the public issued amount and the stored reserve. -/
theorem InventoryHistory.ranges {m p past initial choice authority first rest tip live}
    {historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash}
    (h : InventoryHistory (p := p) m past initial choice authority (historic := historic) (first :: rest) tip live) :
    Fees.IssuedRange tip.profile.consensus tip.balances ∧
      Zcash.Accounting.Historical.NsmMoneyRange tip.profile.consensus.subsidy.maxMoney tip.nsmValueBalance ∧
      0 ≤ assetValue tip live := by
  cases h with
  | next _ step _ =>
    have bounds := transition_ranges step
    refine ⟨step.writes.profile.symm ▸ bounds.1,step.writes.profile.symm ▸ bounds.2,?_⟩
    have coins := transition_typedCoinValue_nonneg step
    obtain ⟨physical,deferred,fdldf,_⟩ := bounds.1
    have sprout := physical.2.1.1
    have reserve := bounds.2.1
    simp only [Acceptance.State.balances] at sprout deferred fdldf
    have d := deferred.1
    have f := fdldf.1
    unfold assetValue
    omega

end Zcash.Experimental.NU8.Monetary
