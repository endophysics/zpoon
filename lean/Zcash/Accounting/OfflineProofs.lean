module

public import Zcash.Accounting.OfflineExec

@[expose] public section

namespace Zcash.Accounting.Offline

/-- The total subsidy checker succeeds exactly for the independently stated NSM equation. -/
theorem checkSubsidy_true_iff (height : Nat) (context : SubsidyContext) :
    checkSubsidy height context = true ↔ SubsidyAccepted height context := by
  simp [checkSubsidy]

/-- The configured schedule takes the post-Blossom half subsidy at height one. -/
theorem postBlossom_subsidy_example : scheduledBlockSubsidy 1 = 625_000_000 := by
  decide

/-- NU7 uses its additional factor-of-three scheduled subsidy division. -/
theorem nu7_scheduled_subsidy_example : scheduledBlockSubsidy 100 = 208_333_333 := by
  decide

/-- The configured NSM seed and reissuance coefficient take effect at the NU7 deployment height. -/
theorem nsm_deployment_examples :
    nsmSeed 100 = 1_000_000_000_000 ∧ nsmFractionNumerator 100 = 8_022_777 ∧
      additionalBlockSubsidy 100 0 = 802_277_700 := by
  decide

/-- Fee rounding favors the miner exactly as Zebra's quotient/remainder calculation specifies. -/
theorem nsm_fee_rounding_example :
    nsmFeeContribution 99 19 = 0 ∧ nsmFeeContribution 100 19 = 11 := by
  decide

end Zcash.Accounting.Offline
