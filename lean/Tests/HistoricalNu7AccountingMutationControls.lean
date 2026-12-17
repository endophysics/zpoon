module

public import Tests.HistoricalNu7AccountingMutationFixtures

@[expose] public section

namespace Tests.HistoricalNu7AccountingMutationControls

open Zcash.Validation.Historical
open Tests.HistoricalNu7AccountingMutationFixtures

/-! Baseline refutations for the exact source predicates made true by the
isolated accounting mutations. -/

theorem fee_partition_rounding_is_rejected :
    ¬ sourceNsmFeeContribution countermodelConsensus countermodelHeight 2 = 0 := by
  decide

theorem current_fee_reissuance_is_rejected :
    ¬ sourceNextNsmValueBalance countermodelConsensus countermodelHeight 10_000_000_000 4 =
      10_000_000_000 := by
  decide

theorem positive_coefficient_is_rejected :
    ¬ sourceAdditionalBlockSubsidy coefficientCountermodelConsensus countermodelHeight 10_000_000_000 = 1_376 := by
  decide

theorem public_configured_coefficient_mixup_is_rejected :
    ¬ sourceAdditionalBlockSubsidy configuredCoefficientCountermodelConsensus countermodelHeight
      10_000_000_000 = 1_375 := by
  decide

theorem reserve_identity_is_rejected :
    ¬ sourceNextNsmValueBalance countermodelConsensus countermodelHeight 1 0 = 1 := by
  decide

end Tests.HistoricalNu7AccountingMutationControls
