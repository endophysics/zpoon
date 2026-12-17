module

import Zcash.Accounting.Historical.Nsm

namespace Tests.HistoricalNu7Accounting

open Zcash.Accounting.Historical

/-! These are isolated arithmetic and interpretation components. They establish
neither a serialized block nor an admitted history. -/

/-- ZIP 235 floors the aggregate fee contribution, exposing every residue modulo ten. -/
example : List.map nsmFeeContribution [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] =
    [0, 0, 1, 1, 2, 3, 3, 4, 4, 5] := by
  decide

/-- Fees are aggregated before rounding: two one-zatoshi fees contribute one zatoshi. -/
example : nsmFeeContribution (1 + 1) = 1 ∧
    nsmFeeContribution 1 + nsmFeeContribution 1 = 0 ∧
      nsmMinerFees (1 + 1) = 1 := by
  decide

/-- Ceiling reissuance pays a positive reserve of one zatoshi, not zero. -/
example : nsmAdditionalSubsidy 1 1 true = 1 ∧
    checkedNsmTransition 1 0 1 1 true = some ⟨0, 0, 1, 0⟩ := by
  decide

/-- Negative fees and an enabled zero coefficient are rejected by the explicit
signed and coefficient domains. -/
example : checkedNsmTransition 1 (-1) 0 1 false = none ∧
    checkedNsmTransition 1 0 1 0 true = none := by
  decide

/-- The selected reissuance flag, rather than current fees, controls the late payout. -/
example : nsmAdditionalSubsidy 10_000_000_000 1_375 false = 0 ∧
    nsmAdditionalSubsidy 10_000_000_000 1_375 true = 1_375 ∧
      (sourceNsmChange 1 10_000_000_000 1_375 true).additionalSubsidy =
        (sourceNsmChange 9 10_000_000_000 1_375 true).additionalSubsidy := by
  decide

/-- High valid fee and reserve bounds retain the signed intermediate checks. -/
example : checkedNsmTransition 2_100_000_000_000_000 2_100_000_000_000_000 0 0 false =
    some ⟨840_000_000_000_000, 1_260_000_000_000_000, 0, 1_260_000_000_000_000⟩ := by
  decide

example : checkedNsmTransition 2_100_000_000_000_000 0 2_100_000_000_000_000
    10_000_000_000 true =
      some ⟨0, 0, 2_100_000_000_000_000, 0⟩ := by
  decide

/-- The logical ZIP 237 seed is present at `A - 1`; a stored activation seed
is read at `A` and is not added a second time. -/
example : nsmLogicalReserve 480 11 0 478 = 0 ∧
    nsmLogicalReserve 480 11 0 479 = 11 ∧
      nsmLogicalReserve 480 11 11 480 = 11 ∧
        nsmLogicalReserve 480 11 12 481 = 12 := by
  decide

end Tests.HistoricalNu7Accounting
