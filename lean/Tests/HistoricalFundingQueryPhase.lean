module
import all Tests.HistoricalFundingPhaseFixtures

public import Tests.HistoricalFundingPhaseFixtures

@[expose] public section

namespace Tests.HistoricalFundingQueryPhase

open Tests.HistoricalFundingPhaseFixtures Zcash.Validation.Historical

/-- With S=0, P=144, I=288, B=6 and C=6, the first halving is at 282.
At H5 the ZIP 207 period is floor((5 + 288 - 282) / 6) = 1. -/
theorem before_blossom_fixed_phase : SourceFundingAddressPeriod (blossomAt (some 6)) 5 1 := by
  refine ⟨282, early_first_halving_source, ?_⟩
  decide

end Tests.HistoricalFundingQueryPhase
