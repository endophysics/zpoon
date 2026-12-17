module
import all Tests.HistoricalFundingPhaseFixtures

public import Tests.HistoricalFundingPhaseFixtures

@[expose] public section

namespace Tests.HistoricalFundingLateBlossom

open Tests.HistoricalFundingPhaseFixtures Zcash.Validation.Historical

/-- The first halving is already at H144, before Blossom at H145.
With C=6 the periods at H147 and H150 are 48 and 49, not 48 and 48. -/
theorem late_blossom_rotates : SourceFundingPeriodIndex lateBlossomProfile.consensus rotatingStream 150 1 := by
  exact ⟨48, 49, ⟨144, late_first_halving_source, by decide⟩,
    ⟨144, late_first_halving_source, by decide⟩, by decide⟩

end Tests.HistoricalFundingLateBlossom
