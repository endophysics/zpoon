module

public import Tests.HistoricalDifficultyMutationFixtures
public import Zcash.Header.Historical.Exec

@[expose] public section

namespace Tests.HistoricalDifficultyMeanCarryMutationControls

open Zcash.Header.Historical
open Tests.HistoricalDifficultyMutationFixtures

/-! Isolated executable assertion for the remainder-carry mutation. -/

theorem execution_mean_remainder_carry_positive :
    expectedBitsAt (nu7DifficultyConsensus 1_000) 999 meanCarryHeaders 6_000 = some 0x0303E418 := by
  decide +kernel

end Tests.HistoricalDifficultyMeanCarryMutationControls
