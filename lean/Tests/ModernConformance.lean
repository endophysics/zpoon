module

import all Zcash.Header.Historical.WindowAgreement
import Tests.HistoricalDifficultyMutationFixtures

#check Zcash.Header.Historical.nu7_full_window
#print axioms Zcash.Header.Historical.nu7_full_window

namespace Tests.ModernConformance
open Zcash.Header.Historical Tests.HistoricalDifficultyMutationFixtures

private def atBoundary : DifficultyContext :=
  ⟨112, List.replicate 113 olderHeader, 120_000⟩
private def beforeBoundary : DifficultyContext :=
  ⟨111, List.replicate 112 olderHeader, 120_000⟩
private def shortBoundary : DifficultyContext :=
  ⟨112, List.replicate 112 olderHeader, 120_000⟩

example : sourceNu7ActiveAt (nu7DifficultyConsensus 113) (atBoundary.parentHeight + 1) = true := by decide
example : atBoundary.WellSized := by unfold DifficultyContext.WellSized; decide
example : 113 ≤ atBoundary.parentHeight + 1 := by decide

example :
    atBoundary.ancestors.length =
      averagingWindowAt (nu7DifficultyConsensus 113) (atBoundary.parentHeight + 1) + medianTimeWindow ∧
    (SourceDifficultyLimit (nu7DifficultyConsensus 113) atBoundary ↔
      (nu7DifficultyConsensus 113).pow.noRetargeting = true ∨
        SourceMinimumDifficultyGap (nu7DifficultyConsensus 113) atBoundary) :=
  nu7_full_window _ _ (by decide) (by decide) (by unfold DifficultyContext.WellSized; decide)

example : beforeBoundary.WellSized ∧ ¬ 113 ≤ beforeBoundary.parentHeight + 1 := by
  unfold DifficultyContext.WellSized; decide
example : ¬ shortBoundary.WellSized := by unfold DifficultyContext.WellSized; decide
example : sourceNu7ActiveAt (nu7DifficultyConsensus 114) (atBoundary.parentHeight + 1) = false := by decide

end Tests.ModernConformance
