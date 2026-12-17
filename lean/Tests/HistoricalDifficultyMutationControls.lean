module

public import Tests.HistoricalDifficultyMutationFixtures
public import Zcash.Header.Historical.Exec

@[expose] public section

namespace Tests.HistoricalDifficultyMutationControls

open Zcash.Header.Historical
open Tests.HistoricalDifficultyMutationFixtures

/-! Focused division-order controls. Broader positive witnesses remain in the
separate pure target so a one-sided mutation produces one semantic diagnostic. -/

theorem source_difficulty_positive :
    SourceDifficulty difficultyConsensus difficultyContext (some correctBits) := by
  apply source_difficulty_from_components
    (older := olderHeaders) (sample := targetHeaders)
    (total := 170_000) (parentMedian := 2_271) (olderMedian := 1_000)
  · exact difficulty_not_limit
  · simpa [sourceAveragingWindow, sourceNu7ActiveAt, difficultyConsensus, difficultyPow, difficultyContext,
      postNu7AveragingWindow] using difficulty_partition
  · exact difficulty_target_sum
  · unfold SourceMedianTime SourceMedian
    refine ⟨List.replicate 11 2_271, ?_, ?_, ?_⟩
    · simp [recent, medianTimeWindow, difficultyContext, difficultyHistory, olderHeaders, targetHeaders,
        olderHeader, sampledHeader, difficultyHeader]
    · simp
    · simp [recent, medianTimeWindow, difficultyContext, difficultyHistory, olderHeaders, targetHeaders,
        olderHeader, sampledHeader, difficultyHeader]
  · unfold SourceMedianTime SourceMedian
    refine ⟨List.replicate 11 1_000, ?_, ?_, ?_⟩
    · simp [recent, medianTimeWindow, olderHeaders, olderHeader, difficultyHeader]
    · simp
    · simp [recent, medianTimeWindow, olderHeaders, olderHeader, difficultyHeader]
  · unfold SourceAdjustedTarget
    dsimp [sourceAveragingWindow, sourceTargetSpacing, sourceNu7ActiveAt, difficultyConsensus, difficultyPow,
      difficultyContext, postNu7AveragingWindow, postNu7TargetSpacing]
    refine ⟨-1, ?_, ?_⟩
    · refine ⟨by decide, 0, by decide, ?_, ?_⟩
      · intro _
        omega
      · intro _
        omega
    · exact Or.inr ⟨by decide, by decide, by decide⟩

theorem execution_target_positive :
    expectedBitsAt difficultyConsensus 27 difficultyHeaders 2_272 = some correctBits := by
  decide +kernel

end Tests.HistoricalDifficultyMutationControls
