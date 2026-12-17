module

public import Tests.HistoricalDifficultyMutationFixtures
public import Zcash.Header.Historical.Exec

@[expose] public section

namespace Tests.HistoricalDifficultyMedianMutationControls

open Zcash.Header.Historical
open Tests.HistoricalDifficultyMutationFixtures

/-! Isolated upper-median assertions for one-sided source and executable edits. -/

theorem source_even_median_positive :
    SourceDifficulty (nu7DifficultyConsensus 102) evenContext (some 0x0301CA34) := by
  apply source_difficulty_from_components
    (older := evenOlder) (sample := evenTargets)
    (total := 13_369_344) (parentMedian := 3_550) (olderMedian := 2_000)
  · exact even_not_limit
  · simpa [sourceAveragingWindow, sourceNu7ActiveAt, nu7DifficultyConsensus, difficultyConsensus, difficultyPow,
      evenContext, postNu7AveragingWindow] using even_partition
  · exact even_target_sum
  · unfold SourceMedianTime SourceMedian
    refine ⟨[3_500, 3_510, 3_520, 3_530, 3_540, 3_550, 3_560, 3_570, 3_580, 3_590, 3_600],
      ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold SourceMedianTime SourceMedian
    refine ⟨[1_000, 2_000], ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold SourceAdjustedTarget
    dsimp [sourceAveragingWindow, sourceTargetSpacing, sourceNu7ActiveAt, nu7DifficultyConsensus,
      difficultyConsensus, difficultyPow, evenContext, postNu7AveragingWindow, postNu7TargetSpacing]
    refine ⟨-250, ?_, ?_⟩
    · refine ⟨by decide, 0, by decide, ?_, ?_⟩
      · intro _
        omega
      · intro _
        omega
    · exact Or.inr ⟨by decide, by decide, by decide⟩

theorem execution_even_median_positive :
    expectedBitsAt (nu7DifficultyConsensus 102) 103 evenHeaders 3_601 = some 0x0301CA34 := by
  decide +kernel

end Tests.HistoricalDifficultyMedianMutationControls
