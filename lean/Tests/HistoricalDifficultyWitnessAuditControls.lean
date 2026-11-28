import Tests.HistoricalDifficultyMutationFixtures
import Tests.HistoricalDifficultyMutationWitnessAudit
import Zcash.Header.Historical.Proofs

namespace Tests.HistoricalDifficultyWitnessAuditControls

open Zcash.Header.Historical
open Tests.HistoricalDifficultyMutationFixtures

/-! These theorems elaborate before their guarded audits. They deliberately
route a selected source endpoint through a reviewed executable refinement. -/

theorem median_source_routed_witness :
    SourceDifficulty difficultyConsensus difficultyContext (some correctBits) := by
  apply source_difficulty_from_components
    (older := olderHeaders) (sample := targetHeaders)
    (total := 170_000) (parentMedian := 2_271) (olderMedian := 1_000)
  · exact difficulty_not_limit
  · simpa [sourceAveragingWindow, sourceNu7ActiveAt, difficultyConsensus, difficultyPow, difficultyContext,
      postNu7AveragingWindow] using difficulty_partition
  · exact difficulty_target_sum
  · unfold SourceMedianTime
    change SourceMedian (List.replicate 11 2_271) 2_271
    exact median_source _
  · unfold SourceMedianTime SourceMedian
    refine ⟨List.replicate 11 1_000, ?_, ?_, ?_⟩ <;> decide +kernel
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

theorem expectedBitsAt_sound_routed_witness :
    SourceDifficulty difficultyConsensus difficultyContext (some correctBits) := by
  have bits : expectedBitsAt difficultyConsensus 27 difficultyHeaders 2_272 = some correctBits := by
    decide +kernel
  change SourceDifficulty difficultyConsensus ⟨27, difficultyHeaders.toList, 2_272⟩ (some correctBits)
  simpa only [bits] using (expectedBitsAt_sound difficultyConsensus 27 difficultyHeaders 2_272)

/--
error: DIFFICULTY_SOURCE_WITNESS_EXECUTOR_DEPENDENCY: Zcash.Header.Historical.median_source
-/
#guard_msgs in
#audit_difficulty_source_witness median_source_routed_witness :
  SourceDifficulty difficultyConsensus difficultyContext (some correctBits)

/--
error: DIFFICULTY_SOURCE_WITNESS_EXECUTOR_DEPENDENCY: Zcash.Header.Historical.expectedBitsAt_sound
-/
#guard_msgs in
#audit_difficulty_source_witness expectedBitsAt_sound_routed_witness :
  SourceDifficulty difficultyConsensus difficultyContext (some correctBits)

end Tests.HistoricalDifficultyWitnessAuditControls
