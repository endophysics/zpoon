module

import Tests.HistoricalDifficultyMutationFixtures
import Tests.HistoricalDifficultyMutationWitnessAudit
import Zcash.Header.Historical.Exec

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Tests.HistoricalDifficultyMutationFixtures
import all Tests.HistoricalDifficultyMutationWitnessAudit
import all Zcash.Accounting.Amount
import all Zcash.Encoding.Fields.LittleEndian
import all Zcash.Encoding.Fields.Spec
import all Zcash.Header.Compact
import all Zcash.Header.Historical
import all Zcash.Header.Historical.Arithmetic
import all Zcash.Header.Historical.Context
import all Zcash.Header.Historical.Exec
import all Zcash.Header.Historical.Spec
import all Zcash.Network.Historical
import all Zcash.Types
-- END generated private audit imports

namespace Tests.HistoricalDifficultyMutationWitnesses

open Zcash.Header.Historical
open Tests.HistoricalDifficultyMutationFixtures

/-! Pure, audited direct source and executable anchors for the review fixtures. -/

theorem source_window_activation_positive :
    SourceDifficulty (nu7DifficultyConsensus 1_000) windowActivationContext (some 0x03025965) := by
  apply source_difficulty_from_components
    (older := windowActivationOlder) (sample := windowActivationTargets)
    (total := 14_909_440) (parentMedian := 103_324) (olderMedian := 100_168)
  · exact windowActivation_not_limit
  · simpa [sourceAveragingWindow, sourceNu7ActiveAt, nu7DifficultyConsensus, difficultyConsensus, difficultyPow,
      windowActivationContext, postNu7AveragingWindow] using windowActivation_partition
  · exact windowActivation_target_sum
  · unfold SourceMedianTime SourceMedian
    refine ⟨[103_171, 103_190, 103_238, 103_257, 103_276, 103_324, 103_324,
      103_343, 103_391, 103_410, 103_429], ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold SourceMedianTime SourceMedian
    refine ⟨[99_986, 100_034, 100_053, 100_101, 100_120, 100_168, 100_187,
      100_206, 100_254, 100_273, 100_321], ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold SourceAdjustedTarget
    dsimp [sourceAveragingWindow, sourceTargetSpacing, sourceNu7ActiveAt, nu7DifficultyConsensus,
      difficultyConsensus, difficultyPow, windowActivationContext, postNu7AveragingWindow, postNu7TargetSpacing]
    refine ⟨151, ?_, ?_⟩
    · refine ⟨by decide, 2, by decide, ?_, ?_⟩
      · intro _
        omega
      · intro _
        omega
    · exact Or.inr ⟨by decide, by decide, by decide⟩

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

theorem source_mean_remainder_carry_positive :
    SourceDifficulty (nu7DifficultyConsensus 1_000) meanCarryContext (some 0x0303E418) := by
  apply source_difficulty_from_components
    (older := meanCarryOlder) (sample := meanCarryTargets)
    (total := 26_010_000) (parentMedian := 5_000) (olderMedian := 2_450)
  · exact meanCarry_not_limit
  · simpa [sourceAveragingWindow, sourceNu7ActiveAt, nu7DifficultyConsensus, difficultyConsensus, difficultyPow,
      meanCarryContext, postNu7AveragingWindow] using meanCarry_partition
  · exact meanCarry_target_sum
  · unfold SourceMedianTime SourceMedian
    refine ⟨[4_965, 4_972, 4_979, 4_986, 4_993, 5_000, 5_007, 5_014, 5_021, 5_028, 5_035],
      ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold SourceMedianTime SourceMedian
    refine ⟨[2_415, 2_422, 2_429, 2_436, 2_443, 2_450, 2_457, 2_464, 2_471, 2_478, 2_485],
      ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold SourceAdjustedTarget
    dsimp [sourceAveragingWindow, sourceTargetSpacing, sourceNu7ActiveAt, nu7DifficultyConsensus,
      difficultyConsensus, difficultyPow, meanCarryContext, postNu7AveragingWindow, postNu7TargetSpacing]
    refine ⟨0, ?_, ?_⟩
    · refine ⟨by decide, 0, by decide, ?_, ?_⟩
      · intro _
        omega
      · intro _
        omega
    · exact Or.inr ⟨by decide, by decide, by decide⟩

theorem source_mean_upward_rounding_positive :
    SourceDifficulty (nu7DifficultyConsensus 1_000) meanUpwardContext (some 0x0303DA22) := by
  apply source_difficulty_from_components
    (older := meanUpwardOlder) (sample := meanUpwardTargets)
    (total := 26_009_999) (parentMedian := 5_000) (olderMedian := 2_450)
  · exact meanUpward_not_limit
  · simpa [sourceAveragingWindow, sourceNu7ActiveAt, nu7DifficultyConsensus, difficultyConsensus, difficultyPow,
      meanUpwardContext, postNu7AveragingWindow] using meanUpward_partition
  · exact meanUpward_target_sum
  · unfold SourceMedianTime SourceMedian
    refine ⟨[4_965, 4_972, 4_979, 4_986, 4_993, 5_000, 5_007, 5_014, 5_021, 5_028, 5_035],
      ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold SourceMedianTime SourceMedian
    refine ⟨[2_415, 2_422, 2_429, 2_436, 2_443, 2_450, 2_457, 2_464, 2_471, 2_478, 2_485],
      ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold SourceAdjustedTarget
    dsimp [sourceAveragingWindow, sourceTargetSpacing, sourceNu7ActiveAt, nu7DifficultyConsensus,
      difficultyConsensus, difficultyPow, meanUpwardContext, postNu7AveragingWindow, postNu7TargetSpacing]
    refine ⟨0, ?_, ?_⟩
    · refine ⟨by decide, 0, by decide, ?_, ?_⟩
      · intro _
        omega
      · intro _
        omega
    · exact Or.inr ⟨by decide, by decide, by decide⟩

theorem source_final_cap_positive :
    SourceDifficulty (nu7DifficultyConsensus 1_000) capContext (some 0x03040000) := by
  apply source_difficulty_from_components
    (older := capOlder) (sample := capTargets)
    (total := 26_738_688) (parentMedian := 15_100) (olderMedian := 100)
  · exact cap_not_limit
  · simpa [sourceAveragingWindow, sourceNu7ActiveAt, nu7DifficultyConsensus, difficultyConsensus, difficultyPow,
      capContext, postNu7AveragingWindow] using cap_partition
  · exact cap_target_sum
  · unfold SourceMedianTime SourceMedian
    refine ⟨[15_065, 15_072, 15_079, 15_086, 15_093, 15_100, 15_107, 15_114, 15_121, 15_128, 15_135],
      ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold SourceMedianTime SourceMedian
    refine ⟨[65, 72, 79, 86, 93, 100, 107, 114, 121, 128, 135], ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold SourceAdjustedTarget
    dsimp [sourceAveragingWindow, sourceTargetSpacing, sourceNu7ActiveAt, nu7DifficultyConsensus,
      difficultyConsensus, difficultyPow, capContext, postNu7AveragingWindow, postNu7TargetSpacing]
    refine ⟨3_112, ?_, ?_⟩
    · refine ⟨by decide, 2, by decide, ?_, ?_⟩
      · intro _
        omega
      · intro _
        omega
    · exact Or.inr ⟨by decide, by decide, by decide⟩

theorem source_mixed_exponent_positive :
    SourceDifficulty (nu7DifficultyConsensus 1_000) mixedExponentContext (some 0x0301F20C) := by
  apply source_difficulty_from_components
    (older := mixedExponentOlder) (sample := mixedExponentTargets)
    (total := 13_260_032) (parentMedian := 5_000) (olderMedian := 2_450)
  · exact mixedExponent_not_limit
  · simpa [sourceAveragingWindow, sourceNu7ActiveAt, nu7DifficultyConsensus, difficultyConsensus, difficultyPow,
      mixedExponentContext, postNu7AveragingWindow] using mixedExponent_partition
  · exact mixedExponent_target_sum
  · unfold SourceMedianTime SourceMedian
    refine ⟨[4_965, 4_972, 4_979, 4_986, 4_993, 5_000, 5_007, 5_014, 5_021, 5_028, 5_035],
      ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold SourceMedianTime SourceMedian
    refine ⟨[2_415, 2_422, 2_429, 2_436, 2_443, 2_450, 2_457, 2_464, 2_471, 2_478, 2_485],
      ?_, ?_, ?_⟩ <;> decide +kernel
  · unfold SourceAdjustedTarget
    dsimp [sourceAveragingWindow, sourceTargetSpacing, sourceNu7ActiveAt, nu7DifficultyConsensus,
      difficultyConsensus, difficultyPow, mixedExponentContext, postNu7AveragingWindow, postNu7TargetSpacing]
    refine ⟨0, ?_, ?_⟩
    · refine ⟨by decide, 0, by decide, ?_, ?_⟩
      · intro _
        omega
      · intro _
        omega
    · exact Or.inr ⟨by decide, by decide, by decide⟩

theorem execution_window_activation_positive :
    expectedBitsAt (nu7DifficultyConsensus 1_000) 999 windowActivationHeaders 120_000 = some 0x03025965 := by
  decide +kernel

theorem execution_even_median_positive :
    expectedBitsAt (nu7DifficultyConsensus 102) 103 evenHeaders 3_601 = some 0x0301CA34 := by
  decide +kernel

theorem execution_mean_remainder_carry_positive :
    expectedBitsAt (nu7DifficultyConsensus 1_000) 999 meanCarryHeaders 6_000 = some 0x0303E418 := by
  decide +kernel

theorem execution_mean_upward_rounding_positive :
    expectedBitsAt (nu7DifficultyConsensus 1_000) 999 meanUpwardHeaders 6_000 = some 0x0303DA22 := by
  decide +kernel

theorem execution_final_cap_positive :
    expectedBitsAt (nu7DifficultyConsensus 1_000) 999 capHeaders 6_000 = some 0x03040000 := by
  decide +kernel

theorem execution_mixed_exponent_positive :
    expectedBitsAt (nu7DifficultyConsensus 1_000) 999 mixedExponentHeaders 6_000 = some 0x0301F20C := by
  decide +kernel

#audit_difficulty_source_witness source_window_activation_positive :
  SourceDifficulty (nu7DifficultyConsensus 1_000) windowActivationContext (some 0x03025965)
#audit_difficulty_source_witness source_even_median_positive :
  SourceDifficulty (nu7DifficultyConsensus 102) evenContext (some 0x0301CA34)
#audit_difficulty_source_witness source_mean_remainder_carry_positive :
  SourceDifficulty (nu7DifficultyConsensus 1_000) meanCarryContext (some 0x0303E418)
#audit_difficulty_source_witness source_mean_upward_rounding_positive :
  SourceDifficulty (nu7DifficultyConsensus 1_000) meanUpwardContext (some 0x0303DA22)
#audit_difficulty_source_witness source_final_cap_positive :
  SourceDifficulty (nu7DifficultyConsensus 1_000) capContext (some 0x03040000)
#audit_difficulty_source_witness source_mixed_exponent_positive :
  SourceDifficulty (nu7DifficultyConsensus 1_000) mixedExponentContext (some 0x0301F20C)
#audit_difficulty_execution_witness execution_window_activation_positive :
  expectedBitsAt (nu7DifficultyConsensus 1_000) 999 windowActivationHeaders 120_000 = some 0x03025965
#audit_difficulty_execution_witness execution_even_median_positive :
  expectedBitsAt (nu7DifficultyConsensus 102) 103 evenHeaders 3_601 = some 0x0301CA34
#audit_difficulty_execution_witness execution_mean_remainder_carry_positive :
  expectedBitsAt (nu7DifficultyConsensus 1_000) 999 meanCarryHeaders 6_000 = some 0x0303E418
#audit_difficulty_execution_witness execution_mean_upward_rounding_positive :
  expectedBitsAt (nu7DifficultyConsensus 1_000) 999 meanUpwardHeaders 6_000 = some 0x0303DA22
#audit_difficulty_execution_witness execution_final_cap_positive :
  expectedBitsAt (nu7DifficultyConsensus 1_000) 999 capHeaders 6_000 = some 0x03040000
#audit_difficulty_execution_witness execution_mixed_exponent_positive :
  expectedBitsAt (nu7DifficultyConsensus 1_000) 999 mixedExponentHeaders 6_000 = some 0x0301F20C

end Tests.HistoricalDifficultyMutationWitnesses
