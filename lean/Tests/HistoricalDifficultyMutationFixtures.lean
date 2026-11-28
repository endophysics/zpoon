import Zcash.Header.Historical.Spec

namespace Tests.HistoricalDifficultyMutationFixtures

open Zcash.Network.Historical
open Zcash.Header.Historical
open Zcash.Validation.Historical

def difficultyPow : Pow := {
  equihashN := 200
  equihashK := 9
  powLimit := 262_144
  averagingWindow := 17
  maxAdjustUp := 16
  maxAdjustDown := 32
  preBlossomSpacing := 150
  postBlossomSpacing := 75
  noRetargeting := false
  minDifficultyAfterParentHeight := none
}

def difficultyConsensus : Consensus := {
  genesis := ⟨0, 0, "", 0, ByteArray.empty, 0, ByteArray.empty⟩
  activations := {
    overwinter := some 1
    sapling := some 2
    blossom := some 3
    heartwood := some 4
    canopy := some 5
    nu5 := some 6
    nu6 := some 7
    nu6_1 := some 8
    nu6_2 := some 9
    nu6_3 := some 10
    nu7 := none
  }
  pow := difficultyPow
  subsidy := {
    maxMoney := 2_100_000_000_000_000
    maxSubsidy := 1_250_000_000
    slowStartInterval := 0
    preBlossomHalvingInterval := 840_000
    postBlossomHalvingInterval := 1_680_000
    coinbaseMaturity := 100
    coinbaseMustBeShielded := false
    founders := #[⟨"founder", ⟨#[1]⟩⟩]
    fundingPeriodLength := 1
    fundingStreams := #[]
    lockboxDisbursements := #[]
  }
  exceptions := ⟨0, none, 0, false, none⟩
  nu7 := none
}

def olderHeader : HeaderRecord := {
  hash := 0
  time := 1_000
  nBits := 0x02271000
  work := 0
}

def sampledHeader : HeaderRecord := {
  hash := 0
  time := 2_271
  nBits := 0x02271000
  work := 0
}

def olderHeaders : List HeaderRecord := List.replicate 11 olderHeader

def targetHeaders : List HeaderRecord := List.replicate 17 sampledHeader

def difficultyHistory : List HeaderRecord := olderHeaders ++ targetHeaders

def difficultyHeaders : Array HeaderRecord := difficultyHistory.toArray

def difficultyContext : DifficultyContext := ⟨27, difficultyHistory, 2_272⟩

theorem difficulty_context_well_sized : difficultyContext.WellSized := by
  simp [DifficultyContext.WellSized, difficultyContext, difficultyHistory, olderHeaders, targetHeaders,
    historicalHeaderCapacity, postNu7AveragingWindow, medianTimeWindow]

def correctBits : Nat := 0x0222D600

def mutantBits : Nat := 0x02270800

theorem retarget_ancestors :
    RetargetAncestors difficultyContext.ancestors 17 olderHeaders targetHeaders := by
  simp [RetargetAncestors, difficultyContext, difficultyHistory, olderHeaders, targetHeaders]

theorem decode_target : Zcash.Header.Compact.decodeCompact 0x02271000 = some 10_000 := by
  decide

theorem target_sum : SourceTargetSum targetHeaders 170_000 := by
  constructor
  · intro header member
    have equal : header = sampledHeader := by
      simpa [targetHeaders] using member
    subst header
    decide
  · simp [targetHeaders, sampledHeader, decode_target]

theorem parent_median : SourceMedianTime difficultyHistory 2_271 := by
  unfold SourceMedianTime SourceMedian
  refine ⟨List.replicate 11 2_271, ?_, ?_, ?_⟩
  · simp [recent, medianTimeWindow, difficultyHistory, olderHeaders, targetHeaders, olderHeader, sampledHeader]
  · simp
  · simp [recent, medianTimeWindow, difficultyHistory, olderHeaders, targetHeaders, olderHeader, sampledHeader]

theorem older_median : SourceMedianTime olderHeaders 1_000 := by
  unfold SourceMedianTime SourceMedian
  refine ⟨List.replicate 11 1_000, ?_, ?_, ?_⟩
  · simp [recent, medianTimeWindow, olderHeaders, olderHeader]
  · simp
  · simp [recent, medianTimeWindow, olderHeaders, olderHeader]

theorem damping_minus_one : SourceTruncQuotient (-4) 4 (-1) := by
  refine ⟨by decide, 0, by decide, ?_, ?_⟩
  · intro _
    omega
  · intro _
    omega

theorem source_difficulty_from_adjusted {result : Option Nat}
    (adjusted : SourceAdjustedTarget difficultyPow 17 75 170_000 2_271 1_000 result) :
    SourceDifficulty difficultyConsensus difficultyContext result := by
  apply SourceDifficulty.retarget
  · intro limit
    rcases limit with fixed | short | gap
    · simp [difficultyConsensus, difficultyPow] at fixed
    · simp [difficultyContext, difficultyHistory, olderHeaders, targetHeaders,
        sourceAveragingWindow, sourceNu7ActiveAt, difficultyConsensus, difficultyPow] at short
    · simp [SourceMinimumDifficultyGap, difficultyConsensus, difficultyPow] at gap
  · refine ⟨olderHeaders, targetHeaders, retarget_ancestors, Or.inr ?_⟩
    exact ⟨170_000, 2_271, 1_000, target_sum, parent_median, older_median, adjusted⟩

end Tests.HistoricalDifficultyMutationFixtures
