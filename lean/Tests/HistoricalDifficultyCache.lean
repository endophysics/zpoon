module

import Zcash.Header.Historical.Proofs

namespace Tests.HistoricalDifficultyCache

open Zcash.Network.Historical
open Zcash.Header.Historical
open Zcash.Validation.Historical

private def activation : Nat := 113

private def testPow : Pow := {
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

private def testConsensus : Consensus := {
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
    nu7 := some activation
  }
  pow := testPow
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
  nu7 := some ⟨1, 114⟩
}

private def header (index : Nat) : HeaderRecord :=
  ⟨0, 25 * index, 0x03020000, 0⟩

private def beforeActivation : List HeaderRecord := (List.range 112).map header
private def atActivation : List HeaderRecord := (List.range 113).map header

-- The discarded prefix is deliberately out of timestamp order and carries no
-- usable targets. Its contents are not in either median or in the mean.
private def discarded : List HeaderRecord := List.replicate 7 ⟨0, 10_000, 0, 0⟩
private def afterActivation : List HeaderRecord := discarded ++ atActivation
private def invalidAfterActivation : List HeaderRecord :=
  discarded ++ beforeActivation ++ [{ header 112 with nBits := 0 }]

private def suppliedInput (history : List HeaderRecord) : DifficultyInput :=
  ⟨history.length - 1, (recent history historicalHeaderCapacity).toArray, 3_000⟩

private theorem completeChronology (history : List HeaderRecord) (nonempty : history ≠ []) :
    (suppliedInput history).sourceContext.DerivedFrom history := by
  constructor
  · change history.length = history.length - 1 + 1
    have positive := List.length_pos_iff.mpr nonempty
    omega
  · simp [suppliedInput, DifficultyInput.sourceContext]

private theorem fullResult (history : List HeaderRecord) (result : Option Nat)
    (nonempty : history ≠ []) (exactBits : (suppliedInput history).calculate testConsensus = result) :
    SourceDifficulty testConsensus
      { (suppliedInput history).sourceContext with ancestors := history } result :=
  ((suppliedInput history).calculate_derivedFrom_iff testConsensus history result
    (completeChronology history nonempty)
    (sourceAveragingWindow_fits_capacity testConsensus ((suppliedInput history).parentHeight + 1) rfl)).mp
    exactBits

-- Before activation (112 inputs), span 1275, adjusted span clamped to 1071.
-- At activation and afterward, span and median difference are both 2550.
-- The mean is 131072 in each ordinary case.
example : SourceDifficulty testConsensus
    { (suppliedInput beforeActivation).sourceContext with ancestors := beforeActivation } (some 0x0301aaba) :=
  fullResult beforeActivation _ (by decide +kernel) (by decide +kernel)

example : SourceDifficulty testConsensus
    { (suppliedInput atActivation).sourceContext with ancestors := atActivation } (some 0x0301fc02) :=
  fullResult atActivation _ (by decide +kernel) (by decide +kernel)

example : SourceDifficulty testConsensus
    { (suppliedInput afterActivation).sourceContext with ancestors := afterActivation } (some 0x0301fc02) :=
  fullResult afterActivation _ (by decide +kernel) (by decide +kernel)

-- A malformed compact value in the retained sample, unlike the discarded
-- ones, forces absence for the full chronology.
example : SourceDifficulty testConsensus
    { (suppliedInput invalidAfterActivation).sourceContext with ancestors := invalidAfterActivation } none :=
  fullResult invalidAfterActivation _ (by decide +kernel) (by decide +kernel)

end Tests.HistoricalDifficultyCache
