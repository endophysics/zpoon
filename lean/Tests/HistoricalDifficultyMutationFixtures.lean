module

public import Zcash.Header.Historical.Spec

@[expose] public section

namespace Tests.HistoricalDifficultyMutationFixtures

open Zcash.Network.Historical
open Zcash.Header.Historical
open Zcash.Validation.Historical

/-! Concrete chronological contexts for the compiled difficulty witnesses.
The corresponding proofs live in the controls or generated witness scripts so
that an isolated source mutation can still import these data definitions. -/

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

def nu7DifficultyConsensus (activation : Nat) : Consensus := {
  difficultyConsensus with
  activations := { difficultyConsensus.activations with nu7 := some activation }
  nu7 := some ⟨0, activation⟩
}

def difficultyHeader (time nBits : Nat) : HeaderRecord := {
  hash := 0
  time := time
  nBits := nBits
  work := 0
}

def headersAt (times : List Nat) (nBits : Nat) : List HeaderRecord :=
  times.map fun time => difficultyHeader time nBits

def olderHeader : HeaderRecord := difficultyHeader 1_000 0x02271000

def sampledHeader : HeaderRecord := difficultyHeader 2_271 0x02271000

def olderHeaders : List HeaderRecord := List.replicate 11 olderHeader

def targetHeaders : List HeaderRecord := List.replicate 17 sampledHeader

def difficultyHistory : List HeaderRecord := olderHeaders ++ targetHeaders

def difficultyHeaders : Array HeaderRecord := difficultyHistory.toArray

def difficultyContext : DifficultyContext := ⟨27, difficultyHistory, 2_272⟩

def correctBits : Nat := 0x0222D600

def mutantBits : Nat := 0x02270800

theorem decode_10_000 : Zcash.Header.Compact.decodeCompact 0x02271000 = some 10_000 := by decide
theorem decode_21_760 : Zcash.Header.Compact.decodeCompact 0x02550000 = some 21_760 := by decide
theorem decode_131_072 : Zcash.Header.Compact.decodeCompact 0x03020000 = some 131_072 := by decide
theorem decode_163_840 : Zcash.Header.Compact.decodeCompact 0x03028000 = some 163_840 := by decide
theorem decode_196_608 : Zcash.Header.Compact.decodeCompact 0x03030000 = some 196_608 := by decide
theorem decode_254_999 : Zcash.Header.Compact.decodeCompact 0x0303E417 = some 254_999 := by decide
theorem decode_255_100 : Zcash.Header.Compact.decodeCompact 0x0303E47C = some 255_100 := by decide
theorem decode_255_101 : Zcash.Header.Compact.decodeCompact 0x0303E47D = some 255_101 := by decide
theorem decode_262_144 : Zcash.Header.Compact.decodeCompact 0x03040000 = some 262_144 := by decide

def nonuniformTime (index : Nat) : Nat :=
  100_000 + index * 31 + (index * 17) % 29 - 14

def nonuniformBits (index : Nat) : Nat :=
  if index < 11 then 0x03010000
  else if index < 85 then 0x03020000
  else if index % 3 = 0 then 0x03028000
  else 0x03030000

def windowActivationParentTimes : List Nat := [
  103_324, 103_190, 103_238, 103_257, 103_276, 103_171,
  103_343, 103_391, 103_410, 103_429, 103_324
]

def windowActivationOlder : List HeaderRecord :=
  (List.range 11).map fun index =>
    difficultyHeader (nonuniformTime index) (nonuniformBits index)

def windowActivationMiddle : List HeaderRecord :=
  (List.range 91).map fun index =>
    difficultyHeader (nonuniformTime (index + 11)) (nonuniformBits (index + 11))

def windowActivationParent : List HeaderRecord :=
  (List.range 11).map fun index =>
    difficultyHeader (windowActivationParentTimes.getD index 0) (nonuniformBits (index + 102))

def windowActivationTargets : List HeaderRecord :=
  windowActivationMiddle ++ windowActivationParent

def windowActivationHistory : List HeaderRecord :=
  windowActivationOlder ++ windowActivationTargets

def windowActivationHeaders : Array HeaderRecord := windowActivationHistory.toArray

def windowActivationContext : DifficultyContext :=
  ⟨999, windowActivationHistory, 120_000⟩

def evenOlder : List HeaderRecord := [
  difficultyHeader 1_000 0x03020000,
  difficultyHeader 2_000 0x03020000
]

def evenMiddleTimes : List Nat :=
  (List.range 91).map fun index => 2_020 + index * 10

def evenParentTimes : List Nat := [
  3_500, 3_510, 3_520, 3_530, 3_540, 3_550,
  3_560, 3_570, 3_580, 3_590, 3_600
]

def evenTargets : List HeaderRecord :=
  headersAt (evenMiddleTimes ++ evenParentTimes) 0x03020000

def evenHistory : List HeaderRecord := evenOlder ++ evenTargets

def evenHeaders : Array HeaderRecord := evenHistory.toArray

def evenContext : DifficultyContext := ⟨103, evenHistory, 3_601⟩

def endpointOlder (median nBits : Nat) : List HeaderRecord :=
  (List.range 11).map fun index => difficultyHeader (median - 35 + index * 7) nBits

def endpointMiddle (nBits : List Nat) : List HeaderRecord :=
  (List.range 91).map fun index => difficultyHeader (5_011 + index) (nBits.getD index 0)

def endpointParent (median : Nat) (nBits : List Nat) : List HeaderRecord :=
  (List.range 11).map fun index =>
    difficultyHeader (median - 35 + index * 7) (nBits.getD (index + 91) 0)

def endpointTargets (parentMedian : Nat) (nBits : List Nat) : List HeaderRecord :=
  endpointMiddle nBits ++ endpointParent parentMedian nBits

def endpointHistory (parentMedian olderMedian : Nat) (nBits : List Nat) : List HeaderRecord :=
  endpointOlder olderMedian (nBits.getD 0 0) ++ endpointTargets parentMedian nBits

def meanCarryBits : List Nat :=
  List.replicate 101 0x0303E417 ++ [0x0303E47D]

def meanCarryOlder : List HeaderRecord := endpointOlder 2_450 0x0303E417
def meanCarryTargets : List HeaderRecord := endpointTargets 5_000 meanCarryBits
def meanCarryHistory : List HeaderRecord := meanCarryOlder ++ meanCarryTargets
def meanCarryHeaders : Array HeaderRecord := meanCarryHistory.toArray
def meanCarryContext : DifficultyContext := ⟨999, meanCarryHistory, 6_000⟩

def meanUpwardBits : List Nat :=
  List.replicate 101 0x0303E417 ++ [0x0303E47C]

def meanUpwardOlder : List HeaderRecord := endpointOlder 2_450 0x0303E417
def meanUpwardTargets : List HeaderRecord := endpointTargets 5_000 meanUpwardBits
def meanUpwardHistory : List HeaderRecord := meanUpwardOlder ++ meanUpwardTargets
def meanUpwardHeaders : Array HeaderRecord := meanUpwardHistory.toArray
def meanUpwardContext : DifficultyContext := ⟨999, meanUpwardHistory, 6_000⟩

def capBits : List Nat := List.replicate 102 0x03040000
def capOlder : List HeaderRecord := endpointOlder 100 0x03040000
def capTargets : List HeaderRecord := endpointTargets 15_100 capBits
def capHistory : List HeaderRecord := capOlder ++ capTargets
def capHeaders : Array HeaderRecord := capHistory.toArray
def capContext : DifficultyContext := ⟨999, capHistory, 6_000⟩

def mixedExponentBits : List Nat :=
  List.replicate 101 0x03020000 ++ [0x02550000]

def mixedExponentOlder : List HeaderRecord := endpointOlder 2_450 0x03020000
def mixedExponentTargets : List HeaderRecord := endpointTargets 5_000 mixedExponentBits
def mixedExponentHistory : List HeaderRecord := mixedExponentOlder ++ mixedExponentTargets
def mixedExponentHeaders : Array HeaderRecord := mixedExponentHistory.toArray
def mixedExponentContext : DifficultyContext := ⟨999, mixedExponentHistory, 6_000⟩

theorem retargetAncestors_join {older targets : List HeaderRecord} {window : Nat}
    (notEmpty : older ≠ []) (sized : targets.length = window) :
    RetargetAncestors (older ++ targets) window older targets :=
  ⟨rfl, notEmpty, sized⟩

theorem sourceTargetSum_of_all (sample : List HeaderRecord) (total : Nat)
    (valid : sample.all (fun header => (Zcash.Header.Compact.decodeCompact header.nBits).isSome) = true)
    (sum : total = (sample.map fun header => (Zcash.Header.Compact.decodeCompact header.nBits).getD 0).sum) :
    SourceTargetSum sample total := by
  exact ⟨fun header member => List.all_eq_true.mp valid header member, sum⟩

theorem difficulty_not_limit : ¬ SourceDifficultyLimit difficultyConsensus difficultyContext := by
  intro limit
  rcases limit with fixed | short | gap
  · simp [difficultyConsensus, difficultyPow] at fixed
  · have long : 17 < difficultyContext.ancestors.length := by decide +kernel
    apply Nat.not_le_of_gt long
    simpa [sourceAveragingWindow, sourceNu7ActiveAt, difficultyConsensus, difficultyPow, difficultyContext,
      postNu7AveragingWindow] using short
  · simp [SourceMinimumDifficultyGap, difficultyConsensus, difficultyPow] at gap

theorem difficulty_partition : RetargetAncestors difficultyContext.ancestors 17 olderHeaders targetHeaders := by
  change RetargetAncestors (olderHeaders ++ targetHeaders) 17 olderHeaders targetHeaders
  apply retargetAncestors_join
  · apply List.length_pos_iff.mp
    decide +kernel
  · decide +kernel

theorem difficulty_target_sum : SourceTargetSum targetHeaders 170_000 := by
  apply sourceTargetSum_of_all
  · decide +kernel
  · decide +kernel

theorem windowActivation_not_limit :
    ¬ SourceDifficultyLimit (nu7DifficultyConsensus 1_000) windowActivationContext := by
  intro limit
  rcases limit with fixed | short | gap
  · simp [nu7DifficultyConsensus, difficultyConsensus, difficultyPow] at fixed
  · have long : 102 < windowActivationContext.ancestors.length := by decide +kernel
    apply Nat.not_le_of_gt long
    simpa [sourceAveragingWindow, sourceNu7ActiveAt, nu7DifficultyConsensus, difficultyConsensus, difficultyPow,
      windowActivationContext, postNu7AveragingWindow] using short
  · simp [SourceMinimumDifficultyGap, nu7DifficultyConsensus, difficultyConsensus, difficultyPow] at gap

theorem windowActivation_partition :
    RetargetAncestors windowActivationContext.ancestors 102 windowActivationOlder windowActivationTargets := by
  change RetargetAncestors (windowActivationOlder ++ windowActivationTargets) 102
    windowActivationOlder windowActivationTargets
  apply retargetAncestors_join
  · apply List.length_pos_iff.mp
    decide +kernel
  · decide +kernel

theorem windowActivation_target_sum : SourceTargetSum windowActivationTargets 14_909_440 := by
  apply sourceTargetSum_of_all
  · decide +kernel
  · decide +kernel

theorem even_not_limit : ¬ SourceDifficultyLimit (nu7DifficultyConsensus 102) evenContext := by
  intro limit
  rcases limit with fixed | short | gap
  · simp [nu7DifficultyConsensus, difficultyConsensus, difficultyPow] at fixed
  · have long : 102 < evenContext.ancestors.length := by decide +kernel
    apply Nat.not_le_of_gt long
    simpa [sourceAveragingWindow, sourceNu7ActiveAt, nu7DifficultyConsensus, difficultyConsensus, difficultyPow,
      evenContext, postNu7AveragingWindow] using short
  · simp [SourceMinimumDifficultyGap, nu7DifficultyConsensus, difficultyConsensus, difficultyPow] at gap

theorem even_partition : RetargetAncestors evenContext.ancestors 102 evenOlder evenTargets := by
  change RetargetAncestors (evenOlder ++ evenTargets) 102 evenOlder evenTargets
  apply retargetAncestors_join
  · apply List.length_pos_iff.mp
    decide +kernel
  · decide +kernel

theorem even_target_sum : SourceTargetSum evenTargets 13_369_344 := by
  apply sourceTargetSum_of_all
  · decide +kernel
  · decide +kernel

theorem meanCarry_not_limit :
    ¬ SourceDifficultyLimit (nu7DifficultyConsensus 1_000) meanCarryContext := by
  intro limit
  rcases limit with fixed | short | gap
  · simp [nu7DifficultyConsensus, difficultyConsensus, difficultyPow] at fixed
  · have long : 102 < meanCarryContext.ancestors.length := by decide +kernel
    apply Nat.not_le_of_gt long
    simpa [sourceAveragingWindow, sourceNu7ActiveAt, nu7DifficultyConsensus, difficultyConsensus, difficultyPow,
      meanCarryContext, postNu7AveragingWindow] using short
  · simp [SourceMinimumDifficultyGap, nu7DifficultyConsensus, difficultyConsensus, difficultyPow] at gap

theorem meanCarry_partition :
    RetargetAncestors meanCarryContext.ancestors 102 meanCarryOlder meanCarryTargets := by
  change RetargetAncestors (meanCarryOlder ++ meanCarryTargets) 102 meanCarryOlder meanCarryTargets
  apply retargetAncestors_join
  · apply List.length_pos_iff.mp
    decide +kernel
  · decide +kernel

theorem meanCarry_target_sum : SourceTargetSum meanCarryTargets 26_010_000 := by
  apply sourceTargetSum_of_all
  · decide +kernel
  · decide +kernel

theorem meanUpward_not_limit :
    ¬ SourceDifficultyLimit (nu7DifficultyConsensus 1_000) meanUpwardContext := by
  intro limit
  rcases limit with fixed | short | gap
  · simp [nu7DifficultyConsensus, difficultyConsensus, difficultyPow] at fixed
  · have long : 102 < meanUpwardContext.ancestors.length := by decide +kernel
    apply Nat.not_le_of_gt long
    simpa [sourceAveragingWindow, sourceNu7ActiveAt, nu7DifficultyConsensus, difficultyConsensus, difficultyPow,
      meanUpwardContext, postNu7AveragingWindow] using short
  · simp [SourceMinimumDifficultyGap, nu7DifficultyConsensus, difficultyConsensus, difficultyPow] at gap

theorem meanUpward_partition :
    RetargetAncestors meanUpwardContext.ancestors 102 meanUpwardOlder meanUpwardTargets := by
  change RetargetAncestors (meanUpwardOlder ++ meanUpwardTargets) 102 meanUpwardOlder meanUpwardTargets
  apply retargetAncestors_join
  · apply List.length_pos_iff.mp
    decide +kernel
  · decide +kernel

theorem meanUpward_target_sum : SourceTargetSum meanUpwardTargets 26_009_999 := by
  apply sourceTargetSum_of_all
  · decide +kernel
  · decide +kernel

theorem cap_not_limit : ¬ SourceDifficultyLimit (nu7DifficultyConsensus 1_000) capContext := by
  intro limit
  rcases limit with fixed | short | gap
  · simp [nu7DifficultyConsensus, difficultyConsensus, difficultyPow] at fixed
  · have long : 102 < capContext.ancestors.length := by decide +kernel
    apply Nat.not_le_of_gt long
    simpa [sourceAveragingWindow, sourceNu7ActiveAt, nu7DifficultyConsensus, difficultyConsensus, difficultyPow,
      capContext, postNu7AveragingWindow] using short
  · simp [SourceMinimumDifficultyGap, nu7DifficultyConsensus, difficultyConsensus, difficultyPow] at gap

theorem cap_partition : RetargetAncestors capContext.ancestors 102 capOlder capTargets := by
  change RetargetAncestors (capOlder ++ capTargets) 102 capOlder capTargets
  apply retargetAncestors_join
  · apply List.length_pos_iff.mp
    decide +kernel
  · decide +kernel

theorem cap_target_sum : SourceTargetSum capTargets 26_738_688 := by
  apply sourceTargetSum_of_all
  · decide +kernel
  · decide +kernel

theorem mixedExponent_not_limit :
    ¬ SourceDifficultyLimit (nu7DifficultyConsensus 1_000) mixedExponentContext := by
  intro limit
  rcases limit with fixed | short | gap
  · simp [nu7DifficultyConsensus, difficultyConsensus, difficultyPow] at fixed
  · have long : 102 < mixedExponentContext.ancestors.length := by decide +kernel
    apply Nat.not_le_of_gt long
    simpa [sourceAveragingWindow, sourceNu7ActiveAt, nu7DifficultyConsensus, difficultyConsensus, difficultyPow,
      mixedExponentContext, postNu7AveragingWindow] using short
  · simp [SourceMinimumDifficultyGap, nu7DifficultyConsensus, difficultyConsensus, difficultyPow] at gap

theorem mixedExponent_partition :
    RetargetAncestors mixedExponentContext.ancestors 102 mixedExponentOlder mixedExponentTargets := by
  change RetargetAncestors (mixedExponentOlder ++ mixedExponentTargets) 102
    mixedExponentOlder mixedExponentTargets
  apply retargetAncestors_join
  · apply List.length_pos_iff.mp
    decide +kernel
  · decide +kernel

theorem mixedExponent_target_sum : SourceTargetSum mixedExponentTargets 13_260_032 := by
  apply sourceTargetSum_of_all
  · decide +kernel
  · decide +kernel

theorem source_difficulty_from_components {consensus : Consensus} {context : DifficultyContext}
    {result : Option Nat} {older sample : List HeaderRecord} {total parentMedian olderMedian : Nat}
    (notLimit : ¬ SourceDifficultyLimit consensus context)
    (partition : RetargetAncestors context.ancestors
      (sourceAveragingWindow consensus (context.parentHeight + 1)) older sample)
    (targetSum : SourceTargetSum sample total)
    (parent : SourceMedianTime context.ancestors parentMedian)
    (olderEndpoint : SourceMedianTime older olderMedian)
    (adjusted : SourceAdjustedTarget consensus.pow
      (sourceAveragingWindow consensus (context.parentHeight + 1))
      (sourceTargetSpacing consensus (context.parentHeight + 1))
      total parentMedian olderMedian result) :
    SourceDifficulty consensus context result := by
  apply SourceDifficulty.retarget notLimit
  refine ⟨older, sample, partition, Or.inr ?_⟩
  exact ⟨total, parentMedian, olderMedian, targetSum, parent, olderEndpoint, adjusted⟩

end Tests.HistoricalDifficultyMutationFixtures
