module

import Tests.HistoricalLegacyDifficulty
import Tests.HistoricalGenesisFixtures
import Zcash.Header.Historical.Authority
import Zcash.Validation.Historical.Exec
meta import Tests.HistoricalLegacyDifficulty
meta import Tests.HistoricalGenesisFixtures
meta import Zcash.Header.Historical.Authority
meta import Zcash.Validation.Historical.Exec

namespace Tests.HistoricalNu7Difficulty

open Zcash.Network.Historical
open Zcash.Header.Historical
open Zcash.Validation.Historical
open Tests.HistoricalLegacyDifficulty (expectedLegacyBits)

private def activation : Nat := 1_000

private def nu7Parameters : Nu7Parameters := {
  initialNsmValueBalance := 1
  nsmReissuanceHeight := 1_100
}

private def testPow (minimumDifficulty : Option Nat) (noRetargeting : Bool) : Pow := {
  equihashN := 200
  equihashK := 9
  powLimit := 262_144
  averagingWindow := 17
  maxAdjustUp := 16
  maxAdjustDown := 32
  preBlossomSpacing := 150
  postBlossomSpacing := 75
  noRetargeting
  minDifficultyAfterParentHeight := minimumDifficulty
}

private def baseConsensus : Consensus := {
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
  pow := testPow (some 0) false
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

private def testnet : Consensus := {
  baseConsensus with nu7 := some nu7Parameters
}

private def mainnet : Consensus := {
  testnet with pow := testPow none false
}

private def regtest : Consensus := {
  baseConsensus with
  activations := { baseConsensus.activations with nu7 := none }
  pow := testPow none true
}

private def scheduledUnsupported : Consensus := {
  testnet with nu7 := none
}

private def unscheduledSupported : Consensus := {
  testnet with activations := { testnet.activations with nu7 := none }
}

private def headerFor (index : Nat) : HeaderRecord := {
  hash := 0
  time := 75 * index
  nBits := if index < 85 then 0x03010000 else 0x03020000
  work := 0
}

private def headers : Array HeaderRecord :=
  (List.range historicalHeaderCapacity).toArray.map headerFor

private def lastTime : Nat := 75 * (historicalHeaderCapacity - 1)
private def limitBits : Nat := 0x03040000

#guard historicalHeaderCapacity == 113
#guard postNu7AveragingWindow + medianTimeWindow == historicalHeaderCapacity
#guard sourceNu7ActiveAt testnet (activation - 1) == false
#guard sourceNu7ActiveAt testnet activation == true
#guard sourceNu7ActiveAt scheduledUnsupported activation == false
#guard sourceNu7ActiveAt unscheduledSupported activation == false
#guard sourceTargetSpacing testnet (activation - 1) == 75
#guard sourceTargetSpacing testnet activation == 25
#guard sourceAveragingWindow testnet (activation - 1) == 17
#guard sourceAveragingWindow testnet activation == 102
#guard (targetSpacingAt testnet activation).seconds == 25
#guard averagingWindowAt testnet activation == 102

-- The independent median endpoints are 8025 and 6750 with 17 targets, or
-- 8025 and 375 with 102 targets. The bounded spans for (17,75), (17,25) and
-- (102,25) are 1275, 561 and 3366, yielding targets 130050, 172788, 107712.
private def preActivationBits : Option Nat := some 0x0301fc02
private def activationBits : Option Nat := some 0x0301a4c0

#guard expectedBitsAt testnet (activation - 2) headers lastTime == preActivationBits
#guard expectedLegacyBits testnet.pow ⟨25⟩ (activation - 1) headers lastTime == some 0x0302a2f4
#guard expectedLegacyBits testnet.pow ⟨75⟩ (activation - 1) headers lastTime == preActivationBits
#guard expectedBitsAt scheduledUnsupported (activation - 1) headers lastTime == preActivationBits
#guard expectedBitsAt testnet (activation - 1) headers lastTime == activationBits
#guard expectedBitsAt testnet activation headers lastTime == activationBits

example : SourceDifficulty testnet ⟨activation - 1, headers.toList, lastTime⟩ activationBits := by
  have bits : expectedBitsAt testnet (activation - 1) headers lastTime = activationBits := by decide +kernel
  exact bits ▸ expectedBitsAt_sound testnet (activation - 1) headers lastTime

-- ZIP 259 changes only Testnet at NU7, and its threshold remains strict.
private def testnetBitsAfter (gap : Nat) : Option Nat :=
  expectedBitsAt testnet (activation - 1) headers (lastTime + gap)

private def mainnetBitsAfter (gap : Nat) : Option Nat :=
  expectedBitsAt mainnet (activation - 1) headers (lastTime + gap)

#guard Zcash.Header.Compact.encodeCompact testnet.pow.powLimit == some limitBits
#guard testnetBitsAfter 449 == activationBits
#guard testnetBitsAfter 450 == activationBits
#guard testnetBitsAfter 451 == some limitBits
#guard mainnetBitsAfter 451 == activationBits

-- The configured parent threshold names the first eligible parent, not the
-- last ineligible one. ZIP 208's first eligible candidate is height 299188.
private def testnetActivationFloor : Consensus :=
  { testnet with pow := testPow (some 299_187) false }

#guard expectedBitsAt testnetActivationFloor 299_186 headers (lastTime + 451) == activationBits
#guard expectedBitsAt testnetActivationFloor 299_187 headers (lastTime + 451) == some limitBits

-- Actual Regtest is not the accelerated configured-Testnet deployment. A
-- supplied previous target cannot change the fixed powLimit rule.
#guard !nu7ActiveAt regtest activation
#guard expectedBitsAt regtest (activation - 1) headers (lastTime + 25) == some limitBits
#guard expectedBitsAt regtest (activation - 1) headers (lastTime + 451) == some limitBits

-- Threshold, not merely MeanTarget, is powLimit through the selected window
-- height. This vector has all 102 available ancestors of an early activation.
private def earlyNu7 : Consensus :=
  { testnet with
    activations := { testnet.activations with nu7 := some 102 }
    pow := testPow (some 299_187) false
    subsidy := { testnet.subsidy with fundingPeriodLength := 35_000 } }

private def earlyProfile : Profile :=
  { Tests.HistoricalGenesisFixtures.controlProfile with consensus := earlyNu7 }

private def earlyInput (height : Nat) : DifficultyInput :=
  ⟨height - 1, (List.range height).toArray.map fun index =>
    { hash := 0, time := 25 * index, nBits := limitBits, work := 0 }, 25 * height⟩

private def checksBits (height bits : Nat) : Except RuleError Unit :=
  let input := earlyInput height
  let parent := { Tests.HistoricalGenesisFixtures.controlState with
    profile := earlyProfile, height := input.parentHeight, headers := input.headers }
  let candidate := { Tests.HistoricalGenesisFixtures.controlBlock with
    parentHash := parent.tip, version := 4, time := input.candidateTime, nBits := bits }
  headerChecks parent candidate candidate.time

-- These timestamp/target components exercise the real contextual header
-- check on supplied records; no authenticated raw ancestry is inferred.
#guard validDeployment earlyProfile
#guard (earlyInput 102).calculate earlyNu7 == some limitBits
#guard (earlyInput 102).zebraBits earlyNu7 == some 0x0303e946
#guard (checksBits 102 limitBits).isOk
#guard match checksBits 102 0x0303e946 with | .error (.rejected .prepare .difficulty) => true | _ => false
#guard (earlyInput 103).calculate earlyNu7 == some 0x0303ebaa
#guard (earlyInput 103).zebraBits earlyNu7 == some 0x0303ebaa
#guard (checksBits 103 0x0303ebaa).isOk
#guard match checksBits 103 limitBits with | .error (.rejected .prepare .difficulty) => true | _ => false

-- A bad target within the required suffix is a calculation failure, not a
-- threshold fallback. Invalid zero span fails even with valid samples.
private def malformedHeaders : Array HeaderRecord :=
  headers.set! (headers.size - 1) { headerFor (headers.size - 1) with nBits := 0 }
private def zeroWindow : Consensus :=
  { mainnet with pow := { mainnet.pow with averagingWindow := 0 } }

#guard expectedBitsAt mainnet (activation - 1) malformedHeaders lastTime == none
#guard expectedBitsAt zeroWindow (activation - 2) headers lastTime == none

private def retainedHeaders : Array HeaderRecord :=
  (List.range (historicalHeaderCapacity + 7)).foldl
    (fun retained index => retainHeaders retained (headerFor index)) #[]

#guard retainedHeaders.size == historicalHeaderCapacity

example (prior : Array HeaderRecord) (next : HeaderRecord)
    (bounded : prior.size ≤ historicalHeaderCapacity) :
    (retainHeaders prior next).size ≤ historicalHeaderCapacity :=
  retainHeaders_size_le_capacity prior next bounded

end Tests.HistoricalNu7Difficulty
