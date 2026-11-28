import Zcash.Header.Historical.Proofs

namespace Tests.HistoricalNu7Difficulty

open Zcash.Network.Historical
open Zcash.Header.Historical
open Zcash.Validation.Historical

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

-- The same nonuniform ancestors select 17 targets before activation and 102
-- targets at activation. Holding the 25-second spacing fixed isolates the
-- window distinction; changing the spacing then gives a third result.
private def preActivationBits : Option Nat :=
  sourceExpectedBits testnet (activation - 2) headers lastTime

private def activationBits : Option Nat :=
  sourceExpectedBits testnet (activation - 1) headers lastTime

private def oldWindowNewSpacingBits : Option Nat :=
  expectedBits testnet.pow ⟨postNu7TargetSpacing⟩ (activation - 1) headers lastTime

private def oldWindowOldSpacingBits : Option Nat :=
  expectedBits testnet.pow ⟨75⟩ (activation - 1) headers lastTime

#guard preActivationBits.isSome
#guard activationBits.isSome
#guard oldWindowNewSpacingBits.isSome
#guard oldWindowOldSpacingBits.isSome
#guard activationBits != oldWindowNewSpacingBits
#guard oldWindowNewSpacingBits != oldWindowOldSpacingBits
#guard activationBits != preActivationBits
#guard sourceExpectedBits scheduledUnsupported (activation - 1) headers lastTime == preActivationBits
#guard expectedBitsAt testnet (activation - 1) headers lastTime == activationBits

example : expectedBitsAt testnet (activation - 1) headers lastTime =
    sourceExpectedBits testnet (activation - 1) headers lastTime :=
  expectedBits_matches_source testnet (activation - 1) headers lastTime

-- ZIP 259 changes only Testnet at NU7, and its threshold remains strict.
private def testnetBitsAfter (gap : Nat) : Option Nat :=
  expectedBitsAt testnet (activation - 1) headers (lastTime + gap)

private def mainnetBitsAfter (gap : Nat) : Option Nat :=
  expectedBitsAt mainnet (activation - 1) headers (lastTime + gap)

#guard Zcash.Header.Compact.encodeCompact testnet.pow.powLimit == some limitBits
#guard testnetBitsAfter 449 == testnetBitsAfter 450
#guard testnetBitsAfter 450 != some limitBits
#guard testnetBitsAfter 451 == some limitBits
#guard mainnetBitsAfter 451 == testnetBitsAfter 450
#guard mainnetBitsAfter 451 != some limitBits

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
  { testnet with activations := { testnet.activations with nu7 := some 102 } }

private def earlyHeaders (count : Nat) : Array HeaderRecord :=
  (List.range count).toArray.map fun index =>
    { hash := 0, time := 25 * index, nBits := limitBits, work := 0 }

#guard expectedBitsAt earlyNu7 101 (earlyHeaders 102) 2550 == some limitBits
#guard expectedBitsAt earlyNu7 102 (earlyHeaders 103) 2575 == some 0x0303EBAA

private def retainedHeaders : Array HeaderRecord :=
  (List.range (historicalHeaderCapacity + 7)).foldl
    (fun retained index => retainHeaders retained (headerFor index)) #[]

#guard retainedHeaders.size == historicalHeaderCapacity

example (prior : Array HeaderRecord) (next : HeaderRecord)
    (bounded : prior.size ≤ historicalHeaderCapacity) :
    (retainHeaders prior next).size ≤ historicalHeaderCapacity :=
  retainHeaders_size_le_capacity prior next bounded

end Tests.HistoricalNu7Difficulty
