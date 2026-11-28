import Zcash.Header.Historical

namespace Zcash.Header.Historical

open Zcash.Network.Historical
open Zcash.Validation.Historical (HeaderRecord median)

def medianTimePast (headers : Array HeaderRecord) : Nat :=
  median (headers.toList.reverse.take medianTimeWindow |>.map HeaderRecord.time)

private def medianAt (headers : Array HeaderRecord) (index : Nat) : Nat :=
  median (headers.toList.take (index + 1) |>.reverse.take medianTimeWindow |>.map HeaderRecord.time)

/-- C++ signed integer division truncates toward zero; Lean's natural division
must not be used for the negative DigiShield adjustment. -/
def truncDiv (numerator : Int) (denominator : Nat) : Int :=
  if denominator = 0 then 0
  else if numerator < 0 then -((-numerator) / denominator)
  else numerator / denominator

private def compactPowLimit (pow : Pow) : Option Nat := Zcash.Header.Compact.encodeCompact pow.powLimit

/-- The min-difficulty configuration denotes Testnet semantics. NU7 changes
only that Testnet delay to 450 seconds; Mainnet has no configuration and
Regtest returns before this branch through `noRetargeting`. -/
def testnetMinimumDifficultyDelayAt (consensus : Consensus) (height : Nat) : Option Nat :=
  match consensus.pow.minDifficultyAfterParentHeight with
  | none => none
  | some _ =>
      some (if nu7ActiveAt consensus height then 450
        else (targetSpacingAt consensus height).seconds * 6)

/-- Compatibility entry point for callers that explicitly select one legacy
spacing and one configured window. Candidate-height NU7 callers use
`expectedBitsAt` below. -/
def expectedBits (pow : Pow) (spacing : Spacing)
    (parentHeight : Nat) (headers : Array HeaderRecord) (candidateTime : Nat) : Option Nat :=
  let limit := compactPowLimit pow
  if pow.noRetargeting then
    match headers[headers.size - 1]? with
    | none => limit
    | some last => some last.nBits
  else match headers[headers.size - 1]? with
    | none => limit
    | some last =>
      if match pow.minDifficultyAfterParentHeight with
        | some start => start ≤ parentHeight && candidateTime > last.time + spacing.seconds * 6
        | none => false then limit
      else if headers.size ≤ pow.averagingWindow then limit
      else
        let targets := (headers.toList.reverse.take pow.averagingWindow).mapM
          (fun header => Zcash.Header.Compact.decodeCompact header.nBits)
        match targets with
        | none => none
        | some values =>
          let span : Int := (pow.averagingWindow * spacing.seconds : Nat)
          let firstIndex := headers.size - pow.averagingWindow - 1
          let actual : Int := (medianTimePast headers : Int) - (medianAt headers firstIndex : Int)
          let adjusted := span + truncDiv (actual - span) 4
          let minimum := (span * (100 - pow.maxAdjustUp)) / 100
          let maximum := (span * (100 + pow.maxAdjustDown)) / 100
          let bounded := max minimum (min maximum adjusted)
          if span ≤ 0 || bounded ≤ 0 then none
          else
            let target := min pow.powLimit ((values.sum / pow.averagingWindow) / Int.toNat span * Int.toNat bounded)
            Zcash.Header.Compact.encodeCompact target

/-- Candidate-height execution of ZIP 218/259 difficulty selection. The
candidate's NU7 policy selects the 25-second spacing, 102-header window, and
strict Testnet 450-second exception together. -/
def expectedBitsAt (consensus : Consensus) (parentHeight : Nat) (headers : Array HeaderRecord)
    (candidateTime : Nat) : Option Nat :=
  let pow := consensus.pow
  let height := parentHeight + 1
  let window := averagingWindowAt consensus height
  let spacing := targetSpacingAt consensus height
  let limit := compactPowLimit pow
  if pow.noRetargeting then limit
  else match headers[headers.size - 1]? with
  | none => limit
  | some last =>
    if match testnetMinimumDifficultyDelayAt consensus height with
      | some delay =>
          match pow.minDifficultyAfterParentHeight with
          | some start => start ≤ parentHeight && candidateTime > last.time + delay
          | none => false
      | none => false then limit
    else if headers.size ≤ window then limit
    else
      let targets := (headers.toList.reverse.take window).mapM
        (fun header => Zcash.Header.Compact.decodeCompact header.nBits)
      match targets with
      | none => none
      | some values =>
        let span : Int := (window * spacing.seconds : Nat)
        let firstIndex := headers.size - window - 1
        let actual : Int := (medianTimePast headers : Int) - (medianAt headers firstIndex : Int)
        let adjusted := span + truncDiv (actual - span) 4
        let minimum := (span * (100 - pow.maxAdjustUp)) / 100
        let maximum := (span * (100 + pow.maxAdjustDown)) / 100
        let bounded := max minimum (min maximum adjusted)
        if span ≤ 0 || bounded ≤ 0 then none
        else
          let target := min pow.powLimit ((values.sum / window) / Int.toNat span * Int.toNat bounded)
          Zcash.Header.Compact.encodeCompact target

/-- Retain the largest candidate-selected context before activation as well as
after it; waiting until NU7 would already have discarded required ancestors. -/
def retainHeaders (headers : Array HeaderRecord) (next : HeaderRecord) : Array HeaderRecord :=
  if headers.size < historicalHeaderCapacity then headers.push next
  else (headers.extract 1 headers.size).push next

end Zcash.Header.Historical
