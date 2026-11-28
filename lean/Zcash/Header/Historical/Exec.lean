import Zcash.Header.Historical
import Zcash.Header.Historical.Context

namespace Zcash.Header.Historical

open Zcash.Network.Historical
open Zcash.Validation.Historical (HeaderRecord median)

def medianTimePast (headers : Array HeaderRecord) : Nat :=
  median (headers.toList.reverse.take medianTimeWindow |>.map HeaderRecord.time)

/-- Median of the retained prefix ending at the specified position. -/
def medianAt (headers : Array HeaderRecord) (index : Nat) : Nat :=
  median (headers.toList.take (index + 1) |>.reverse.take medianTimeWindow |>.map HeaderRecord.time)

/-- C++ signed integer division truncates toward zero; Lean's natural division
must not be used for the negative DigiShield adjustment. -/
def truncDiv (numerator : Int) (denominator : Nat) : Int :=
  if denominator = 0 then 0
  else if numerator < 0 then -((-numerator) / denominator)
  else numerator / denominator

/-- The min-difficulty configuration denotes Testnet semantics. NU7 changes
only that Testnet delay to 450 seconds; Mainnet has no configuration and
Regtest returns before this branch through `noRetargeting`. -/
def testnetMinimumDifficultyDelayAt (consensus : Consensus) (height : Nat) : Option Nat :=
  match consensus.pow.minDifficultyAfterParentHeight with
  | none => none
  | some _ =>
      some (if nu7ActiveAt consensus height then 450
        else (targetSpacingAt consensus height).seconds * 6)

@[inline] def testnetMinimumDifficultyAt (consensus : Consensus) (parentHeight parentTime candidateTime : Nat) : Bool :=
  match testnetMinimumDifficultyDelayAt consensus (parentHeight + 1) with
  | some delay =>
      match consensus.pow.minDifficultyAfterParentHeight with
      | some start => start ≤ parentHeight && candidateTime > parentTime + delay
      | none => false
  | none => false

@[inline] def adjustedTargetBits (pow : Pow) (window spacing total parentMedian olderMedian : Nat) : Option Nat :=
  let span : Int := (window * spacing : Nat)
  let actual : Int := (parentMedian : Int) - (olderMedian : Int)
  let adjusted := span + truncDiv (actual - span) 4
  let minimum := (span * (100 - pow.maxAdjustUp)) / 100
  let maximum := (span * (100 + pow.maxAdjustDown)) / 100
  let bounded := max minimum (min maximum adjusted)
  if span ≤ 0 || bounded ≤ 0 then none
  else
    let target := min pow.powLimit ((total / window) / Int.toNat span * Int.toNat bounded)
    Zcash.Header.Compact.encodeCompact target

@[inline] def retargetBits (pow : Pow) (window : Nat) (spacing : Spacing)
    (headers : Array HeaderRecord) : Option Nat :=
  let targets := (headers.toList.reverse.take window).mapM
    (fun header => Zcash.Header.Compact.decodeCompact header.nBits)
  match targets with
  | none => none
  | some values =>
    let firstIndex := headers.size - window - 1
    adjustedTargetBits pow window spacing.seconds values.sum (medianTimePast headers) (medianAt headers firstIndex)

/-- Compatibility entry point for callers that explicitly select one legacy
spacing and one configured window. Candidate-height NU7 callers use
`expectedBitsAt` below. -/
def expectedBits (pow : Pow) (spacing : Spacing)
    (parentHeight : Nat) (headers : Array HeaderRecord) (candidateTime : Nat) : Option Nat :=
  let limit := Zcash.Header.Compact.encodeCompact pow.powLimit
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
      else retargetBits pow pow.averagingWindow spacing headers

/-- Candidate-height execution of ZIP 218/259 difficulty selection. The
candidate's NU7 policy selects the 25-second spacing, 102-header window, and
strict Testnet 450-second exception together. -/
def expectedBitsAt (consensus : Consensus) (parentHeight : Nat) (headers : Array HeaderRecord)
    (candidateTime : Nat) : Option Nat :=
  let pow := consensus.pow
  let height := parentHeight + 1
  let window := averagingWindowAt consensus height
  let spacing := targetSpacingAt consensus height
  let limit := Zcash.Header.Compact.encodeCompact pow.powLimit
  if pow.noRetargeting then limit
  else match headers[headers.size - 1]? with
  | none => limit
  | some last =>
    if testnetMinimumDifficultyAt consensus parentHeight last.time candidateTime then limit
    else if headers.size ≤ window then limit
    else retargetBits pow window spacing headers

/-- The calculator's typed supplied input. `headers` are chronological,
oldest first. The cache is not evidence of chain ancestry. -/
structure DifficultyInput where
  parentHeight : Nat
  headers : Array HeaderRecord
  candidateTime : Nat

def DifficultyInput.sourceContext (input : DifficultyInput) : DifficultyContext :=
  ⟨input.parentHeight, input.headers.toList, input.candidateTime⟩

@[inline] def DifficultyInput.calculate (input : DifficultyInput) (consensus : Consensus) : Option Nat :=
  expectedBitsAt consensus input.parentHeight input.headers input.candidateTime

/-- Retain the largest candidate-selected context before activation as well as
after it; waiting until NU7 would already have discarded required ancestors. -/
def retainHeaders (headers : Array HeaderRecord) (next : HeaderRecord) : Array HeaderRecord :=
  if headers.size < historicalHeaderCapacity then headers.push next
  else (headers.extract 1 headers.size).push next

end Zcash.Header.Historical
