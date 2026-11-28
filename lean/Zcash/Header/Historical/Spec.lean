import Zcash.Header.Historical

namespace Zcash.Header.Historical

open Zcash.Network.Historical
open Zcash.Validation.Historical (HeaderRecord median)

def sourceMedianTimePast (headers : Array HeaderRecord) : Nat :=
  median (headers.toList.reverse.take medianTimeWindow |>.map HeaderRecord.time)

def sourceMedianAt (headers : Array HeaderRecord) (index : Nat) : Nat :=
  median (headers.toList.take (index + 1) |>.reverse.take medianTimeWindow |>.map HeaderRecord.time)

/-- ZIP 218 selects all difficulty parameters using the candidate height. -/
def sourceTargetSpacing (consensus : Consensus) (height : Nat) : Nat :=
  if sourceNu7ActiveAt consensus height then postNu7TargetSpacing
  else if sourceActiveAt consensus.activations.blossom height then consensus.pow.postBlossomSpacing
  else consensus.pow.preBlossomSpacing

def sourceAveragingWindow (consensus : Consensus) (height : Nat) : Nat :=
  if sourceNu7ActiveAt consensus height then postNu7AveragingWindow
  else consensus.pow.averagingWindow

/-- The configured min-difficulty field represents Testnet semantics. ZIP 259
changes only its NU7 delay to the fixed 450 seconds; absent means Mainnet and
therefore no shortcut. `noRetargeting` is handled before this rule. -/
def sourceTestnetMinimumDifficultyDelay (consensus : Consensus) (height : Nat) : Option Nat :=
  match consensus.pow.minDifficultyAfterParentHeight with
  | none => none
  | some _ =>
      some (if sourceNu7ActiveAt consensus height then 450
        else sourceTargetSpacing consensus height * 6)

/-- C++ signed division is toward zero. The negative branch is deliberately
separate from natural-number division. -/
def sourceTruncDiv (numerator : Int) (denominator : Nat) : Int :=
  if denominator = 0 then 0
  else if numerator < 0 then -((-numerator) / denominator)
  else numerator / denominator

/-- Independent source spelling of the candidate-height compact-target
selection. The Testnet exception is checked before averaging and keeps ZIP
259's strict `> 450` condition; DigiShield arithmetic stays signed. -/
def sourceExpectedBits (consensus : Consensus) (parentHeight : Nat) (headers : Array HeaderRecord)
    (candidateTime : Nat) : Option Nat :=
  let pow := consensus.pow
  let height := parentHeight + 1
  let window := sourceAveragingWindow consensus height
  let limit := Zcash.Header.Compact.encodeCompact pow.powLimit
  if pow.noRetargeting then limit
  else match headers[headers.size - 1]? with
  | none => limit
  | some last =>
    if match sourceTestnetMinimumDifficultyDelay consensus height with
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
        let span : Int := (window * sourceTargetSpacing consensus height : Nat)
        let firstIndex := headers.size - window - 1
        let actual : Int := (sourceMedianTimePast headers : Int) - (sourceMedianAt headers firstIndex : Int)
        let adjusted := span + sourceTruncDiv (actual - span) 4
        let minimum := (span * (100 - pow.maxAdjustUp)) / 100
        let maximum := (span * (100 + pow.maxAdjustDown)) / 100
        let bounded := max minimum (min maximum adjusted)
        if span ≤ 0 || bounded ≤ 0 then none
        else
          let target := min pow.powLimit ((values.sum / window) / Int.toNat span * Int.toNat bounded)
          Zcash.Header.Compact.encodeCompact target

end Zcash.Header.Historical
