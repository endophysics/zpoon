import Zcash.Header.Historical

namespace Zcash.Header.Historical

open Zcash.Network.Historical
open Zcash.Validation.Historical (HeaderRecord median)

def sourceMedianTimePast (headers : Array HeaderRecord) : Nat :=
  median (headers.toList.reverse.take 11 |>.map HeaderRecord.time)

def sourceMedianAt (headers : Array HeaderRecord) (index : Nat) : Nat :=
  median (headers.toList.take (index + 1) |>.reverse.take 11 |>.map HeaderRecord.time)

def sourceTargetSpacing (consensus : Consensus) (height : Nat) : Nat :=
  if sourceActiveAt consensus.activations.blossom height then consensus.pow.postBlossomSpacing
  else consensus.pow.preBlossomSpacing

/-- C++ signed division is toward zero. The negative branch is deliberately
separate from natural-number division. -/
def sourceTruncDiv (numerator : Int) (denominator : Nat) : Int :=
  if denominator = 0 then 0
  else if numerator < 0 then -((-numerator) / denominator)
  else numerator / denominator

/-- Source spelling of the compact-target selection. The min-difficulty
exception precedes the averaging fallback, and the DigiShield adjustment stays
signed until its checked conversion to a target factor. -/
def sourceExpectedBits (consensus : Consensus) (parentHeight : Nat) (headers : Array HeaderRecord) (candidateTime : Nat) : Option Nat :=
  let pow := consensus.pow
  let height := parentHeight + 1
  let limit := Zcash.Header.Compact.encodeCompact pow.powLimit
  if pow.noRetargeting then
    match headers[headers.size - 1]? with
    | none => limit
    | some last => some last.nBits
  else match headers[headers.size - 1]? with
  | none => limit
  | some last =>
    if match pow.minDifficultyAfterParentHeight with
      | some start => parentHeight > start && candidateTime > last.time + sourceTargetSpacing consensus height * 6
      | none => false then limit
    else if headers.size ≤ pow.averagingWindow then limit
    else
      let targets := (headers.toList.reverse.take pow.averagingWindow).mapM
        (fun header => Zcash.Header.Compact.decodeCompact header.nBits)
      match targets with
      | none => none
      | some values =>
        let span : Int := (pow.averagingWindow * sourceTargetSpacing consensus height : Nat)
        let firstIndex := headers.size - pow.averagingWindow - 1
        let actual : Int := (sourceMedianTimePast headers : Int) - (sourceMedianAt headers firstIndex : Int)
        let adjusted := span + sourceTruncDiv (actual - span) 4
        let minimum := (span * (100 - pow.maxAdjustUp)) / 100
        let maximum := (span * (100 + pow.maxAdjustDown)) / 100
        let bounded := max minimum (min maximum adjusted)
        if span ≤ 0 || bounded ≤ 0 then none
        else
          let target := min pow.powLimit ((values.sum / pow.averagingWindow) / Int.toNat span * Int.toNat bounded)
          Zcash.Header.Compact.encodeCompact target

end Zcash.Header.Historical
