import Zcash.Header.Historical

namespace Zcash.Header.Historical

open Zcash.Network.Historical
open Zcash.Validation.Historical (HeaderRecord median)

def medianTimePast (headers : Array HeaderRecord) : Nat :=
  median (headers.toList.reverse.take 11 |>.map HeaderRecord.time)

private def medianAt (headers : Array HeaderRecord) (index : Nat) : Nat :=
  median (headers.toList.take (index + 1) |>.reverse.take 11 |>.map HeaderRecord.time)

/-- C++ signed integer division truncates toward zero; Lean's natural division
must not be used for the negative DigiShield adjustment. -/
def truncDiv (numerator : Int) (denominator : Nat) : Int :=
  if denominator = 0 then 0
  else if numerator < 0 then -((-numerator) / denominator)
  else numerator / denominator

private def compactPowLimit (pow : Pow) : Option Nat := Zcash.Header.Compact.encodeCompact pow.powLimit

/-- Exact source ordering: the testnet min-difficulty exception is tested before
DigiShield averaging, and the averaging adjustment uses signed truncation. -/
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
        | some start => parentHeight > start && candidateTime > last.time + spacing.seconds * 6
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

def retainHeaders (headers : Array HeaderRecord) (next : HeaderRecord) : Array HeaderRecord :=
  if headers.size < 28 then headers.push next else (headers.extract 1 headers.size).push next

end Zcash.Header.Historical
