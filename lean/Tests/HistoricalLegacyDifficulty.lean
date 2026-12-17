module

public import Zcash.Header.Historical.Exec

@[expose] public section

namespace Tests.HistoricalLegacyDifficulty

open Zcash.Header.Historical (Spacing retargetBits)
open Zcash.Network.Historical (Pow)
open Zcash.Validation.Historical (HeaderRecord)

/-- Test-only control with manually selected legacy spacing and window. It keeps
its six-spacing gap and parent-target freeze for the historical comparisons;
production uses `Zcash.Header.Historical.expectedBitsAt`. -/
def expectedLegacyBits (pow : Pow) (spacing : Spacing)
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

end Tests.HistoricalLegacyDifficulty
