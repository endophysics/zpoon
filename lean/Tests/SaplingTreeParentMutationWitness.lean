module

import Lean
import Zcash.Validation.Historical.SaplingTreeValidation
meta import Zcash.Validation.Historical.SaplingTreeValidation

open Lean Zcash.Network.Historical Zcash.Validation.Historical
open Zcash.Validation.Historical.SaplingTreeValidation

private def profile : Profile :=
  { profileId := "sapling-parent-control", profileSha256 := "", zebraCompatible := true
    consensus :=
      { genesis :=
          { blockHash := 0, rawSha256 := 0, rawHex := "", emptySproutRoot := 0
            emptySproutFrontier := ByteArray.empty, emptySaplingRoot := 0
            emptySaplingFrontier := ByteArray.empty }
        activations :=
          { overwinter := some 1, sapling := some 2, blossom := some 3, heartwood := some 4
            canopy := some 5, nu5 := some 6, nu6 := some 7, nu6_1 := some 8, nu6_2 := some 9
            nu6_3 := some 10, nu7 := some 12 }
        pow :=
          { equihashN := 48, equihashK := 5, powLimit := 65535, averagingWindow := 17
            maxAdjustUp := 16, maxAdjustDown := 32, preBlossomSpacing := 150
            postBlossomSpacing := 75, noRetargeting := true, minDifficultyAfterParentHeight := none }
        subsidy :=
          { maxMoney := 2_100_000_000_000_000, maxSubsidy := 0, slowStartInterval := 0
            preBlossomHalvingInterval := 24, postBlossomHalvingInterval := 48, coinbaseMaturity := 100
            coinbaseMustBeShielded := false, founders := #[], fundingPeriodLength := 1
            fundingStreams := #[] }
        exceptions :=
          { localFutureSeconds := 0, mtpFutureFirstHeight := none, mtpFutureSeconds := 0
            zip209Enabled := false, sproutBalanceCheckpoint := none }
        nu7 := some ⟨0, 12⟩ } }

private def parent (count : Nat) : NotePoolState :=
  ⟨true, ⟨0, ⟨#[0, 0, 0]⟩, count⟩, ∅, ∅, 0⟩

private def observed (count : Nat) : String :=
  match checkParent profile (parent count) with
  | .ok _ => "ok"
  | .error .parentCount => "parentCount"
  | .error _ => "other"

public def main : IO Unit := do
  IO.println (Json.mkObj [("valid", toJson (observed 0)),
                         ("wrongCount", toJson (observed 1))]).compress
