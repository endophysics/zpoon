module

import Tests.HistoricalSourceDomain
import Tests.NU8Source
import Zcash.Runtime.Historical.MixedBlockProbe
meta import Tests.HistoricalSourceDomain
meta import Tests.NU8Source
meta import Zcash.Runtime.Historical.MixedBlockProbe

open Lean
open Zcash.Validation.Historical
open Tests.HistoricalSourceDomain (nu8Parent)
open Zcash.Runtime.Historical.MixedBlockProbe (observeRawPreparation)

private def frame (job : Nat) (source : String := "00") : String :=
  (Json.mkObj [("id", toJson s!"raw-{job}"), ("job", toJson job),
    ("sourceHex", toJson source), ("start", toJson (0 : Nat)),
    ("limit", toJson (source.length / 2)), ("parentHistoryRoot", .null)]).compress

private def runCase (id : String) (height : Nat) : IO Unit := do
  let parent := { nu8Parent with height := height }
  let first ← observeRawPreparation parent (frame 1)
  let second ← observeRawPreparation parent (frame 2)
  let expectedKind := if height < 599 then "source" else "capability"
  let expectedCode := if height < 599 then "truncated" else "nu8"
  for observation in [first, second] do
    unless (observation.getObjValAs? String "kind").toOption == some expectedKind &&
        (observation.getObjValAs? String "code").toOption == some expectedCode &&
        (observation.getObjValAs? Bool "stateUnchanged").toOption == some true &&
        (observation.getObjValAs? Nat "providerCalls").toOption == some 0 do
      throw (IO.userError s!"{id}: unexpected raw observation {observation.compress}")
  IO.println (Json.mkObj [("id", toJson id), ("outcome", toJson "passed"),
    ("caseScope", toJson "supplied-state raw mixed preparation"),
    ("parentHeight", toJson height), ("candidateHeight", toJson (height + 1)),
    ("cutoffHeight", toJson (600 : Nat)), ("observations", toJson [first, second])]).compress

-- Any pure digest demand is also observable: the consumer requires empty stderr.
private def unexpectedDigest (input : ByteArray) : Zcash.Primitives.Sha256.Digest :=
  dbgTrace s!"unexpected pure digest of {input.size} bytes" fun _ =>
    ⟨⟨Array.replicate 32 0⟩, by decide⟩

private def oldFormat : IO Unit := do
  let input ← IO.getStdin
  let source := (← input.getLine).trimAscii.toString
  let bytes ← IO.ofExcept (Zcash.Runtime.LegacyIdentity.decodeHex (toJson source))
  let cursor : Zcash.Encoding.Fields.Cursor := ⟨bytes, 0, bytes.size⟩
  let .ok plan := MixedBlockProjection.planExact cursor
    | throw (IO.userError "incomplete historical block")
  let [.v5 _ _] := plan.transactions
    | throw (IO.userError "expected the historical V5 coinbase alone")
  -- Same complete bytes reach the first digest request immediately below the cut.
  let below ← observeRawPreparation { nu8Parent with height := 598 } (frame 1 source)
  for height in [599, 600] do
    let parent := { nu8Parent with height := height }
    let .error (.prepare (.unsupported .nu8)) :=
        MixedBlockValidation.prepare unexpectedDigest (fun _ => unexpectedDigest) parent cursor 0
      | throw (IO.userError "pure route did not refuse NU8")
    let staged ← observeRawPreparation parent (frame (height - 597) source)
    IO.println (Json.mkObj [("id", toJson s!"old-format-{height+1}"), ("below", below),
      ("parentHeight", toJson height), ("pure", toJson "unsupportedNu8"), ("staged", staged)]).compress

public def main (args : List String) : IO Unit := do
  if args == ["old-format"] then return ← oldFormat
  unless args.isEmpty do throw (IO.userError "unexpected arguments")
  runCase "raw-below-malformed" 598
  runCase "raw-at-malformed" 599
  runCase "raw-after-malformed" 600
  let pairs := fun values : List (UInt8 × UInt8) => values.map fun (id, variant) => [id.toNat, variant.toNat]
  IO.println (Json.mkObj [("id", toJson "draft-registries"), ("outcome", toJson "passed"),
    ("branchId", toJson Zcash.Network.NU8.branchId.toNat),
    ("activeBundles", toJson (pairs Zcash.Network.NU8.activeBundleIds)),
    ("activeSighashes", toJson (pairs Zcash.Network.NU8.activeSighashVariants))]).compress
