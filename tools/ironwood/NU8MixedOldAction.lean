import Zcash.Block.Supported.Exec
import Zcash.Experimental.NU8.Acceptance.LocalActionCheck
import Zcash.Experimental.NU8.Coins.FrameExec
import Zcash.Primitives.Sha256.Exec
import Zcash.Validation.Historical.Ironwood.LocalDecision

/-! Run this source-level client with the configured NU6.3 profile and retained
fork blocks `fast422.raw` and `fast424.raw`. Their original signed transactions
have no transparent spends. This checks authorization, not block admission. -/
namespace NU8MixedOldAction

open Zcash.Encoding.Fields Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical.ActionAuthorization (TxView Pool)
open Zcash.Validation.Historical.Ironwood
open Zcash.Validation.Historical.MixedBlockProjection (fingerprintValue headerIdentity rawDigestHex)
open Zcash.Primitives.Sha256 (hash)

structure Fixture where
  job : MixedShielded.Job
  owner : LocalActionCheck.Owner
  tail : Zcash.Pools.Orchard.WireV5.Tail.View

private def fixture (profile : String) (height : Nat) (pool : MixedShielded.OldPool)
    (raw : ByteArray) : Except String Fixture := do
  let block ← (Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩).mapError fun _ => "block framing"
  let some tx := block.transactions[1]? | throw "transaction ordinal"
  let (view, actionPool) : TxView × Pool ← match tx, pool with
    | .v5 v, .orchard => pure (.v5 v, .orchard)
    | .v6 v, .ironwood => pure (.v6 v, .ironwood)
    | _, _ => throw "transaction version and pool"
  let span := view.span
  let frame ← Coins.readFrame ⟨view.branch, height, span.length⟩ ⟨1, ⟨raw, span.start, span.stop⟩, .all⟩
  if !frame.inputs.isEmpty then throw "fixture needs transparent previous outputs"
  let .old row ← MixedShielded.old 1 ⟨frame, []⟩ view | throw "old row"
  if pool ∉ row.pools then throw "absent pool"
  let some component := view.region actionPool | throw "absent component"
  let some tail := component.tail | throw "absent tail"
  let cut : Fees.Cut := ⟨profile, Fees.revision, none, 1250000000,
    block.header.parentHash.toWireBytes, height - 1, height⟩
  let owner : LocalActionCheck.Owner := ⟨1, height, cut,
    headerIdentity hash (block.header.span.extract raw), fingerprintValue (hash raw), 1⟩
  return ⟨.old row pool, owner, tail⟩

private def positive (label : String) (f : Fixture) (count : Nat) : Except String Unit := do
  match LocalActionCheck.run LocalDecision.check f.owner f.job with
  | .error e => throw s!"{label}: {repr e}"
  | .ok none => throw s!"{label}: no check"
  | .ok (some accepted) =>
    if accepted.residual.input.actions.length != count then throw s!"{label}: wrong Action count"

private def replace (raw : ByteArray) (site : Span) (bytes : ByteArray) : Except String ByteArray :=
  if bytes.size != site.length then .error "signature length"
  else .ok (raw.extract 0 site.start ++ bytes ++ raw.extract site.stop raw.size)

private def check (profile : String) (raw5 raw6 : ByteArray) : Except String Unit := do
  let v5 ← fixture profile 422 .orchard raw5
  let v6 ← fixture profile 424 .ironwood raw6
  positive "V5 Orchard" v5 2
  positive "V6 Ironwood" v6 1
  let [first, second] := v5.tail.actionSigs | throw "expected two V5 SpendAuth sites"
  let firstBytes := first.extract raw5
  let otherBinding := v6.tail.bindingSig.extract raw6
  if firstBytes == second.extract raw5 || otherBinding == v5.tail.bindingSig.extract raw5 then
    throw "original signature bytes are not distinguishable"
  -- Leave the first spend, effects and proof untouched. Substitute two
  -- genuine signatures at the wrong sites: full checking must fail at the
  -- second SpendAuth before Binding, while the residual must reach Binding.
  let changed ← replace raw5 second firstBytes
  let changed ← replace changed v5.tail.bindingSig otherBinding
  let negative ← fixture profile 422 .orchard changed
  match LocalActionCheck.run LocalDecision.check negative.owner negative.job with
  | .error (.spend 1) => pure ()
  | .error e => throw s!"expected SpendAuth ordinal 1, got {repr e}"
  | .ok _ => throw "accepted misplaced SpendAuth and Binding signatures"
  match LocalActionCheck.runResidual LocalDecision.check negative.owner negative.job with
  | .error .binding => pure ()
  | .error e => throw s!"expected residual Binding rejection, got {repr e}"
  | .ok _ => throw "accepted misplaced Binding signature"

end NU8MixedOldAction

def main (args : List String) : IO Unit := do
  let [profile, v5, v6] := args | throw (IO.userError "usage: NU8MixedOldAction PROFILE FAST422 FAST424")
  let profile := Zcash.Validation.Historical.MixedBlockProjection.rawDigestHex
    (Zcash.Primitives.Sha256.hash (← IO.FS.readBinFile profile))
  match NU8MixedOldAction.check profile (← IO.FS.readBinFile v5) (← IO.FS.readBinFile v6) with
  | .error message => throw (IO.userError message)
  | .ok () => IO.println "V5 Orchard (2), V6 Ironwood (1), ordered SpendAuth and residual Binding rejection"
