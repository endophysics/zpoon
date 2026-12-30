module

import all Zcash.Runtime.Historical.MixedBlockProbe
import all Zcash.Runtime.Historical.NoteTree
import Zcash.Validation.Historical.ConcreteSinsemilla
import all Zcash.Runtime.Historical.Pallas.Transport
import Zcash.Validation.Historical.RedPallas.Route
import Zcash.Runtime.Historical.Pedersen
import Zcash.Runtime.Historical.RecoveryLocal
import Zcash.Validation.Historical.ScriptLocal

open Lean Zcash.Primitives.Historical Zcash.Runtime.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.RedPallas
open Zcash.Runtime.Historical.MixedBlockProbe

namespace Zcash.Runtime.Historical.LocalSignatures

private def association : Refusal := plain ("association", "redpallas-report")

-- The compact Receipt deliberately does not retain SDK inputs. Decode each
-- attachment at the same physical position, never by job lookup or count.
private def attachments (finalize : Json) (receipts : List Receipt) : Except Refusal Attachments := do
  let frames ← (finalize.getObjVal? "receipts" >>= Json.getArr?).mapError fun _ => association
  -- Standalone JoinSplit authorization adds only these rows; they never
  -- carry Action attachments. The remaining rows still match by position.
  let standalone := frames.size != receipts.length
  let rec go (i : Nat) : List Receipt → Except Refusal Attachments
    | [] => if i = frames.size then .ok [] else .error association
    | receipt :: rest => do
      if standalone && receipt.job.kind == .joinSplitSignature then
        return none :: (← go i rest)
      let some frame := frames[i]? | throw association
      let report ← match frame.getObjVal? "actionAuthorization" with
        | .error _ => pure none
        | .ok observation => do
          let inputs ← (Pallas.Transport.readSdk observation).mapError fun _ => association
          (Pallas.Transport.checkShape receipt inputs).mapError fun _ => association
          pure (some inputs)
      return report :: (← go (i + 1) rest)
  go 0 receipts

private def actionSignatures (job : Job) : Bool :=
  job.kind == .orchardSignatures || job.kind == .ironwoodSignatures

private def signatureFailure (kind : String) (job : Job) (failure : RedPallas.Failure) : Refusal :=
  let (code, action) := match failure with
    | .spend ordinal => ("spend", toJson ordinal)
    | .binding => ("binding", Json.null)
  let pool := if job.kind == .orchardVerify || job.kind == .orchardSignatures then "orchard" else "ironwood"
  { failure := (kind, code), detail := some (Json.mkObj [
    ("txIndex", toJson job.txIndex), ("pool", toJson pool), ("action", action)]) }

private def failure : RedPallas.Error → Refusal
  | .association => association
  | .source error => plain ("source", (Pallas.Transport.errorFields error).1)
  | .invalid job e => signatureFailure "signature-invalid" job e
  | .disagreement job e => signatureFailure "disagreement" job e
  | .nativeItem job =>
    plain ("provider", if actionSignatures job then "redpallas-signatures" else "redpallas-item")
  | .validation e => validationFailure e

/-- A recognized terminal native failure ends the attachment stream. Check
    every reached Action against the original prepared jobs, but never demand
    a report for an unexecuted job. This is not a full inventory certificate. -/
private def inspectReached (scope : MixedBlockValidation.Prepared) (mode : MixedBlockValidation.ReceiptMode)
    (jobs : List Job) (receipts : List Receipt) (reports : Attachments) : Decision :=
  let reached := if exactFailedPrefix scope.prepared jobs receipts then jobs.take receipts.length else jobs
  match collect scope reached receipts reports mode with
  | .error e => ⟨[], .error e⟩
  | .ok items => ⟨items, checkItems items⟩

private def authorize : SignatureCheck := fun finalize scope mode jobs receipts =>
  match attachments finalize receipts with
  | .error error => (.arr #[], .error (none, error))
  | .ok reports =>
    let checked := inspectReached scope mode jobs receipts reports
    let rows := checked.items.toArray.map fun item => Json.mkObj [
      ("job", ((Protocol.encodeJobs [item.job]).getArrVal? 0).toOption.getD .null),
      ("actionAuthorization", Pallas.Transport.sdkJson item.inputs (actionSignatures item.job))]
    (.arr rows, checked.verdict.mapError fun e =>
      let owner := match e with
        | .invalid job _ | .disagreement job _ | .nativeItem job => some job
        | .association | .source _ | .validation _ => none
      (owner, failure e))

/-- Serialize the observed local pair, including the actual echoed request.
No backend is opened and nothing is parsed back into the validator. -/
private def observe (rounds : IO.Ref (Array Json)) (request : NoteTreeStaged.Request)
    (response : Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)) : Transport Unit := do
  let .ok replies := response | return ()
  let render := fun req => liftRefusal <| (NoteTree.requestJson req).mapError fun e =>
    validationFailure (.noteTreeTransport e)
  let call ← render request
  let records ← replies.mapM fun reply => do
    let echo ← render reply.echo
    let value := reply.result.map fun node =>
      Lean.Json.str (Zcash.Runtime.LegacyIdentity.encodeHex (Zcash.Pools.Orchard.NoteTree.nodeBytes node))
    pure (Json.mkObj [("request", echo), ("result", value.getD .null)])
  liftM (rounds.modify (·.push (Json.mkObj [("request", call), ("replies", .arr records.toArray)])) : IO Unit)

private def sinsemilla : LocalNotes where
  exchange rounds request := do
    let response := ConcreteSinsemilla.exchange request
    observe rounds request response
    pure response
  meaning := Zcash.Primitives.Sinsemilla.tree

private def pedersen : LocalSapling where
  checkProfile := ConcretePedersen.checkProfile
  exchange := Pedersen.exchange
  meaning := Zcash.Primitives.Pedersen.Protocol.tree
  recover := Pedersen.recover

/-- Each mode keeps its own hash/tree choices. Signature comparisons inspect
the selected receipt vector; the local-only route uses its own finisher. -/
private def run (sha blake : String) (args : List String) (usage : IO UInt32)
    (redJubjub : Option SignatureCheck := none) (compareSaplingProofs : Bool := false)
    (localAuth : Option LocalAuthorization := none) : IO UInt32 := do
  let (flags, rest) := args.span (·.startsWith "--")
  let some profile := ScriptLocal.select (flags.filter ScriptLocal.isFlag) | return ← usage
  unless flags.all (fun flag => ScriptLocal.isFlag flag || ["--redpallas-history", "--sinsemilla-history",
      "--concrete-sha-history", "--concrete-blake-history", "--local-pedersen",
      "--local-recovery-keys", "--local-recovery", "--local-sprout"].contains flag) &&
      flags.eraseDups.length == flags.length do return ← usage
  let shaMode := flags.contains "--concrete-sha-history"
  let blakeMode := flags.contains "--concrete-blake-history"
  let orchard := flags.contains "--sinsemilla-history"
  let sapling := flags.contains "--local-pedersen"
  let sprout := flags.contains "--local-sprout"
  let keys := flags.contains "--local-recovery-keys"
  let complete := flags.contains "--local-recovery"
  if keys && complete then return ← usage
  let recovery : Option RecoveryMode := if complete then some .complete else if keys then some .keys else none
  let pallas := flags.contains "--redpallas-history" || orchard
  if shaMode && blakeMode then return ← usage
  unless pallas || redJubjub.isSome || localAuth.isSome || sapling || sprout || recovery.isSome || profile.enabled do
    return ← usage
  let mode := if shaMode then "--concrete-sha-history" else if blakeMode then "--concrete-blake-history" else "--checked-history"
  let genesis :: "--note-tree" :: native :: extra := rest | return ← usage
  let some (extra, joinSplitSignatures) := JoinSplitSignatures.options extra | return ← usage
  let some (equihash, audit, inventory) := checkedHistoryOptions mode extra (sapling || recovery.isSome) | return ← usage
  let localNotes := if orchard then some sinsemilla else none
  let history ← History.Backend.create blake
  try
    let notes ← TreeBackends.create native
    try
      serveCheckedHistory sha blake history notes genesis mode audit inventory
        (if pallas then some authorize else none) localNotes redJubjub equihash (if sapling then some pedersen else none)
        (recovery.map fun selected => (selected.name, fun scope rows receiptMode => selected.recover scope rows receiptMode))
        profile sprout joinSplitSignatures
        compareSaplingProofs localAuth
      return 0
    finally
      notes.stop
  finally
    history.stop

end Zcash.Runtime.Historical.LocalSignatures
