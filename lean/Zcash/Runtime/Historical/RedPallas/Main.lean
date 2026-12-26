module

import all Zcash.Runtime.Historical.MixedBlockProbe
import all Zcash.Runtime.Historical.Pallas.Transport
import Zcash.Validation.Historical.RedPallas.Route

open Lean Zcash.Primitives.Historical Zcash.Runtime.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.RedPallas
open Zcash.Runtime.Historical.MixedBlockProbe

private def association : Refusal := plain ("association", "redpallas-report")

-- The compact Receipt deliberately does not retain SDK inputs. Decode each
-- attachment at the same physical position, never by job lookup or count.
private def attachments (finalize : Json) (receipts : List Receipt) : Except Refusal Attachments := do
  let frames ← (finalize.getObjVal? "receipts" >>= Json.getArr?).mapError fun _ => association
  if frames.size ≠ receipts.length then throw association
  receipts.zipIdx.mapM fun (receipt, i) => do
    let some frame := frames[i]? | throw association
    match frame.getObjVal? "actionAuthorization" with
    | .error _ => return none
    | .ok observation =>
      let inputs ← (Pallas.Transport.readSdk observation).mapError fun _ => association
      (Pallas.Transport.checkShape receipt inputs).mapError fun _ => association
      return some inputs

private def signatureFailure (kind : String) (job : Job) (failure : RedPallas.Failure) : Refusal :=
  let (code, action) := match failure with
    | .spend ordinal => ("spend", toJson ordinal)
    | .binding => ("binding", Json.null)
  let pool := if job.kind == .orchardVerify then "orchard" else "ironwood"
  { failure := (kind, code), detail := some (Json.mkObj [
    ("txIndex", toJson job.txIndex), ("pool", toJson pool), ("action", action)]) }

private def failure : RedPallas.Error → Refusal
  | .association => association
  | .source error => plain ("source", (Pallas.Transport.errorFields error).1)
  | .invalid job e => signatureFailure "signature-invalid" job e
  | .disagreement job e => signatureFailure "disagreement" job e
  | .nativeItem _ => plain ("provider", "redpallas-item")
  | .validation e => validationFailure e

private def authorize : RedPallasCheck := fun finalize scope receipts =>
  match attachments finalize receipts with
  | .error error => (.arr #[], .error error)
  | .ok reports =>
    let checked := RedPallas.inspect scope receipts reports
    let rows := checked.items.toArray.map fun item => Json.mkObj [
      ("job", ((Protocol.encodeJobs [item.job]).getArrVal? 0).toOption.getD .null),
      ("actionAuthorization", Pallas.Transport.sdkJson item.inputs)]
    (.arr rows, checked.verdict.mapError failure)

public def main (args : List String) : IO UInt32 := do
  let [sha, blake, "--redpallas-history", genesis, "--note-tree", native] := args
    | IO.eprintln "usage: redpallas_history SHA_BATCH BLAKE_BATCH --redpallas-history INITIALIZE --note-tree NATIVE"
      return 2
  let history ← History.Backend.create blake
  try
    let notes ← TreeBackends.create native
    try
      serveCheckedHistory sha blake history notes genesis "--redpallas-history" [] false (some authorize)
      return 0
    finally
      notes.stop
  finally
    history.stop
