module

import all Zcash.Runtime.Historical.MixedBlockProbe
import all Zcash.Runtime.Historical.NoteTree
import Zcash.Runtime.LegacyIdentity.Sha256
import Zcash.Validation.Historical.RedJubjub.Route

open Lean Zcash.Primitives.Historical Zcash.Runtime.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.RedJubjub
open Zcash.Runtime.Historical.MixedBlockProbe

private def atJob (kind code : String) (job : Job) (extra : List (String × Json) := []) : Refusal :=
  { failure := (kind, code)
    detail := some (Json.mkObj (("txIndex", toJson job.txIndex) :: extra)) }

private def signatureFailure (kind : String) (job : Job) (index : Option Nat) : Refusal :=
  atJob kind (if index.isSome then "spend" else "binding") job [("spend", toJson index)]

private def failure : RedJubjub.Error → Refusal
  | .association => plain ("association", "redjubjub")
  | .fields job error => atJob "source" "redjubjub-fields" job [("fieldError", toJson (reprStr error))]
  | .invalid job index => signatureFailure "signature-invalid" job index
  | .disagreement job index => signatureFailure "disagreement" job index
  | .discrepancy job => atJob "provider" "redjubjub-discrepancy" job
  | .nativeItem job => atJob "provider" "redjubjub-native-item" job
  | .validation e => validationFailure e

private def observation (item : Sigma Checked) : Json :=
  let source := item.fst
  let plan := item.snd.plan
  let batch := plan.batch source
  let hex := fun b => toJson (Zcash.Runtime.LegacyIdentity.encodeHex b)
  Json.mkObj [
    ("job", ((Protocol.encodeJobs [source.job]).getArrVal? 0).toOption.getD .null),
    ("bindingKey", hex plan.bindingKey.representation.toWireBytes),
    ("sighash", hex plan.message.val),
    ("spends", .arr (batch.spends.zipIdx.toArray.map fun (row, index) => Json.mkObj [
      ("index", toJson index), ("rk", hex row.rk.toWireBytes), ("signature", hex row.signature)])),
    ("bindingSignature", hex source.bindingSignature)]

private def authorize : RedPallasCheck := fun _ scope rows =>
  match RedJubjub.check scope rows with
  | .error e => (.arr #[], .error (failure e))
  | .ok items => (.arr (items.toArray.map observation), .ok ())

public def main (args : List String) : IO UInt32 := do
  let [sha, blake, "--local-redjubjub", genesis, "--note-tree", native] := args | do
    IO.eprintln "usage: redjubjub_history SHA_BATCH BLAKE_BATCH --local-redjubjub INITIALIZE --note-tree NATIVE"
    return 2
  let history ← History.Backend.create blake
  try
    let notes ← TreeBackends.create native
    try
      serveCheckedHistory sha blake history notes genesis "--local-redjubjub" [] false
        (redJubjub := some authorize)
      return 0
    finally
      notes.stop
  finally
    history.stop
