module

import all Zcash.Runtime.Historical.MixedBlockProbe
import all Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.LegacyIdentity.Sha256
import Zcash.Validation.Historical.SaplingGroth16.Route

open Lean Zcash.Primitives.Historical Zcash.Runtime.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.RedJubjub
open Zcash.Runtime.Historical.MixedBlockProbe

namespace Zcash.Runtime.Historical.RedJubjub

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

private def role : Zcash.Pools.Sapling.SaplingCircuitKind → String
  | .spend => "spend"
  | .output => "output"

private def proofRows {α : Type} (spans : List Zcash.Encoding.Fields.Span) (rows : List α)
    (fields : α → List (String × Json)) : Json :=
  .arr ((spans.zip rows).zipIdx.toArray.map fun ((span, row), index) => Json.mkObj
    ([("ordinal", toJson index), ("span", toJson #[span.start, span.stop])] ++ fields row))

private def observation (item : Sigma Checked) (proofs : Bool := false) : Json :=
  let source := item.fst
  let plan := item.snd.plan
  let batch := plan.batch source
  let hex := fun b => toJson (Zcash.Runtime.LegacyIdentity.encodeHex b)
  Json.mkObj <| [
    ("job", ((Protocol.encodeJobs [source.job]).getArrVal? 0).toOption.getD .null),
    ("bindingKey", hex plan.bindingKey.representation.toWireBytes),
    ("sighash", hex plan.message.val),
    ("spends", .arr (batch.spends.zipIdx.toArray.map fun (row, index) => Json.mkObj [
      ("index", toJson index), ("rk", hex row.rk.toWireBytes), ("signature", hex row.signature)])),
    ("bindingSignature", hex source.bindingSignature)] ++
    if proofs then [
      ("nativeComparison", toJson "matched-combined-sapling-batch"),
      ("spendProofs", proofRows source.component.spendProofs batch.spends fun row =>
        [("keySha256", toJson batch.spendKeySha256), ("proof", hex row.proof), ("inputs", toJson row.inputs)]),
      ("outputProofs", proofRows source.component.outputProofs batch.outputs fun row =>
        [("keySha256", toJson batch.outputKeySha256), ("proof", hex row.proof), ("inputs", toJson row.inputs)])]
    else []

private def authorize : SignatureCheck := fun _ scope rows =>
  match RedJubjub.check scope rows with
  | .error e =>
    let owner := match e with
      | .invalid job _ | .disagreement job _ | .discrepancy job | .nativeItem job => some job
      | .association | .fields .. | .validation _ => none
    (.arr #[], .error (owner, failure e))
  | .ok items => (.arr (items.toArray.map fun item => observation item), .ok ())

private def grothFailure (kind : String) (job : Job)
    (error : SaplingGroth16.InventoryError Zcash.Primitives.Groth16.CheckError) : Refusal :=
  match error with
  | .signature (.invalid _ index) => signatureFailure (if kind == "disagreement" then kind else "signature-invalid") job index
  | .signature e => if kind == "disagreement" then atJob kind "redjubjub-source" job
      else failure e
  | .shape circuit index => atJob kind "groth16-inventory" job [("role", toJson (role circuit)), ("ordinal", toJson index)]
  | .proof circuit index error => atJob kind "groth16-proof" job [
      ("role", toJson (role circuit)), ("ordinal", toJson index), ("checkError", toJson (reprStr error))]

private def authorizeGroth16 (keys : SaplingGroth16.Keys) : SignatureCheck := fun _ scope rows =>
  match SaplingGroth16.check keys scope rows with
  | .ok items =>
    (.arr (items.toArray.map fun ⟨source, checked⟩ => observation ⟨source, checked.signatures⟩ true), .ok ())
  | .error e => (.arr #[], .error (match e with
    | .association => (none, plain ("association", "groth16"))
    | .localRefused job error => (some job, grothFailure "proof-invalid" job error)
    | .disagreement job error => (some job, grothFailure "disagreement" job error)
    | .nativeRefused job code => (some job, atJob "provider" "sapling-combined-batch" job
        [("nativeCode", toJson (Protocol.nativeCodeJson code))])
    | .batchMismatch job => (some job, atJob "provider" "sapling-batch-discrepancy" job)
    | .validation e => (none, validationFailure e)))

end Zcash.Runtime.Historical.RedJubjub
