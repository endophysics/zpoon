module

import all Zcash.Runtime.Historical.MixedBlockProbe
import all Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.Historical.Ironwood
import Zcash.Runtime.LegacyIdentity.Sha256
import Zcash.Validation.Historical.Ironwood.LocalFinish
public import Zcash.Validation.Historical.SaplingGroth16.Route
import all Zcash.Validation.Historical.RedJubjub.Route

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

private def observation (item : Sigma Checked) (proofs : Bool := false) (localOnly : Bool := false) : Json :=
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
    if proofs then
      (if localOnly then [("format", toJson batch.format), ("signaturePolicy", toJson "canonical")]
        else [("nativeComparison", toJson "matched-combined-sapling-batch")]) ++ [
      ("spendProofs", proofRows source.component.spendProofs batch.spends fun row =>
        [("keySha256", toJson batch.spendKeySha256), ("proof", hex row.proof), ("inputs", toJson row.inputs)]),
      ("outputProofs", proofRows source.component.outputProofs batch.outputs fun row =>
        [("keySha256", toJson batch.outputKeySha256), ("proof", hex row.proof), ("inputs", toJson row.inputs)])]
    else []

private def v4Observation {keys : SaplingGroth16.Keys} {source : SaplingV4.Occurrence}
    (checked : SaplingGroth16.V4Inventory keys source) (compared : Bool := false) : Json :=
  let inputs := SaplingV4.batch checked.plan source
  let hex := fun b => toJson (Zcash.Runtime.LegacyIdentity.encodeHex b)
  Json.mkObj <| [
    ("job", ((Protocol.encodeJobs [source.job]).getArrVal? 0).toOption.getD .null),
    ("format", toJson inputs.format), ("branchId", toJson inputs.branchId),
    ("signaturePolicy", toJson (match source.policy with | .legacy => "legacy" | .canonical => "canonical")),
    ("bindingKey", hex inputs.bindingKey.toWireBytes), ("sighash", hex inputs.sighash),
    ("bindingSignature", hex inputs.bindingSignature),
    ("spends", .arr (inputs.spends.zipIdx.toArray.map fun (row, index) => Json.mkObj [
      ("index", toJson index), ("rk", hex row.rk.toWireBytes), ("signature", hex row.signature),
      ("anchor", hex row.anchor.toWireBytes)])),
    ("spendProofs", proofRows (source.transaction.spends.map (·.proofSpan)) inputs.spends fun row =>
      [("keySha256", toJson inputs.spendKeySha256), ("proof", hex row.proof), ("inputs", toJson row.inputs)]),
    ("outputProofs", proofRows (source.transaction.saplingOutputs.map (·.proofSpan)) inputs.outputs fun row =>
      [("keySha256", toJson inputs.outputKeySha256), ("proof", hex row.proof), ("inputs", toJson row.inputs)])] ++
    if compared then [("nativeComparison", toJson "matched-combined-sapling-batch")] else []

private def localObservation {keys : SaplingGroth16.Keys} {scope : MixedBlockValidation.Prepared}
    (checked : SaplingGroth16.LocalChecked keys scope) : Json :=
  .arr (checked.sites.toArray.map fun site => match site with
    | .v4 _ proof => v4Observation proof
    | .modern source proof => observation ⟨source, proof.signatures⟩ true true)

private def authorize : SignatureCheck := fun _ scope _ jobs rows =>
  let checked := if RedJubjub.scheduled jobs rows then
    RedJubjub.checkList scope.commitments.projection jobs rows
  else .error .association
  match checked with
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

private def compareFailure : SaplingGroth16.Error → Option Job × Refusal
  | .association => (none, plain ("association", "groth16"))
  | .localRefused job error => (some job, grothFailure "proof-invalid" job error)
  | .disagreement job error => (some job, grothFailure "disagreement" job error)
  | .nativeRefused job code => (some job, atJob "provider" "sapling-combined-batch" job
      [("nativeCode", toJson (Protocol.nativeCodeJson code))])
  | .batchMismatch job => (some job, atJob "provider" "sapling-batch-discrepancy" job)
  | .validation e => (none, validationFailure e)

/-- Both verdicts belong to the same original prepared site. Legacy V4
still selects its own deployment policy and per-Spend anchors. -/
private def compareSite (keys : SaplingGroth16.Keys) (scope : MixedBlockValidation.Prepared)
    (job : Job) (r : Receipt) : Except SaplingGroth16.Error (Option Json) := do
  if job.kind != .sapling then return none
  let projection := scope.commitments.projection
  if let some tx := SaplingV4.candidate projection job then
    let some source := SaplingV4.preflight scope.prepared projection job tx | throw .association
    let checked ← (SaplingGroth16.checkOriginalV4 keys source).mapError fun e =>
      if r.ok then .disagreement job e else .localRefused job e
    if !r.ok then throw (.nativeRefused job r.code)
    unless r.saplingV4Authorization = some (SaplingV4.batch checked.plan source) do
      throw (.batchMismatch job)
    return some (v4Observation checked true)
  else
    let some source := SaplingAuthorization.select projection job | throw .association
    let checked ← SaplingGroth16.compareBundle keys.verify source r
    return some (observation ⟨source, checked.val.signatures⟩ true)

private def authorizeGroth16 (keys : SaplingGroth16.Keys) : SignatureCheck := fun _ scope _ jobs rows =>
  let decide : Except SaplingGroth16.Error (List Json) := do
    unless RedJubjub.scheduled jobs rows do throw .association
    (jobs.zip rows).filterMapM fun (job, row) => compareSite keys scope job row
  match decide with
  | .ok items => (.arr items.toArray, .ok ())
  | .error e => (.arr #[], .error (compareFailure e))

private def useLocal (check : Zcash.Primitives.Ironwood.Input → Ironwood.LocalAuthorization.Verdict)
    (mode : Ironwood.ProofMode) (keys : Option SaplingGroth16.Keys) : LocalAuthorization where
  mode := mode.receiptMode keys.isSome
  actionMode := match mode with | .native => none | _ => some mode.name
  Evidence := Ironwood.Finished check
  Ready := Ironwood.Preauthorized check mode
  prepare := fun scope => (Ironwood.preauthorize check mode scope).mapError fun error =>
    let (kind, code, detail) := Zcash.Runtime.Historical.Ironwood.failure error
    { failure := (kind, code), detail := some detail }
  accepted := Ironwood.Finished.result
  observe := fun accepted => {
    sapling := (accepted.sapling.map fun item => localObservation item.snd).getD (.arr #[])
    action := (accepted.action.map (Zcash.Runtime.Historical.Ironwood.observation mode)).getD (.arr #[]) }
  staged := fun blake history notes sapling job noteJob scope token receipts sprout => do
    match ← Ironwood.finishPreauthorizedM check mode keys blake history notes sapling job noteJob scope token receipts sprout with
    | .ok accepted => return .ok accepted
    | .error (.validation e) => return .error e
    | .error (.sapling (.association job)) => throw (atJob "association" "local-sapling" job)
    | .error (.sapling (.authorization job e)) => throw (grothFailure "proof-invalid" job e)
    | .error (.action e) =>
      let (kind, code, detail) := Zcash.Runtime.Historical.Ironwood.failure e
      throw { failure := (kind, code), detail := some detail }
  replay := fun hash sinsemilla pedersen scope receipts sprout =>
    (Ironwood.finishLocalProofs check mode keys hash sinsemilla pedersen scope receipts sprout).mapError
      fun _ => "local authorization finisher refused"

public def selectedKeys : IO SaplingGroth16.Keys := do
  let load := fun kind => IO.ofExcept ((Zcash.Primitives.Groth16.selectedKey kind).mapError fun e =>
    s!"selected Sapling {role kind} verifying key: {reprStr e}")
  pure ⟨← load .spend, ← load .output⟩

end Zcash.Runtime.Historical.RedJubjub
