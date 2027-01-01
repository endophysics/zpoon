module

public import Zcash.Runtime.ReportSeries
public import Zcash.Runtime.Historical.BranchReport
public import Zcash.Runtime.Historical.Ironwood
import all Zcash.Runtime.Historical.Ironwood

public section
namespace Zcash.Runtime.Historical.BranchProbe.AuthorizationReport

open Zcash.Types Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Runtime.Report (Series)
open Zcash.Runtime.Report.Series (arrayList hex object value)
open Zcash.Encoding.Fields (Span)
open Zcash.Pools.Sapling.Statement (SpendInputs)

private inductive RowStep (σ : Type) where
  | stop
  | skip (next : σ)
  | emit (row : Series) (next : σ)

private def scanRows (step : σ → α → RowStep σ) : List α → σ → Bool → Series
  | [], _, _ => .empty
  | x :: xs, state, first =>
    match step state x with
    | .stop => .empty
    | .skip next => scanRows step xs next first
    | .emit row next =>
      .seq (if first then row else .seq (Series.text ",") row)
        (.later fun _ => scanRows step xs next false)

private def arrayListScan (xs : List α) (initial : σ) (step : σ → α → RowStep σ) : Series :=
  .seq (Series.text "[") (.seq (.later fun _ => scanRows step xs initial true) (Series.text "]"))

private def arrayListIdx (xs : List α) (render : Nat → α → Series) : Series :=
  arrayListScan xs 0 fun i x => .emit (render i x) (i + 1)

private def arrayListZipIdx (xs : List α) (ys : List β)
    (render : Nat → α → β → Series) : Series :=
  arrayListScan xs (0, ys) fun
    | (_, []), _ => .stop
    | (i, y :: rest), x => .emit (render i x y) (i + 1, rest)

private def wire (word : Hash32) : Series := hex word.toWireBytes

private def spanValue (span : Span) : Series := arrayList [span.start, span.stop] value

private def proofRow (key : String) (raw : ByteArray) (ordinal : Nat) (span : Span)
    (inputs : List Zcash.Pools.Sapling.Statement.BaseField) : Series :=
  object [("ordinal", value ordinal), ("span", spanValue span), ("keySha256", value key),
    ("proof", hex (span.extract raw)), ("inputs", arrayList inputs fun i => value i.val)]

/-- The modern batch uses only rows paired with both original Spend spans.
Advance those parallel cursors together without constructing its API DTOs. -/
private def modernSpends (plan : SaplingAuthorization.Plan) (source : SaplingAuthorization.Occurrence)
    (render : Nat → SpendInputs → Span → Span → Series) : Series :=
  let component := source.component
  arrayListScan plan.spends (0, component.spendProofs, component.spendAuthSigs) fun
    | (index, proof :: proofs, signature :: signatures), row =>
      .emit (render index row proof signature) (index + 1, proofs, signatures)
    | _, _ => .stop

private def modernSite (source : SaplingAuthorization.Occurrence) (plan : SaplingAuthorization.Plan) : Series :=
  let raw := source.transaction.bytes
  object [("job", Protocol.jobSeries source.job),
    ("bindingKey", wire plan.bindingKey.representation), ("sighash", hex plan.message.val),
    ("spends", modernSpends plan source fun i row _ signature => object [
      ("index", value i), ("rk", wire row.rk.representation), ("signature", hex (signature.extract raw))]),
    ("bindingSignature", hex source.bindingSignature),
    ("format", value (SaplingAuthorization.format source.transaction)), ("signaturePolicy", value "canonical"),
    ("spendProofs", modernSpends plan source fun i row proof _ =>
      proofRow SaplingAuthorization.spendKey raw i proof row.instanceValues),
    ("outputProofs", arrayListZipIdx plan.outputs source.component.outputProofs fun i row proof =>
      proofRow SaplingAuthorization.outputKey raw i proof row.instanceValues)]

private def v4Site (source : SaplingV4.Occurrence) (plan : SaplingAuthorization.Plan) : Series :=
  let tx := source.transaction
  let raw := tx.bytes
  object [("job", Protocol.jobSeries source.job), ("format", value (4 : Nat)),
    ("branchId", value source.branchId),
    ("signaturePolicy", value (match source.policy with | .legacy => "legacy" | .canonical => "canonical")),
    ("bindingKey", wire plan.bindingKey.representation), ("sighash", hex plan.message.val),
    ("bindingSignature", hex source.bindingSignature),
    ("spends", arrayListZipIdx plan.spends tx.spends fun i row original => object [
      ("index", value i), ("rk", wire row.rk.representation),
      ("signature", hex (original.spendAuthSigSpan.extract raw)), ("anchor", wire original.anchor)]),
    ("spendProofs", arrayListZipIdx plan.spends tx.spends fun i row original =>
      proofRow SaplingAuthorization.spendKey raw i original.proofSpan row.instanceValues),
    ("outputProofs", arrayListZipIdx plan.outputs tx.saplingOutputs fun i row original =>
      proofRow SaplingAuthorization.outputKey raw i original.proofSpan row.instanceValues)]

/-- Both Sapling versions report the original locally checked site and its
actual job, including resolved previous outputs when present. -/
def saplingSites {scope : MixedBlockValidation.Prepared}
    (inventory : Zcash.Validation.Historical.Ironwood.SaplingInventory scope) : Series :=
  arrayList inventory.2.sites fun
    | .v4 source proof => v4Site source proof.plan
    | .modern source proof => modernSite source proof.signatures.plan

open Zcash.Pools.Orchard.Statement (BaseField encodeBase instanceArity)
open Zcash.Validation.Historical.Ironwood (ProofMode)

private def actionWord (word : BaseField) : Series := wire (encodeBase word)

/-- The supplied mode selects the legacy diagnostic marker; row contents are
from the already checked Action plan, not a reconstructed native receipt. -/
def actionSite {check scope} (mode : ProofMode)
    (site : Zcash.Validation.Historical.Ironwood.LocalAuthorization.Site check scope) : Series :=
  let source := site.source
  let plan := site.plan
  let fields := [("job", Protocol.jobSeries source.job),
    ("pool", value (Ironwood.poolName source.pool)), ("revision", value (Ironwood.revisionName source.revision)),
    ("instanceArity", value (instanceArity source.revision)),
    ("extractionPolicy", value (Ironwood.extractionPolicy source.revision)),
    ("txIndex", value source.job.txIndex), ("proofSpan", spanValue source.tail.proof),
    ("proofSha256", hex (Zcash.Primitives.Sha256.hash source.proofBytes).val),
    ("anchor", actionWord plan.anchor), ("bindingKey", wire plan.bindingKey.representation),
    ("sighash", hex plan.message.val), ("actionCount", value plan.actions.length),
    ("rows", arrayListIdx plan.actions fun i use =>
      let row := use.inputs
      object [("ordinal", value i), ("cv", wire row.cv.representation),
        ("nullifier", actionWord row.nullifier), ("rk", wire row.rk.representation),
        ("cmx", actionWord row.cmx), ("enableSpends", value row.enableSpends),
        ("enableOutputs", value row.enableOutputs), ("disableCrossAddress", value row.disableCrossAddress)])]
  object <| match mode with
    | .compare => ("nativeComparison", value "matched-postnu63-action-proof") :: fields
    | .fullLocal => ("signaturePolicy", value "local-redpallas") :: fields
    | _ => fields

def sproutProofs (kind : JobKind) (receipts : List Receipt) : Series :=
  arrayListScan receipts () fun () row =>
    if row.job.kind != kind then .skip ()
    else match row.sproutProof with
      | none => .skip ()
      | some proof => .emit (object <|
          [("txIndex", value row.job.txIndex), ("joinSplitIndex", value row.job.joinSplitIndex)] ++
          Protocol.sproutSeriesFields proof) ()

end Zcash.Runtime.Historical.BranchProbe.AuthorizationReport
