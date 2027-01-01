module

public import Zcash.Validation.Historical.Ironwood.LocalFinish
public import Zcash.Runtime.Historical.Protocol
public import Zcash.Runtime.LegacyIdentity.Sha256

@[expose] public section

namespace Zcash.Runtime.Historical.Ironwood

open Lean Zcash.Types Zcash.Primitives.Historical Zcash.Primitives.Ironwood
open Zcash.Pools.Orchard.Statement
open Zcash.Validation.Historical.Ironwood

private def hex (bytes : ByteArray) : Json :=
  toJson (Zcash.Runtime.LegacyIdentity.encodeHex bytes)

private def poolName : Zcash.Validation.Historical.ActionAuthorization.Pool → String
  | .orchard => "orchard"
  | .ironwood => "ironwood"

private def revisionName : Zcash.Pools.Orchard.Historical.CircuitRevision → String
  | .insecurePreNu62 => "InsecurePreNu6_2"
  | .fixedPostNu62 => "FixedPostNu6_2"
  | .postNu63 => "PostNu6_3"

private def extractionPolicy : Zcash.Pools.Orchard.Historical.CircuitRevision → String
  | .insecurePreNu62 => "excluded"
  | .fixedPostNu62 | .postNu63 => "requires-separate-premises"

private def encodeWord (x : BaseField) : Json :=
  hex (Zcash.Pools.Orchard.Statement.encodeBase x).toWireBytes

private def siteJson {check scope} (mode : ProofMode) (site : LocalAuthorization.Site check scope) : Json :=
  let fields := [
    ("job", ((Protocol.encodeJobs [site.source.job]).getArrVal? 0).toOption.getD .null),
    ("pool", toJson (poolName site.source.pool)),
    ("revision", toJson (revisionName site.source.revision)),
    ("instanceArity", toJson (instanceArity site.source.revision)),
    ("extractionPolicy", toJson (extractionPolicy site.source.revision)),
    ("txIndex", toJson site.source.job.txIndex),
    ("proofSpan", toJson #[site.source.tail.proof.start, site.source.tail.proof.stop]),
    ("proofSha256", hex (Zcash.Primitives.Sha256.hash site.source.proofBytes).val),
    ("anchor", encodeWord site.plan.anchor),
    ("bindingKey", hex site.plan.bindingKey.representation.toWireBytes),
    ("sighash", hex site.plan.message.val),
    ("actionCount", toJson site.plan.actions.length),
    ("rows", .arr (site.plan.actions.zipIdx.toArray.map fun (use, index) =>
      let row := use.inputs
      Json.mkObj [
      ("ordinal", toJson index),
      ("cv", hex row.cv.representation.toWireBytes),
      ("nullifier", encodeWord row.nullifier),
      ("rk", hex row.rk.representation.toWireBytes),
      ("cmx", encodeWord row.cmx),
      ("enableSpends", toJson row.enableSpends),
      ("enableOutputs", toJson row.enableOutputs),
      ("disableCrossAddress", toJson row.disableCrossAddress)]))]
  Json.mkObj <| match mode with
  | .compare => ("nativeComparison", toJson "matched-postnu63-action-proof") :: fields
  | .fullLocal => ("signaturePolicy", toJson "local-redpallas") :: fields
  | _ => fields

@[no_expose]
def observation {check scope} (mode : ProofMode) (inventory : LocalAuthorization.Inventory check scope) : Json :=
  .arr (inventory.val.toArray.map (siteJson mode))

private def jobPoolName (job : Job) : Option String :=
  match job.kind with
  | .orchardVerify => some "orchard"
  | .ironwoodVerify => some "ironwood"
  | _ => none

private def atJob (job : Job) (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([("txIndex", toJson job.txIndex), ("pool", toJson (jobPoolName job))] ++ extra)

private def signatureDetail (job : Job) : Zcash.Validation.Historical.RedPallas.Failure → Json
  | .spend ordinal => atJob job [("role", toJson "spend-auth"), ("ordinal", toJson ordinal)]
  | .binding => atJob job [("role", toJson "binding"), ("ordinal", .null)]

@[no_expose]
def failure : LocalAuthorization.Error → String × String × Json
  | .source job => ("source", "local-ironwood-source", atJob job)
  | .plan job cause =>
    (if cause.invalidField then "field-invalid" else if cause.providerFailure then "provider" else "source",
      if cause.invalidField then "local-action-field-invalid" else "local-ironwood-source",
      atJob job [("ordinal", toJson cause.ordinal), ("fieldError", toJson (reprStr cause))])
  | .unsupported job => ("capability", "local-ironwood-unsupported", atJob job)
  | .invalid job => ("proof-invalid", "local-ironwood-invalid", atJob job)
  | .invalidSignature job error => ("signature-invalid", "local-action-signature-invalid", signatureDetail job error)
  | .disagreement job => ("disagreement", "compare-ironwood-disagreement", atJob job)

def branchCode : LocalAuthorization.Error → String
  | .source _ => "local-ironwood-source"
  | .plan _ cause => if cause.invalidField then "local-action-field-invalid" else "local-ironwood-source"
  | .unsupported _ => "local-ironwood-unsupported"
  | .invalid _ => "local-ironwood-invalid"
  | .invalidSignature .. => "local-action-signature-invalid"
  | .disagreement _ => "compare-ironwood-disagreement"

def detail (error : LocalAuthorization.Error) : Json :=
  (failure error).2.2

end Zcash.Runtime.Historical.Ironwood
