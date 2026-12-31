module

public import Zcash.Runtime.Historical.Protocol
public import Zcash.Validation.Historical.LocalJoinSplit

public section

namespace Zcash.Runtime.Historical.JoinSplitSignatures

open Lean Zcash.Validation.Historical
open JoinSplitPlan (LocalSignatureMode Ed25519Deployment SignatureInput SignatureRevision)
open Zcash.Primitives.Historical (Job Receipt SproutSignatureCall)

def options (args : List String) : Option (List String × Option LocalSignatureMode) :=
  match args.reverse with
  | backend :: flag :: reversed =>
    if flag == "--local-joinsplit-signature" || flag == "--compare-joinsplit-signature" then do
      let deployment ← match backend with
        | "legacy" => some Ed25519Deployment.legacy
        | "modern" => some Ed25519Deployment.modern
        | _ => none
      return (reversed.reverse, some (if flag == "--local-joinsplit-signature" then .standalone deployment
        else .compare deployment))
    else some (args, none)
  | _ => some (args, none)

def decode (mode : Option LocalSignatureMode) (line : String) :=
  match mode with
  | some (.compare _) => Protocol.decodeSignatureComparisonFrame line
  | _ => Protocol.decodeFinalizeFrame line

/-- The standalone checker consumes an internal signature slot but no
wire row. Comparison deliberately retains the original native observation. -/
def wireJobs (mode : Option LocalSignatureMode) (jobs : List Job) : List Job :=
  match mode with
  | some (.standalone _) => jobs.filter (fun (j : Job) => j.kind != .joinSplitSignature)
  | _ => jobs

def name : LocalSignatureMode → String
  | .standalone _ => "local"
  | .compare _ => "compare"

private def fields (tx : Nat) (adapter revision : String) (key signature message : ByteArray) : List (String × Json) :=
  [("txIndex", toJson tx), ("adapter", toJson adapter), ("revision", toJson revision),
    ("publicKey", toJson (Protocol.hexOfBytes key)), ("signature", toJson (Protocol.hexOfBytes signature)),
    ("sighash", toJson (Protocol.hexOfBytes message))]

def signatureDetail (tx : Nat) (adapter : String) (input : SignatureInput) : Json :=
  Json.mkObj (fields tx adapter input.revision.label input.key input.signature input.message)

def observations (mode : LocalSignatureMode) (accepted : MixedBlockValidation.Accepted) : Json :=
  let adapter := (mode.deployment.adapter accepted.prepared.era).label
  .arr <| (accepted.receipts.filterMap fun r => r.sproutSignature.map fun obs =>
    Json.mkObj <| [("format", toJson obs.format), ("branchId", toJson obs.branchId)] ++
      fields r.job.txIndex adapter obs.revision obs.publicKey obs.signature obs.sighash).toArray

/-- The selected pure replay recomputes the signature operation. Its comparison
input is identical to the already associated native positive in compare mode;
in standalone mode the pure finisher must generate its own signature row. -/
def replayReceipts (mode : LocalSignatureMode) (receipts : List Receipt) : List Receipt :=
  match mode with
  | .standalone _ => receipts.filter (fun r => r.job.kind != .joinSplitSignature)
  | .compare _ => receipts

end Zcash.Runtime.Historical.JoinSplitSignatures
