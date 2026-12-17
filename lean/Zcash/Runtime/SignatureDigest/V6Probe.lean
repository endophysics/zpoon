module

import Zcash.Block.Supported.Exec
import Zcash.Runtime.SignatureDigest.StagedProbe
import Zcash.Transaction.AuthorizationCommitment.V6.Exec
import Zcash.Transaction.Digest.V6.Staged
import Zcash.Transaction.Identity.V6.Exec
import Zcash.Transaction.SignatureDigest.V6.Exec
import Zcash.Validation.Historical.V6ProjectionSpec
import Zcash.Validation.Historical.V6SignatureDigestExec

namespace Zcash.Runtime.Zip229

open Lean
open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Runtime.LegacyIdentity (encodeHex)
open Zcash.Runtime.SignatureDigest.StagedProbe
open Zcash.Transaction

private def wireFailure : V6.Error → Failure
  | .envelope _ => ("wire", "envelope")
  | .unsupported _ => ("wire", "not-v6")
  | .malformed .trailingBytes => ("wire", "trailing-bytes")
  | .malformed _ => ("wire", "malformed")
  | .resourceRefused => ("resource", "decode-budget")

private def signingFailure : SignatureDigest.V6.Error → Failure
  | .hashType => ("context", "hash-type")
  | .inputIndex => ("context", "input-index")
  | .singleOutput => ("context", "single-output")
  | .contextLength => ("context", "context-length")
  | .previousOutputValue => ("context", "previous-output-value")
  | .scriptLength => ("context", "script-length")
  | .coinbaseTarget => ("context", "coinbase-target")
  | .wire error => wireFailure error

private def sourceUseFailure : Zcash.Validation.Historical.V6SignatureDigest.Error → Failure
  | .missingAuthorization => ("source-use", "missing-authorization")
  | _ => ("source-use", "unexpected")

private def selectShieldedUse (json : Json) :
    Except Failure Zcash.Validation.Historical.V6SignatureDigest.ShieldedUse := do
  let pool ← text json "pool"
  let role ← text json "role"
  let ordinal ← field json "ordinal"
  match pool, role with
  | "sapling", "spend" =>
    .saplingSpend <$> protocol ordinal.getNat?
  | "sapling", "binding" =>
    if isNull ordinal then pure .saplingBinding else throw ("protocol", "selector")
  | "orchard", "action" =>
    .orchardAction <$> protocol ordinal.getNat?
  | "orchard", "binding" =>
    if isNull ordinal then pure .orchardBinding else throw ("protocol", "selector")
  | "ironwood", "action" =>
    .ironwoodAction <$> protocol ordinal.getNat?
  | "ironwood", "binding" =>
    if isNull ordinal then pure .ironwoodBinding else throw ("protocol", "selector")
  | _, _ => throw ("protocol", "selector")


private def selectView (cursor : Cursor) (occurrence : Nat) (fromBlock : Bool) :
    Except Failure V6.View := do
  if !fromBlock then
    (V6.decodeExact cursor).mapError wireFailure
  else
    let block ← (Zcash.Block.Supported.decodeExact ⟨cursor.bytes, 0, cursor.bytes.size⟩).mapError
      fun _ => ("wire", "block")
    let some (.v6 view) := block.transactions[occurrence]? | throw ("occurrence", "not-v6")
    if view.span.start = cursor.position && view.span.stop = cursor.limit then
      pure (Zcash.Validation.Historical.V6Projection.restrictOccurrence view)
    else throw ("occurrence", "source-interval")
private def prepareSourceUse (admission : Admission) (json : Json) :
    Except Failure (V6.View × Zcash.Validation.Historical.V6SignatureDigest.ShieldedUse) := do
  let _ ← text json "id"
  let _ ← nat json "job"
  let occurrence ← nat json "occurrence"
  let serial ← field json "request"
  if !isNull serial then
    let _ ← protocol serial.getNat?
    pure ()
  let view ← selectView (← source admission json) occurrence true
  pure (view, ← selectShieldedUse json)

private def sourceUseResponse (request : Json) (span : Span) (bytes : ByteArray) : Json :=
  Json.mkObj [
    ("request", request),
    ("status", toJson "ok"),
    ("provider", toJson "lean-source-use"),
    ("source", Json.mkObj [
      ("start", toJson span.start),
      ("stop", toJson span.stop),
      ("wireHex", toJson (encodeHex (span.extract bytes)))])
  ]

private def sourceUseRefused (request : Json) (failure : Failure) : Json :=
  Json.mkObj [
    ("request", request),
    ("status", toJson "refused"),
    ("provider", toJson "lean-source-use"),
    ("kind", toJson failure.1),
    ("code", toJson failure.2)
  ]

private def evaluateSourceUse (admission : Admission) (request : Json) : IO Json := do
  match prepareSourceUse admission request with
  | .error failure => pure (sourceUseRefused request failure)
  | .ok (view, use) =>
    match Zcash.Validation.Historical.V6SignatureDigest.shieldedUseAuthorization view use with
    | .error failure => pure (sourceUseRefused request (sourceUseFailure failure))
    | .ok span => pure (sourceUseResponse request span view.bytes)

private def prepare (admission : Admission) (json : Json) (fromBlock : Bool) :
    Except Failure (V6.View × Digest.V5.Staged.Scope × Digest.V5.Node) := do
  let _ ← text json "id"
  let job ← nat json "job"
  let occurrence ← nat json "occurrence"
  let serial ← field json "request"
  let signingRequest ← if isNull serial then pure none else some <$> protocol serial.getNat?
  let view ← selectView (← source admission json) occurrence fromBlock
  let signing ← field json "signing"
  let (index, node) ← match ← text json "operation" with
    | "txid" => do
      if !isNull signing || signingRequest.isSome then throw ("context", "signing-context")
      pure (0, Identity.V6.tree view)
    | "authorization" => do
      if !isNull signing || signingRequest.isSome then throw ("context", "signing-context")
      pure (0, AuthorizationCommitment.V6.tree view)
    | "signature" => do
      if signingRequest.isNone then throw ("context", "signing-context")
      let context ← parseSigning admission signing
      let index := match context.target with
        | .shielded => 0
        | .transparent index _ => index
      let node ← (SignatureDigest.V6.tree view context).mapError signingFailure
      pure (index, node)
    | _ => throw ("protocol", "operation")
  pure (view, Digest.V6.Staged.scope job occurrence index signingRequest, node)

private def evaluate (admission : Admission) (backend : String) (limit : Nat) (fromBlock : Bool)
    (request : Json) : IO Json := do
  match prepare admission request fromBlock with
  | .error failure => pure (refused request failure)
  | .ok (view, scope, node) =>
    let classification :=
      if SignatureDigest.V6.isCoinbase view then "coinbase"
      else if view.inputs.isEmpty then "no-inputs" else "ordinary"
    observe backend limit request scope node view.bytes view.span classification

def runSourceUse : IO Unit :=
  serve productionAdmission (evaluateSourceUse productionAdmission)

def run (backend : String) (limit : Nat) (fromBlock : Bool := false) : IO Unit :=
  serve productionAdmission (evaluate productionAdmission backend limit fromBlock)

end Zcash.Runtime.Zip229

public def main (args : List String) : IO UInt32 := do
  match args with
  | [backend] =>
    Zcash.Runtime.Zip229.run backend Zcash.Primitives.Blake2b256.Batch.maxInputBytes
    pure 0
  | [backend, "--block-source"] =>
    Zcash.Runtime.Zip229.run backend Zcash.Primitives.Blake2b256.Batch.maxInputBytes true
    pure 0
  | [_, "--block-authorization-use"] =>
    Zcash.Runtime.Zip229.runSourceUse
    pure 0
  | [backend, "--max-input-bytes", limit] =>
    match limit.toNat? with
    | some limit =>
      Zcash.Runtime.Zip229.run backend limit
      pure 0
    | none => pure 2
  | _ =>
    (← IO.getStderr).putStrLn
      "usage: historical_v6_digest_probe BLAKE2B256_BATCH [--block-source | --block-authorization-use | --max-input-bytes N]"
    pure 2
