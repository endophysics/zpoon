import Zcash.Block.Supported.Exec
import Zcash.Runtime.SignatureDigest.StagedProbe
import Zcash.Transaction.AuthorizationCommitment.V6.Exec
import Zcash.Transaction.Digest.V6.Staged
import Zcash.Transaction.Identity.V6.Exec
import Zcash.Transaction.SignatureDigest.V6.Exec
import Zcash.Validation.Historical.V6ProjectionSpec

namespace Zcash.Runtime.Zip229

open Lean
open Zcash.Encoding.Fields (Cursor)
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

def run (backend : String) (limit : Nat) (fromBlock : Bool := false) : IO Unit :=
  serve productionAdmission (evaluate productionAdmission backend limit fromBlock)

end Zcash.Runtime.Zip229

def main (args : List String) : IO UInt32 := do
  match args with
  | [backend] =>
    Zcash.Runtime.Zip229.run backend Zcash.Primitives.Blake2b256.Batch.maxInputBytes
    pure 0
  | [backend, "--block-source"] =>
    Zcash.Runtime.Zip229.run backend Zcash.Primitives.Blake2b256.Batch.maxInputBytes true
    pure 0
  | [backend, "--max-input-bytes", limit] =>
    match limit.toNat? with
    | some limit =>
      Zcash.Runtime.Zip229.run backend limit
      pure 0
    | none => pure 2
  | _ =>
    (← IO.getStderr).putStrLn
      "usage: historical_v6_digest_probe BLAKE2B256_BATCH [--block-source | --max-input-bytes N]"
    pure 2
