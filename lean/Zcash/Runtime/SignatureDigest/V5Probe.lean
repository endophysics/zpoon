module

import Zcash.Block.Supported.Exec
import Zcash.Transaction.AuthorizationCommitment.V5.Exec
import Zcash.Transaction.Identity.V5.Exec
import Zcash.Transaction.SignatureDigest.V5.Exec
import Zcash.Runtime.SignatureDigest.StagedProbe

namespace Zcash.Runtime.Zip244

open Lean
open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction.Digest.V5
open Zcash.Runtime.SignatureDigest.StagedProbe
open Zcash.Transaction

private def wireFailure : Zcash.Transaction.V5.Error → Failure
  | .envelope _ => ("wire", "envelope")
  | .unsupported _ => ("wire", "not-v5")
  | .malformed .trailingBytes => ("wire", "trailing-bytes")
  | .malformed _ => ("wire", "malformed")
  | .resourceRefused => ("resource", "decode-budget")

private def signingFailure : Zcash.Transaction.SignatureDigest.V5.Error → Failure
  | .hashType => ("context", "hash-type")
  | .inputIndex => ("context", "input-index")
  | .singleOutput => ("context", "single-output")
  | .contextLength => ("context", "context-length")
  | .previousOutputValue => ("context", "previous-output-value")
  | .scriptLength => ("context", "script-length")
  | .coinbaseTarget => ("context", "coinbase-target")
  | .wire error => wireFailure error

private def selectView (cursor : Cursor) (occurrence : Nat) (fromBlock : Bool) :
    Except Failure Zcash.Transaction.V5.View := do
  if !fromBlock then
    (Zcash.Transaction.V5.decodeExact cursor).mapError wireFailure
  else
    let block ← (Zcash.Block.Supported.decodeExact ⟨cursor.bytes, 0, cursor.bytes.size⟩).mapError
      fun _ => ("wire", "block")
    let some (.v5 view) := block.transactions[occurrence]? | throw ("occurrence", "not-v5")
    if view.span.start = cursor.position && view.span.stop = cursor.limit then pure view
    else throw ("occurrence", "source-interval")

private def prepare (admission : Admission) (json : Json) (fromBlock : Bool) :
    Except Failure (Zcash.Transaction.V5.View × Staged.Scope × Node) := do
  let _ ← text json "id"
  let job ← nat json "job"
  let occurrence ← nat json "occurrence"
  let serial ← field json "request"
  let signingRequest ← if isNull serial then pure none else some <$> protocol serial.getNat?
  let cursor ← source admission json
  let view ← selectView cursor occurrence fromBlock
  let signing ← field json "signing"
  let (index, node) ← match ← text json "operation" with
    | "txid" => do
      if !isNull signing || signingRequest.isSome then throw ("context", "signing-context")
      pure (0, Zcash.Transaction.Identity.V5.tree view)
    | "authorization" => do
      if !isNull signing || signingRequest.isSome then throw ("context", "signing-context")
      pure (0, Zcash.Transaction.AuthorizationCommitment.V5.tree view)
    | "signature" => do
      if signingRequest.isNone then throw ("context", "signing-context")
      let context ← parseSigning admission signing
      let index := match context.target with
        | .shielded => 0
        | .transparent index _ => index
      let node ← (Zcash.Transaction.SignatureDigest.V5.tree view context).mapError signingFailure
      pure (index, node)
    | _ => throw ("protocol", "operation")
  pure (view, { job, occurrence, index, signingRequest }, node)

private def evaluate (admission : Admission) (backend : String) (limit : Nat) (fromBlock : Bool) (request : Json) :
    IO Json := do
  match prepare admission request fromBlock with
  | .error failure => pure (refused request failure)
  | .ok (view, scope, node) =>
    let classification :=
      if Zcash.Transaction.SignatureDigest.V5.isCoinbase view then "coinbase"
      else if view.inputs.isEmpty then "no-inputs" else "ordinary"
    observe backend limit request scope node view.bytes view.span classification

def run (backend : String) (limit : Nat) (fromBlock : Bool := false) : IO Unit :=
  serve productionAdmission (evaluate productionAdmission backend limit fromBlock)

private def runControls (backend : String) (limit : Nat) : IO Unit :=
  serve controlAdmission (evaluate controlAdmission backend limit false)

end Zcash.Runtime.Zip244

public def main (args : List String) : IO UInt32 := do
  match args with
  | [backend] => do
    Zcash.Runtime.Zip244.run backend Zcash.Primitives.Blake2b256.Batch.maxInputBytes
    pure 0
  | [backend, "--block-source"] => do
    Zcash.Runtime.Zip244.run backend Zcash.Primitives.Blake2b256.Batch.maxInputBytes true
    pure 0
  | [backend, "--admission-test-limits"] => do
    Zcash.Runtime.Zip244.runControls backend Zcash.Primitives.Blake2b256.Batch.maxInputBytes
    pure 0
  | [backend, "--max-input-bytes", limit] =>
    match limit.toNat? with
    | some limit => do
      Zcash.Runtime.Zip244.run backend limit
      pure 0
    | none => pure 2
  | _ => do
    (← IO.getStderr).putStrLn
      "usage: historical_v5_digest_probe BLAKE2B256_BATCH [--block-source | --admission-test-limits | --max-input-bytes N]"
    pure 2
