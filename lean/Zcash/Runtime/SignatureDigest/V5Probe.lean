import Zcash.Block.Supported.Exec
import Zcash.Transaction.AuthorizationCommitment.V5.Exec
import Zcash.Transaction.Digest.V5.Staged
import Zcash.Transaction.Identity.V5.Exec
import Zcash.Transaction.SignatureDigest.V5.Exec
import Zcash.Runtime.SignatureDigest.Blake2b

namespace Zcash.Runtime.Zip244

open Lean
open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction.Digest.V5
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)
open Zcash.Runtime.SignatureDigest (exchange stageName TransportError)
open Zcash.Transaction

private abbrev Failure := String × String
private abbrev Signing := Zcash.Transaction.SignatureDigest.V5.Context
private abbrev SigningTarget := Zcash.Transaction.SignatureDigest.V5.Target

private def protocol (value : Except String α) : Except Failure α :=
  value.mapError fun _ => ("protocol", "malformed-request")

private def field (object : Json) (name : String) : Except Failure Json :=
  protocol (object.getObjVal? name)

private def nat (object : Json) (name : String) : Except Failure Nat := do
  protocol (← field object name).getNat?

private def text (object : Json) (name : String) : Except Failure String := do
  protocol (← field object name).getStr?

private def isNull : Json → Bool
  | .null => true
  | _ => false

private def parsePrevious (json : Json) : Except Failure Zcash.Transaction.Transparent.Wire.Output := do
  let value ← protocol (← field json "value").getInt?
  let scriptPubKey ← protocol (decodeHex (← field json "scriptPubKey"))
  return ⟨value, scriptPubKey⟩

private def parseSigning (json : Json) : Except Failure Signing := do
  let ordinal ← field json "inputIndex"
  let mode ← field json "hashType"
  let target : SigningTarget ← match ← text json "target" with
    | "shielded" =>
      if isNull ordinal && isNull mode then pure .shielded else throw ("context", "signing-context")
    | "transparent" => do
      let index ← ordinal.getNat?.mapError fun _ => ("context", "input-index")
      let hashType ← mode.getInt?.mapError fun _ => ("context", "hash-type")
      pure (.transparent index hashType)
    | _ => throw ("context", "signing-context")
  let previous ← protocol (← field json "previousOutputs").getArr?
  return ⟨target, (← previous.mapM parsePrevious).toList⟩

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

private def scheduleFailure : Staged.Error → Failure
  | .batch .inputLimit => ("resource", "input-limit")
  | .batch .wrongCardinality => ("transport", "wrong-cardinality")
  | .batch .requestMismatch => ("transport", "request-mismatch")
  | .batch .digestWidth => ("transport", "digest-width")
  | .schedule => ("transport", "schedule")

private def transportFailure : TransportError → Failure
  | .processFailure => ("transport", "primitive-process")
  | .malformedReply => ("transport", "malformed-reply")
  | .transportLimit => ("resource", "transport-limit")
  | .requestLimit => ("resource", "request-limit")

private def source (json : Json) : Except Failure Cursor := do
  let supplied ← text json "sourceHex"
  if supplied.utf8ByteSize > 16 * 1024 * 1024 then throw ("resource", "source-length")
  let bytes ← decodeHex (toJson supplied) |>.mapError fun _ => ("protocol", "source-hex")
  let start ← nat json "start"
  let limit ← nat json "limit"
  if start ≤ limit && limit ≤ bytes.size then pure ⟨bytes, start, limit⟩
  else throw ("wire", "source-range")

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

private def prepare (json : Json) (fromBlock : Bool) :
    Except Failure (Zcash.Transaction.V5.View × Staged.Scope × Node) := do
  let _ ← text json "id"
  let job ← nat json "job"
  let occurrence ← nat json "occurrence"
  let serial ← field json "request"
  let signingRequest ← if isNull serial then pure none else some <$> protocol serial.getNat?
  let cursor ← source json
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
      let context ← parseSigning signing
      let index := match context.target with
        | .shielded => 0
        | .transparent index _ => index
      let node ← (Zcash.Transaction.SignatureDigest.V5.tree view context).mapError signingFailure
      pure (index, node)
    | _ => throw ("protocol", "operation")
  pure (view, ⟨job, occurrence, index, signingRequest⟩, node)

mutual
  private def treeJson (tree : Node) : Json :=
    match tree with
    | .hash stage person _ children _ => Json.mkObj [
        ("stage", toJson (stageName stage)), ("personalization", toJson (encodeHex person.val)),
        ("children", toJson (treesJson children))]
  termination_by structural tree

  private def treesJson (trees : List Node) : List Json :=
    match trees with
    | [] => []
    | tree :: tail => treeJson tree :: treesJson tail
  termination_by structural trees
end

private def response (request : Json) (status : String) (layers : List Json)
    (fields : List (String × Json)) : Json :=
  Json.mkObj (("request", request) :: ("status", toJson status) ::
    ("provider", toJson "lean-staged") :: ("layers", toJson layers) :: fields)

private def refused (request : Json) (failure : Failure) (layers : List Json := []) : Json :=
  response request "refused" layers [("kind", toJson failure.1), ("code", toJson failure.2)]

private def evaluate (backend : String) (limit : Nat) (fromBlock : Bool) (request : Json) : IO Json := do
  match prepare request fromBlock with
  | .error failure => pure (refused request failure)
  | .ok (view, scope, node) =>
    let trace ← IO.mkRef ([] : List Json)
    let computed ← (Staged.runM (exchange backend trace) scope node limit).run
    let layers := (← trace.get).reverse
    match computed with
    | .error failure => pure (refused request (transportFailure failure) layers)
    | .ok (.error failure) => pure (refused request (scheduleFailure failure) layers)
    | .ok (.ok digest) =>
      let classification :=
        if Zcash.Transaction.SignatureDigest.V5.isCoinbase view then "coinbase"
        else if view.inputs.isEmpty then "no-inputs" else "ordinary"
      pure (response request "ok" layers [
        ("classification", toJson classification),
        ("source", Json.mkObj [("start", toJson view.span.start), ("stop", toJson view.span.stop),
          ("wireHex", toJson (encodeHex (view.span.extract view.bytes)))]),
        ("tree", treeJson node), ("digest", toJson (encodeHex digest.val))])

/-- JSONL admission and source/context checks precede any primitive exchange. -/
def run (backend : String) (limit : Nat) (fromBlock : Bool := false) : IO Unit := do
  let lines := (← (← IO.getStdin).readToEnd).splitOn "\n"
  let output ← IO.getStdout
  for line in lines do
    unless line.isEmpty do
      let result ← match Json.parse line with
        | .error _ => pure (refused .null ("protocol", "malformed-request"))
        | .ok request => evaluate backend limit fromBlock request
      output.putStrLn result.compress

end Zcash.Runtime.Zip244

def main (args : List String) : IO UInt32 := do
  match args with
  | [backend] => do
    Zcash.Runtime.Zip244.run backend Zcash.Primitives.Blake2b256.Batch.maxInputBytes
    pure 0
  | [backend, "--block-source"] => do
    Zcash.Runtime.Zip244.run backend Zcash.Primitives.Blake2b256.Batch.maxInputBytes true
    pure 0
  | [backend, "--max-input-bytes", limit] =>
    match limit.toNat? with
    | some limit => do
      Zcash.Runtime.Zip244.run backend limit
      pure 0
    | none => pure 2
  | _ => do
    (← IO.getStderr).putStrLn
      "usage: historical_v5_digest_probe BLAKE2B256_BATCH [--block-source | --max-input-bytes N]"
    pure 2
