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

/-- Admission limits are checked before hexadecimal decoding.  Production
limits are harness resource limits, not ZIP 244 validity rules. -/
private structure Admission where
  requestLineBytes : Nat
  sourceHexBytes : Nat
  previousOutputs : Nat
  scriptBytes : Nat
  contextScriptBytes : Nat

private def productionAdmission : Admission := {
  requestLineBytes := 16 * 1024 * 1024,
  sourceHexBytes := 4_000_000,
  previousOutputs := 48_780,
  scriptBytes := 2_000_000,
  contextScriptBytes := 4_000_000
}

/-- Small limits exercise the same incremental reader in seconds.  This option
is test-only; normal invocations always use `productionAdmission`. -/
private def controlAdmission : Admission := {
  requestLineBytes := 65_536,
  sourceHexBytes := 16_000,
  previousOutputs := 4,
  scriptBytes := 8_000,
  contextScriptBytes := 16_000
}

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

private def parsePrevious (admission : Admission) (json : Json) (remaining : Nat) :
    Except Failure (Zcash.Transaction.Transparent.Wire.Output × Nat) := do
  let value ← protocol (← field json "value").getInt?
  let supplied ← text json "scriptPubKey"
  let encoded := supplied.utf8ByteSize
  if 2 * admission.scriptBytes < encoded then throw ("resource", "script-length")
  let materialized := encoded / 2
  if remaining < materialized then throw ("resource", "script-total-length")
  let scriptPubKey ← protocol (decodeHex (toJson supplied))
  return (⟨value, scriptPubKey⟩, remaining - scriptPubKey.size)

private def parsePreviousOutputs (admission : Admission) (previous : Array Json) :
    Except Failure (List Zcash.Transaction.Transparent.Wire.Output) := do
  if admission.previousOutputs < previous.size then throw ("resource", "previous-output-count")
  let state ← previous.foldlM (init := (([] : List Zcash.Transaction.Transparent.Wire.Output),
      admission.contextScriptBytes)) fun state item => do
    let (output, remaining) ← parsePrevious admission item state.2
    pure (output :: state.1, remaining)
  pure state.1.reverse

private def parseSigning (admission : Admission) (json : Json) : Except Failure Signing := do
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
  return ⟨target, ← parsePreviousOutputs admission previous⟩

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

private def source (admission : Admission) (json : Json) : Except Failure Cursor := do
  let supplied ← text json "sourceHex"
  if admission.sourceHexBytes < supplied.utf8ByteSize then throw ("resource", "source-length")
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

private def evaluate (admission : Admission) (backend : String) (limit : Nat) (fromBlock : Bool) (request : Json) :
    IO Json := do
  match prepare admission request fromBlock with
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

/-- One-byte reads are deliberate: stdio chunk reads can wait past LF.  A line
that exceeds the cap is refused immediately, then its suffix is drained before
the next line is parsed, so no partial request can become a new request. -/
private inductive Frame where
  | eof
  | line (text : String)
  | refused (failure : Failure)
  | overlong

private def writeJson (stream : IO.FS.Stream) (json : Json) : IO Unit := do
  stream.putStr (json.compress ++ "\n")
  stream.flush

private def discardOversizedLine (input : IO.FS.Stream) : IO Unit := do
  while true do
    let bytes ← input.read 1
    if bytes.isEmpty || bytes.get! 0 == 10 then break

private def readRequestBody (input : IO.FS.Stream) (body : ByteArray) (remaining : Nat) :
    IO Frame := do
  let bytes ← input.read 1
  if bytes.isEmpty then
    return if body.isEmpty then .eof else .refused ("protocol", "malformed-request")
  let byte := bytes.get! 0
  if byte == 10 then
    match String.fromUTF8? body with
    | some line => return .line line
    | none => return .refused ("protocol", "request-utf8")
  else
    match remaining with
    | 0 => return .overlong
    | fuel + 1 => readRequestBody input (body.push byte) fuel
termination_by structural remaining

private def serve (admission : Admission) (input output : IO.FS.Stream) (backend : String)
    (limit : Nat) (fromBlock : Bool) : IO Unit := do
  while true do
    match ← readRequestBody input ByteArray.empty admission.requestLineBytes with
    | .eof => break
    | .overlong =>
      writeJson output (refused .null ("resource", "request-line-length"))
      discardOversizedLine input
    | .refused failure => writeJson output (refused .null failure)
    | .line "" => pure ()
    | .line line =>
      let result ← match Json.parse line with
        | .error _ => pure (refused .null ("protocol", "malformed-request"))
        | .ok request => evaluate admission backend limit fromBlock request
      writeJson output result

/-- JSONL admission is bounded before parsing.  Malformed UTF-8 and JSON frames
are refused and the next LF-delimited frame is served; oversized frames are
drained before that continuation. -/
private def runWith (admission : Admission) (backend : String) (limit : Nat) (fromBlock : Bool) : IO Unit := do
  serve admission (← IO.getStdin) (← IO.getStdout) backend limit fromBlock

def run (backend : String) (limit : Nat) (fromBlock : Bool := false) : IO Unit :=
  runWith productionAdmission backend limit fromBlock

private def runControls (backend : String) (limit : Nat) : IO Unit :=
  runWith controlAdmission backend limit false

end Zcash.Runtime.Zip244

def main (args : List String) : IO UInt32 := do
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
