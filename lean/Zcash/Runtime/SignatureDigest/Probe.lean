import Lean.Data.Json
import Zcash.Block.Supported.Exec
import Zcash.Runtime.SignatureDigest.Blake2b
import Zcash.Transaction.SignatureDigest.V3.Batches

namespace Zcash.Runtime.SignatureDigest

open Lean
open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest

private abbrev ReplyError := String × String

inductive Evaluation where
  | digest (cursor : Cursor) (context : V3.Context)
  | block (cursor : Cursor) (context : V3.Context)
  | primitive (messages : List (Personalization × ByteArray))

structure Input where
  job : Nat
  occurrence : Nat
  evaluation : Evaluation

private def optionalNat (object : Json) (name : String) (fallback : Nat) : Except String Nat :=
  match object.getObjVal? name with
  | .ok value => value.getNat?
  | .error _ => pure fallback

private def boundedUInt32 (object : Json) (name : String) : Except String UInt32 := do
  let value ← (← object.getObjVal? name).getNat?
  if value < 2 ^ 32 then pure (UInt32.ofNat value) else throw s!"{name} does not fit UInt32"

private def decodePersonalization (json : Json) :
    Except String Zcash.Primitives.Blake2b256.Personalization := do
  let bytes ← Zcash.Runtime.LegacyIdentity.decodeHex json
  if width : bytes.size = 16 then
    pure (⟨bytes, width⟩ : Zcash.Primitives.Blake2b256.Personalization)
  else
    throw "expected a 16-byte personalization"

private def parseContext (json : Json) : Except String V3.Context := do
  let branchId ← boundedUInt32 json "branchId"
  let rawHashType ← boundedUInt32 json "rawHashType"
  let targetJson ← json.getObjVal? "target"
  let kind ← (← targetJson.getObjVal? "kind").getStr?
  let target ← match kind with
    | "none" => pure V3.Target.noTransparentInput
    | "transparent" => do
      let index ← (← targetJson.getObjVal? "index").getNat?
      let scriptCode ← Zcash.Runtime.LegacyIdentity.decodeHex (← targetJson.getObjVal? "scriptCode")
      let amount ← (← targetJson.getObjVal? "amount").getInt?
      pure (.transparent index scriptCode amount)
    | _ => throw "unknown signature digest target"
  pure ⟨branchId, rawHashType, target⟩

private def boundedCursor (json : Json) : Except String Cursor := do
  let bytes ← Zcash.Runtime.LegacyIdentity.decodeHex (← json.getObjVal? "bytes")
  let start ← optionalNat json "start" 0
  let limit ← optionalNat json "limit" bytes.size
  if start ≤ limit && limit ≤ bytes.size then
    pure ⟨bytes, start, limit⟩
  else
    throw "invalid source bounds"

/-- Block requests always decode the complete supplied block interval; the
selected transaction extent is derived from its framing, never supplied by a
caller. -/
private def wholeBlockCursor (json : Json) : Except String Cursor := do
  let bytes ← Zcash.Runtime.LegacyIdentity.decodeHex (← json.getObjVal? "bytes")
  pure ⟨bytes, 0, bytes.size⟩

private def parsePrimitiveMessage (json : Json) : Except String (Personalization × ByteArray) := do
  let personalization ← decodePersonalization (← json.getObjVal? "personalization")
  let input ← Zcash.Runtime.LegacyIdentity.decodeHex (← json.getObjVal? "input")
  pure (personalization, input)

private def parseInput (json : Json) : Except String Input := do
  let job ← (← json.getObjVal? "job").getNat?
  let occurrence ← (← json.getObjVal? "occurrence").getNat?
  let kind ← (← json.getObjVal? "kind").getStr?
  let evaluation ← match kind with
    | "digest" => pure (.digest (← boundedCursor json) (← parseContext (← json.getObjVal? "context")))
    | "block" => pure (.block (← wholeBlockCursor json) (← parseContext (← json.getObjVal? "context")))
    | "primitive" => do
      let messages ← (← json.getObjVal? "messages").getArr?
      pure (.primitive (← messages.mapM parsePrimitiveMessage).toList)
    | _ => throw "unknown signature digest probe operation"
  pure ⟨job, occurrence, evaluation⟩

private def batchError : Batch.Error → ReplyError
  | .inputLimit => ("resource", "inputLimit")
  | .wrongCardinality => ("protocol", "wrongCardinality")
  | .requestMismatch => ("protocol", "requestMismatch")
  | .digestWidth => ("protocol", "digestWidth")

private def digestError : V3.Error → ReplyError
  | .wire .resourceRefused => ("resource", "wireLimit")
  | .wire (.unsupported _) => ("wire", "unsupported")
  | .wire _ => ("wire", "malformed")
  | .inputIndex => ("context", "inputIndex")
  | .scriptLength => ("context", "scriptLength")
  | .amountRange => ("context", "amountRange")
  | .missingAuthorization => ("context", "missingAuthorization")

private def stagedError : V3.Batches.Error → ReplyError
  | .digest error => digestError error
  | .batch error => batchError error
  | .finalCardinality => ("protocol", "finalCardinality")

private def transportError : TransportError → ReplyError
  | .processFailure => ("backend", "processFailure")
  | .malformedReply => ("protocol", "malformedReply")
  | .transportLimit => ("resource", "transportLimit")
  | .requestLimit => ("resource", "requestLimit")

private def blockError : Zcash.Block.Supported.Error → ReplyError
  | .resourceRefused => ("resource", "wireLimit")
  | .transaction _ (.v3 .resourceRefused) => ("resource", "wireLimit")
  | .transaction _ (.v3 (.unsupported _)) => ("wire", "unsupported")
  | _ => ("wire", "malformed")

private def resultJson (digest : Digest) (view : Zcash.Transaction.V3.View) : Json :=
  Json.mkObj [
    ("digest", toJson (Zcash.Runtime.LegacyIdentity.encodeHex digest.val)),
    ("start", toJson view.span.start), ("stop", toJson view.span.stop)]

private def primitiveResult (digests : List Digest) : Json :=
  Json.mkObj [("digests", toJson (digests.map fun digest =>
    Zcash.Runtime.LegacyIdentity.encodeHex digest.val))]

private def evaluateDigest
    (send : List Batch.Request → Transport (List Batch.Reply))
    (job occurrence : Nat) (cursor : Cursor) (context : V3.Context) :
    Transport (Except ReplyError Json) := do
  match ← V3.Batches.decodeExactM send job occurrence cursor context with
  | .error error => return .error (stagedError error)
  | .ok (digest, view) => return .ok (resultJson digest view)

private def evaluateBlock
    (send : List Batch.Request → Transport (List Batch.Reply))
    (job occurrence : Nat) (cursor : Cursor) (context : V3.Context) :
    Transport (Except ReplyError Json) := do
  match Zcash.Block.Supported.decodeExact cursor with
  | .error error => return .error (blockError error)
  | .ok block =>
    match block.transactions[occurrence]? with
    | none => return .error ("context", "occurrence")
    | some (.v3 view) =>
      match ← V3.Batches.runM send job occurrence view context with
      | .error error => return .error (stagedError error)
      | .ok digest => return .ok (resultJson digest view)
    | some _ => return .error ("wire", "notV3")

private def evaluatePrimitive
    (send : List Batch.Request → Transport (List Batch.Reply))
    (job occurrence : Nat) (messages : List (Personalization × ByteArray)) :
    Transport (Except ReplyError Json) := do
  let requests := Batch.planPrimitive job occurrence messages
  match Batch.planWithin requests with
  | .error error => return .error (batchError error)
  | .ok requests =>
    match Batch.check requests (← send requests) with
    | .error error => return .error (batchError error)
    | .ok digests => return .ok (primitiveResult digests)

private def evaluate
    (send : List Batch.Request → Transport (List Batch.Reply)) (input : Input) :
    Transport (Except ReplyError Json) :=
  match input.evaluation with
  | .digest cursor context => evaluateDigest send input.job input.occurrence cursor context
  | .block cursor context => evaluateBlock send input.job input.occurrence cursor context
  | .primitive messages => evaluatePrimitive send input.job input.occurrence messages

private def report (result : Except ReplyError Json) (trace : List Json) : Json :=
  Json.mkObj (("trace", toJson trace) :: match result with
    | .ok value => [("status", toJson "ok"), ("result", value)]
    | .error (kind, code) => [("status", toJson "refused"), ("kind", toJson kind), ("code", toJson code)])

private def evaluateJson (backend : String) (json : Json) : IO Json := do
  let trace ← IO.mkRef ([] : List Json)
  let result ← match parseInput json with
  | .error _ => pure (.error ("protocol", "malformedRequest"))
  | .ok input =>
    if input.job ≥ 2 ^ 64 then pure (.error ("resource", "jobLimit"))
    else if input.occurrence ≥ 2 ^ 64 then pure (.error ("resource", "occurrenceLimit"))
    else
      match ← (evaluate (exchange backend trace) input).run with
      | .error error => pure (.error (transportError error))
      | .ok result => pure result
  pure (report result (← trace.get).reverse)

/-- Read one probe request or an array of independent requests. Array elements
retain their own trace and refusal boundary. -/
def run (backend : String) : IO Unit := do
  let raw ← (← IO.getStdin).readToEnd
  let output ← match Json.parse raw with
  | .error _ => pure (report (.error ("protocol", "malformedRequest")) [])
  | .ok json =>
    match json.getArr? with
    | .ok inputs => pure (toJson (← inputs.mapM (evaluateJson backend)).toList)
    | .error _ => evaluateJson backend json
  IO.println output.compress

end Zcash.Runtime.SignatureDigest

def main (args : List String) : IO UInt32 := do
  match args with
  | [backend] => do
    Zcash.Runtime.SignatureDigest.run backend
    pure 0
  | _ => do
    (← IO.getStderr).putStrLn "usage: historical_v3_signature_digest_probe BLAKE2B256_BATCH"
    pure 2
