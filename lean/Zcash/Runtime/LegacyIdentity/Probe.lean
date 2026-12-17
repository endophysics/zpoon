module

import Zcash.Block.Supported.Identity.Batches
import Zcash.Runtime.LegacyIdentity.Sha256

namespace Zcash.Runtime.LegacyIdentity

open Lean
open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Sha256
open Zcash.Types (Hash32)
open Zcash.Block.Supported (View)

abbrev Merkle := Zcash.Commitments.TransactionMerkle.Result
private abbrev ReplyError := String × String

inductive Evaluation where
  | block (cursor : Cursor)
  | tree (leaves : List Hash32)
  | single (messages : List ByteArray)

private def optionalNat (object : Json) (name : String) (fallback : Nat) : Except String Nat :=
  match object.getObjVal? name with
  | .ok value => value.getNat?
  | .error _ => pure fallback

private def parseInput (json : Json) : Except String (Nat × Evaluation) := do
  let job ← (← json.getObjVal? "job").getNat?
  match ← (← json.getObjVal? "kind").getStr? with
  | "block" =>
    let bytes ← decodeHex (← json.getObjVal? "bytes")
    let start ← optionalNat json "start" 0
    let limit ← optionalNat json "limit" bytes.size
    pure (job, .block ⟨bytes, start, limit⟩)
  | "tree" =>
    let ids ← (← json.getObjVal? "leaves").getArr?
    let leaves ← ids.mapM fun json => do
      let bytes ← decodeHex json
      let some leaf := Hash32.ofWireBytes bytes | throw "expected a 32-byte leaf"
      pure leaf
    pure (job, .tree leaves.toList)
  | "single" =>
    let messages ← (← json.getObjVal? "messages").getArr?
    pure (job, .single (← messages.mapM decodeHex).toList)
  | _ => throw "unknown probe operation"

private def shaError : Batch.Error → ReplyError
  | .inputLimit => ("resource", "inputLimit")
  | .wrongCardinality => ("protocol", "wrongCardinality")
  | .requestMismatch => ("protocol", "requestMismatch")
  | .digestWidth => ("protocol", "digestWidth")

private def merkleError : Zcash.Commitments.TransactionMerkle.BatchError → ReplyError
  | .sha error => shaError error
  | .levelLimit => ("resource", "levelLimit")

private def blockError : Zcash.Block.Supported.Identity.BatchFailure → ReplyError
  | .unsupportedIdentity => ("identity", "unsupportedIdentity")
  | .transactions error => shaError error
  | .merkle error => merkleError error
  | .wire (.transaction _ (.unsupported _)) => ("wire", "unsupported")
  | .wire (.transaction _ (.v1 .resourceRefused))
  | .wire (.transaction _ (.effectiveV2 .resourceRefused))
  | .wire (.transaction _ (.v3 .resourceRefused))
  | .wire (.transaction _ (.v4 .resourceRefused))
  | .wire (.transaction _ (.v5 .resourceRefused))
  | .wire (.transaction _ (.v6 .resourceRefused))
  | .wire .resourceRefused => ("resource", "wireLimit")
  | .wire _ => ("wire", "malformed")

private def transportError : TransportError → ReplyError
  | .processFailure => ("backend", "processFailure")
  | .malformedReply => ("protocol", "malformedReply")
  | .transportLimit => ("resource", "transportLimit")

private def rootFields (root : Hash32) : List (String × Json) :=
  [("rootWire", toJson (encodeHex root.toWireBytes)), ("rootDisplay", toJson root.displayHex)]

private def occurrence (view : Zcash.Transaction.Supported.View) (id : Hash32) : Json :=
  Json.mkObj [("start", toJson view.span.start), ("stop", toJson view.span.stop),
    ("idWire", toJson (encodeHex id.toWireBytes)), ("idDisplay", toJson id.displayHex)]

private def blockJson (result : Zcash.Block.Supported.Identity.Result) (view : View) : Json :=
  Json.mkObj (rootFields result.root ++
    [("transactions", toJson (view.transactions.zipWith occurrence result.ids)),
     ("claimedRootWire", toJson (encodeHex view.header.merkleRoot.toWireBytes)),
     ("matchesHeader", toJson result.matchesHeader), ("mutated", toJson result.mutated),
     ("duplicateIds", toJson result.duplicateIds)])

private def evaluate (send : List Batch.Request → Transport (List Batch.Reply))
    (job : Nat) : Evaluation → Transport (Except ReplyError Json)
  | .block cursor => do
    match ← Zcash.Block.Supported.Identity.decodeBatchesM send job cursor with
    | .error error => return .error (blockError error)
    | .ok (result, view) => return .ok (blockJson result view)
  | .tree leaves => do
    match ← Zcash.Commitments.TransactionMerkle.reduceBatchesM send job leaves.length 0 false leaves with
    | .error error => return .error (merkleError error)
    | .ok tree => return .ok (Json.mkObj (rootFields tree.root ++ [
      ("mutated", toJson tree.mutated),
      ("duplicateIds", toJson (Zcash.Commitments.TransactionMerkle.duplicateIds leaves))]))
  | .single messages => do
    match Batch.planWithin job .primitive messages with
    | .error error => return .error (shaError error)
    | .ok requests =>
      match Batch.check requests (← send requests) with
      | .error error => return .error (shaError error)
      | .ok digests => return .ok (Json.mkObj [("digests", toJson (digests.map (encodeHex ·.val)))])

private def report (result : Except ReplyError Json) (trace : List Json) : Json :=
  Json.mkObj (("trace", toJson trace) :: match result with
    | .ok value => [("status", toJson "ok"), ("result", value)]
    | .error (kind, code) => [("status", toJson "refused"), ("kind", toJson kind), ("code", toJson code)])

def run (backend : String) : IO Unit := do
  let raw ← (← IO.getStdin).readToEnd
  let trace ← IO.mkRef ([] : List Json)
  let result ← match Json.parse raw >>= parseInput with
    | .error _ => pure (.error ("protocol", "malformedRequest"))
    | .ok (job, evaluation) => do
      if job ≥ 2 ^ 64 then pure (.error ("resource", "jobLimit"))
      else
        match ← (evaluate (exchange backend trace) job evaluation).run with
        | .error error => pure (.error (transportError error))
        | .ok result => pure result
  IO.println (report result (← trace.get).reverse).compress

end Zcash.Runtime.LegacyIdentity

public def main (args : List String) : IO UInt32 := do
  match args with
  | [backend] => Zcash.Runtime.LegacyIdentity.run backend; pure 0
  | _ => (← IO.getStderr).putStrLn "usage: historical_legacy_identity_probe SHA256_BATCH"; pure 2
