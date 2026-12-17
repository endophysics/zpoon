module

import Zcash.Block.V1.Exec
import Zcash.Runtime.Historical.Protocol
import Zcash.Validation.Historical.V1BlockProjectionExec
meta import Zcash.Block.V1.Exec
meta import Zcash.Runtime.Historical.Protocol
meta import Zcash.Validation.Historical.V1BlockProjectionExec

namespace Tests.WireV1BlockNative

open Lean Zcash.Types
open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Runtime.Historical.Protocol (decodeBlockProjection hexOfBytes)
open Zcash.Validation.Historical.V1BlockProjection
open Zcash.Validation.Historical.BlockProjection

private def decodeSpan (json : Json) : Except String (Nat × Nat) := do
  let values ← json.getArr?
  if values.size != 2 then throw "span must have two endpoints"
  pure (← values[0]!.getNat?, ← values[1]!.getNat?)

private def decodeSpans (json : Json) : Except String (List (Nat × Nat)) := do
  (← json.getArr?).toList.mapM decodeSpan

private def expectedBytes (raw : ByteArray) (spans : List (Nat × Nat)) : List ByteArray :=
  spans.map fun (start, stop) => raw.extract start stop

private def transactionHash (preimages : List ByteArray)
    (transactions : List Zcash.Validation.Historical.Transaction) (candidate : ByteArray) : Hash32 :=
  match preimages, transactions with
  | preimage :: preimages, transaction :: transactions =>
      if candidate == preimage then transaction.hash else transactionHash preimages transactions candidate
  | _, _ => Hash32.zero

private def headerJson (block : Zcash.Primitives.Historical.Block)
    (header : Zcash.Header.Wire.View) : Json :=
  let original := header.span.extract header.bytes
  Json.mkObj [
    ("rawVersion", toJson header.rawVersion.toNat), ("hash", toJson (Hash32.displayHex block.hash)),
    ("parentHash", toJson (Hash32.displayHex header.parentHash)),
    ("merkleRoot", toJson (Hash32.displayHex header.merkleRoot)),
    ("commitment", toJson (Hash32.displayHex header.commitment)), ("time", toJson header.time.toNat),
    ("nBits", toJson header.nBits.toNat), ("nonce", toJson (hexOfBytes (header.nonce.extract header.bytes))),
    ("solution", toJson (hexOfBytes (header.solution.extract header.bytes))),
    ("rawSize", toJson original.size), ("rawHex", toJson (hexOfBytes original))]

private def namedFieldsAgree (left right : Json) : List String → Except String Bool
  | [] => pure true
  | name :: names => do
      if (← left.getObjVal? name) != (← right.getObjVal? name) then pure false
      else namedFieldsAgree left right names

private def headerAgrees (left right : Json) : Except String Bool :=
  namedFieldsAgree left right ["rawVersion", "hash", "parentHash", "merkleRoot", "commitment", "time",
    "nBits", "nonce", "solution", "rawSize", "rawHex"]

private def spansOfTransactions (transactions : List Zcash.Transaction.V1.View) : List (List Nat) :=
  transactions.map fun transaction => [transaction.span.start, transaction.span.stop]

private def inputSpans (transactions : List Zcash.Transaction.V1.View) : List (List Nat) :=
  transactions.flatMap fun transaction => transaction.inputs.map fun input =>
    [input.scriptSig.start, input.scriptSig.stop]

private def outputSpans (transactions : List Zcash.Transaction.V1.View) : List (List Nat) :=
  transactions.flatMap fun transaction => transaction.outputs.map fun output =>
    [output.scriptPubKey.start, output.scriptPubKey.stop]

private def checkMismatch (digests : Digests) (cursor : Cursor)
    (actualHeader : Json) (item : Json) : Except String String := do
  let label ← item.getObjValAs? String "field"
  let record ← item.getObjVal? "record"
  let suppliedHeader ← record.getObjVal? "header"
  let suppliedBlock ← decodeBlockProjection (← record.getObjVal? "block") |>.mapError fun
    | .malformed why => s!"{label}: malformed block projection: {why}"
  let headerMatches ← headerAgrees actualHeader suppliedHeader
  let blockMatches ← match check digests cursor suppliedBlock with
    | .ok _ => pure true
    | .error .nativeMismatch => pure false
    | .error error => throw s!"{label}: unexpected projection error {reprStr error}"
  if headerMatches && blockMatches then throw s!"{label}: changed whole record was accepted"
  pure label

private def compare (bytes : ByteArray) (request : Json) : Except String Json := do
  let expected ← request.getObjVal? "expected"
  let expectedHeader ← expected.getObjVal? "header"
  let expectedBlock ← decodeBlockProjection (← expected.getObjVal? "block") |>.mapError fun
    | .malformed why => s!"expected projection DTO: {why}"
  let native ← request.getObjVal? "native"
  let nativeHeader ← native.getObjVal? "header"
  let nativeBlock ← decodeBlockProjection (← native.getObjVal? "block") |>.mapError fun
    | .malformed why => s!"native projection DTO: {why}"
  let spans ← request.getObjVal? "spans"
  let expectedHeaderSpan ← decodeSpan (← spans.getObjVal? "header")
  let expectedCountSpan ← decodeSpan (← spans.getObjVal? "count")
  let expectedTransactionSpans ← decodeSpans (← spans.getObjVal? "transactions")
  let expectedInputSpans ← spans.getObjVal? "inputs"
  let expectedOutputSpans ← spans.getObjVal? "outputs"
  let expectedBlockSpan ← decodeSpan (← spans.getObjVal? "block")
  let cursor : Cursor := ⟨bytes, 0, bytes.size⟩
  let transactionPreimages := expectedBytes bytes expectedTransactionSpans
  let headerPreimage := bytes.extract expectedHeaderSpan.1 expectedHeaderSpan.2
  let digests : Digests := {
    rawSha256 := fun candidate => if candidate == bytes then expectedBlock.rawSha256 else Hash32.zero
    headerId := fun candidate => if candidate == headerPreimage then expectedBlock.hash else Hash32.zero
    transactionId := transactionHash transactionPreimages expectedBlock.transactions
  }
  let (actual, view) ← decodeExact digests cursor |>.mapError fun error => s!"block projection: {reprStr error}"
  let shape ← request.getObjVal? "parameterization"
  let n ← shape.getObjValAs? Nat "n"
  let k ← shape.getObjValAs? Nat "k"
  let length ← shape.getObjValAs? Nat "solutionBytes"
  letI : Decidable (Zcash.Header.Wire.ExpectedSolutionLength n k view.header.solution.length) := by
    unfold Zcash.Header.Wire.ExpectedSolutionLength
    infer_instance
  unless view.header.solution.length == length &&
      decide (Zcash.Header.Wire.ExpectedSolutionLength n k view.header.solution.length) do
    throw "decoded solution length disagrees with the selected Equihash parameter shape"
  unless actual == expectedBlock do throw "Lean-derived block differs from independent fields"
  unless (← headerAgrees (headerJson actual view.header) expectedHeader) do
    throw "Lean header fields or exact nonce/solution bytes differ from independent fields"
  unless (← headerAgrees nativeHeader expectedHeader) do throw "native header fields differ from independent fields"
  match check digests cursor nativeBlock with
  | .ok checked => unless checked == expectedBlock do throw "native check did not return the Lean-derived record"
  | .error error => throw s!"pinned native projection was refused: {reprStr error}"
  unless view.span.start == expectedBlockSpan.1 && view.span.stop == expectedBlockSpan.2 &&
      view.header.span.start == expectedHeaderSpan.1 && view.header.span.stop == expectedHeaderSpan.2 &&
      view.countSpan.start == expectedCountSpan.1 && view.countSpan.stop == expectedCountSpan.2 &&
      toJson (spansOfTransactions view.transactions) == toJson (expectedTransactionSpans.map fun (start, stop) => [start, stop]) &&
      toJson (inputSpans view.transactions) == expectedInputSpans &&
      toJson (outputSpans view.transactions) == expectedOutputSpans do
    throw "Lean-derived source extents differ from independent expected spans"
  let mismatches ← (← request.getObjVal? "mismatches").getArr?
  let refused ← mismatches.toList.mapM (checkMismatch digests cursor (headerJson actual view.header))
  let originalBlock := originalBlockBytes view
  let originalHeader := originalHeaderBytes view.header
  let originalTransactions := view.transactions.map fun transaction => transaction.span.extract transaction.cursor.bytes
  unless originalBlock == bytes && originalHeader == bytes.extract view.header.span.start view.header.span.stop &&
      originalTransactions == transactionPreimages do
    throw "derived digest preimages differ from exact source spans"
  pure (Json.mkObj [
    ("rawSize", toJson actual.rawSize), ("headerSpan", toJson [view.header.span.start, view.header.span.stop]),
    ("countSpan", toJson [view.countSpan.start, view.countSpan.stop]),
    ("transactionSpans", toJson (spansOfTransactions view.transactions)),
    ("inputSpans", toJson (inputSpans view.transactions)), ("outputSpans", toJson (outputSpans view.transactions)),
    ("preimages", Json.mkObj [("block", toJson (hexOfBytes originalBlock)),
      ("header", toJson (hexOfBytes originalHeader)),
      ("transactions", toJson (originalTransactions.map hexOfBytes))]),
    ("nativeAgreed", toJson true), ("nativeMismatchesRefused", toJson refused)])

def run (args : List String) : IO UInt32 := do
  match args with
  | [raw, request] =>
    let bytes ← IO.FS.readBinFile raw
    let text ← IO.FS.readFile request
    match Json.parse text >>= compare bytes with
    | .ok receipt => IO.println receipt.compress; return 0
    | .error message => IO.eprintln message; return 1
  | _ => IO.eprintln "historical_v1_block_projection_probe FRAME EXPECTATIONS"; return 2

end Tests.WireV1BlockNative

public def main := Tests.WireV1BlockNative.run
