module

import Tests.WireV1Cases
import Zcash.Validation.Historical.V1ProjectionExec
meta import Tests.WireV1Cases
meta import Zcash.Validation.Historical.V1ProjectionExec

namespace Tests.WireV1Native

open Lean Zcash.Types
open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction
open Zcash.Validation.Historical
open Zcash.Validation.Historical.V1Projection
open Zcash.Runtime.Historical.Protocol (decodeTransactionProjection)
open Tests.WireV1Cases (inputSpans outputSpans)

private def transaction (entry : Json) : Except String Transaction :=
  (decodeTransactionProjection entry).mapError fun
    | .malformed why => s!"projection DTO: {why}"

private def compareProjection (bytes : ByteArray) (request : Json) : Except String Json := do
  let start ← request.getObjValAs? Nat "start"
  let stop ← request.getObjValAs? Nat "stop"
  let preimage := bytes.extract start stop
  let digestText ← request.getObjValAs? String "txid"
  let some expectedHash := Hash32.ofDisplayHex digestText | throw "bad fixture txid"
  if expectedHash == Hash32.zero then throw "fixture txid would not distinguish a wrong preimage"
  let digest (candidate : ByteArray) := if candidate == preimage then expectedHash else Hash32.zero
  let cursor : Cursor := ⟨bytes, start, stop⟩
  let expected ← transaction (← request.getObjVal? "expected")
  let native ← transaction (← request.getObjVal? "native")
  let (actual, view) ← (decode digest cursor).mapError reprStr
  unless actual == expected do throw "decoded transaction differs from independent field expectations"
  unless view.span.start == start && view.span.stop == stop &&
      V1.encode view.materialize == some preimage do throw "transaction span or consumed bytes differ"
  unless toJson (inputSpans view) == (← request.getObjVal? "inputSpans") &&
      toJson (outputSpans view) == (← request.getObjVal? "outputSpans") do throw "opaque script spans differ"
  match check digest cursor native with
  | .ok checked => unless checked == expected do throw "checked transaction is not the decoded one"
  | .error error => throw s!"pinned native projection was refused: {reprStr error}"
  let mismatches ← (← request.getObjVal? "mismatches").getArr?
  let refused ← mismatches.mapM fun item => do
    let label ← item.getObjValAs? String "field"
    let wrong ← transaction (← item.getObjVal? "projection")
    match check digest cursor wrong with
    | .error .nativeMismatch => pure label
    | _ => throw s!"{label}: expected native field mismatch after exact parsing"
  let monetaryRefusals := actual.outputs.map fun output =>
    (Zcash.Accounting.checkedAmount false output.value).isNone
  unless toJson monetaryRefusals == (← request.getObjVal? "monetaryRefusals") do
    throw "raw signed values did not reach the separately checked amount rule"
  return Json.mkObj [("txid", toJson (Hash32.displayHex actual.hash)), ("rawSize", toJson actual.rawSize),
    ("inputSpans", toJson (inputSpans view)), ("outputSpans", toJson (outputSpans view)),
    ("nativeAgreed", toJson true), ("reencodedOriginal", toJson true), ("nativeMismatchesRefused", toJson refused),
    ("monetaryRefusals", toJson monetaryRefusals)]

def run (args : List String) : IO UInt32 := do
  match args with
  | [raw, request] =>
    let bytes ← IO.FS.readBinFile raw
    let text ← IO.FS.readFile request
    match Json.parse text >>= compareProjection bytes with
    | .ok receipt => IO.println receipt.compress; return 0
    | .error message => IO.eprintln message; return 1
  | _ => IO.eprintln "historical_v1_projection_probe FRAME EXPECTATIONS"; return 2

end Tests.WireV1Native

public def main := Tests.WireV1Native.run
