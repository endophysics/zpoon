module

public import Zcash.Transaction.V1.Exec
public import Zcash.Runtime.Historical.Protocol
public import Zcash.Transaction.Transparent.Wire.Spec

public section

namespace Tests.WireV1Cases

open Lean Zcash.Types
open Zcash.Encoding.Fields (Cursor DecodeError Span)
open Zcash.Transaction
open Zcash.Runtime.Historical.Protocol (hexOfBytes)

private def bytes (json : Json) : Except String ByteArray := do
  let data ← (← json.getArr?).mapM fun item => do
    let value ← item.getNat?
    if value ≤ 255 then pure (UInt8.ofNat value) else throw "byte exceeds 255"
  return ⟨data⟩

def inputSpans (view : V1.View) : List (List Nat) :=
  view.inputs.map fun input => [input.scriptSig.start, input.scriptSig.stop]

def outputSpans (view : V1.View) : List (List Nat) :=
  view.outputs.map fun output => [output.scriptPubKey.start, output.scriptPubKey.stop]

private def inputJson (input : Transparent.Wire.Input) : Json :=
  Json.mkObj [("prevHash", toJson (Hash32.displayHex input.previousOutput.hash)),
    ("index", toJson input.previousOutput.index.toNat), ("sequence", toJson input.sequence.toNat),
    ("scriptSig", toJson (hexOfBytes input.scriptSig))]

private def outputJson (output : Transparent.Wire.Output) : Json :=
  Json.mkObj [("value", toJson output.value), ("scriptPubKey", toJson (hexOfBytes output.scriptPubKey))]

private def reasonName : DecodeError → String
  | .invalidCursor => "invalid-cursor"
  | .truncated => "truncated"
  | .nonCanonical => "noncanonical"
  | .outOfRange => "out-of-range"
  | .trailingBytes => "trailing-bytes"
  | .resourceRefused => "operational-budget"

private def rejected (reason : String) : Json :=
  Json.mkObj [("outcome", "rejected"), ("reason", reason)]

private def observe : Except V1.Error V1.View → Except String Json
  | .error (.unsupportedVersion word) =>
    pure (Json.mkObj [("outcome", "unsupported"), ("versionWord", toJson word.original.toNat)])
  | .error .resourceRefused =>
    pure (Json.mkObj [("outcome", "resource-refused"), ("reason", "operational-budget")])
  | .error (.malformed error) => pure (rejected (reasonName error))
  | .ok view => do
    let value := view.materialize
    let original := view.span.extract view.bytes
    unless V1.encode value == some original do throw "encoded fields did not reproduce the consumed bytes"
    pure (Json.mkObj [("outcome", "accepted"), ("versionWord", toJson view.version.original.toNat),
      ("lockTime", toJson view.lockTime.toNat), ("start", toJson view.span.start), ("stop", toJson view.span.stop),
      ("inputs", toJson (value.inputs.map inputJson)), ("outputs", toJson (value.outputs.map outputJson)),
      ("inputSpans", toJson (inputSpans view)), ("outputSpans", toJson (outputSpans view)),
      ("original", toJson (hexOfBytes original))])

def run (input : Json) : Except String (Json × Json) := do
  let raw ← bytes (← input.getObjVal? "bytes")
  let start ← input.getObjValAs? Nat "start"
  let limit ← input.getObjValAs? Nat "limit"
  let framing ← input.getObjValAs? String "framing"
  let inputs ← input.getObjValAs? Nat "inputBudget"
  let outputs ← input.getObjValAs? Nat "outputBudget"
  let cursor : Cursor := ⟨raw, start, limit⟩
  let budget : V1.Budget := ⟨inputs, outputs⟩
  let observed ← match framing with
    | "exact" => observe (V1.decodeExactWithBudget budget cursor)
    | "prefix" => observe ((V1.decodePrefixWithBudget budget cursor).map Prod.fst)
    | _ => throw "expected exact or prefix framing"
  let decoded := Json.mkObj [("bytes", toJson (raw.data.map UInt8.toNat)), ("start", toJson start),
    ("limit", toJson limit), ("framing", toJson framing),
    ("inputBudget", toJson inputs), ("outputBudget", toJson outputs)]
  return (decoded, observed)

end Tests.WireV1Cases
