module

public import Lean.Data.Json
public import Zcash.Primitives.Sha256.Batch.Exec
import Zcash.Runtime.Historical.CompactJson

public section

namespace Zcash.Runtime.LegacyIdentity

open Lean
open Zcash.Primitives.Sha256.Batch

private def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)

def encodeHex (bytes : ByteArray) : String := Id.run do
  let mut text := ""
  for byte in bytes do
    text := (text.push (hexDigit (byte.toNat / 16))).push (hexDigit (byte.toNat % 16))
  pure text

private def nibble (digit : UInt8) : Except String Nat :=
  let value := digit.toNat
  if 48 ≤ value && value ≤ 57 then .ok (value - 48)
  else if 97 ≤ value && value ≤ 102 then .ok (value - 87)
  else .error "expected lowercase hex"

def decodeHex (json : Json) : Except String ByteArray := do
  let text ← json.getStr?
  let bytes := text.toUTF8
  if bytes.size % 2 != 0 then throw "odd hex length"
  let mut out := ByteArray.emptyWithCapacity (bytes.size / 2)
  for i in [:bytes.size / 2] do
    let high ← nibble bytes[2 * i]!
    let low ← nibble bytes[2 * i + 1]!
    out := out.push (UInt8.ofNat (high * 16 + low))
  pure out

private def stageName : Stage → String
  | .primitive => "primitive"
  | .blockFingerprint => "blockFingerprint"
  | .first .transactions => "transactions:first"
  | .second .transactions => "transactions:second"
  | .first .blockHeader => "blockHeader:first"
  | .second .blockHeader => "blockHeader:second"
  | .first (.merkle level) => s!"merkle:{level}:first"
  | .second (.merkle level) => s!"merkle:{level}:second"

private def parseStage (name : String) : Except String Stage := do
  let stage : Stage ← match name.splitOn ":" with
    | ["primitive"] => pure .primitive
    | ["blockFingerprint"] => pure .blockFingerprint
    | ["transactions", "first"] => pure (.first .transactions)
    | ["transactions", "second"] => pure (.second .transactions)
    | ["blockHeader", "first"] => pure (.first .blockHeader)
    | ["blockHeader", "second"] => pure (.second .blockHeader)
    | ["merkle", level, "first"] =>
        let some level := level.toNat? | throw "invalid Merkle level"
        pure (.first (.merkle level))
    | ["merkle", level, "second"] =>
        let some level := level.toNat? | throw "invalid Merkle level"
        pure (.second (.merkle level))
    | _ => throw "unknown SHA stage"
  if stageName stage = name then pure stage else throw "noncanonical SHA stage"

private def requestJson (request : Request) : Json := Json.mkObj [
  ("job", toJson request.job), ("stage", toJson (stageName request.stage)),
  ("index", toJson request.index), ("input", toJson (encodeHex request.input))]

private def parseReply (value : Json) : Except String Reply := do
  let job ← (← value.getObjVal? "job").getNat?
  let stage ← parseStage (← (← value.getObjVal? "stage").getStr?)
  let index ← (← value.getObjVal? "index").getNat?
  let input ← decodeHex (← value.getObjVal? "input")
  let digest ← decodeHex (← value.getObjVal? "digest")
  pure ⟨⟨job, stage, index, input⟩, digest⟩

inductive TransportError where
  | processFailure
  | malformedReply
  | transportLimit

abbrev Transport := ExceptT TransportError IO

def batchJson (requests : List Request) : Json := toJson (requests.map requestJson)

/-- The compact SHA batch schema has an array, flat objects, and scalar fields. -/
def encodeBatch (request : Json) : String := Historical.CompactJson.core 3 request

/-- Preserve the byte limit even when the selected transport is in-process. -/
def envelope (requests : List Request) : Transport (Json × String) := do
  let request := batchJson requests
  let encoded := encodeBatch request
  if encoded.utf8ByteSize > 64 * 1024 * 1024 then throw .transportLimit
  return (request, encoded)

def replyJson (reply : Reply) : Json :=
  (requestJson reply.request).setObjVal! "digest" (toJson (encodeHex reply.digest))

/-- One physical call for each nonempty logical batch. Record both payloads
before interpreting the response. A process or representation failure is not
reported as a mismatch with the block commitment. -/
def exchange (backend : String) (trace : IO.Ref (List Json))
    (requests : List Request) : Transport (List Reply) := do
  if requests.isEmpty then return []
  let (request, encoded) ← envelope requests
  let processed ← (try
    (do return some (← IO.Process.output { cmd := backend } (some encoded)))
    catch _ => pure none : IO (Option IO.Process.Output))
  let some output := processed | throw .processFailure
  let response := Json.parse output.stdout
  trace.modify (Json.mkObj [("requests", request),
    ("replies", response.toOption.getD (.str output.stdout))] :: ·)
  if output.exitCode != 0 then throw .processFailure
  match response >>= Json.getArr? >>= (·.mapM parseReply) with
  | .ok replies => pure replies.toList
  | .error _ => throw .malformedReply

end Zcash.Runtime.LegacyIdentity
