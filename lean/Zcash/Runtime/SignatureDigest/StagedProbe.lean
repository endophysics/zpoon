module

public import Zcash.Transaction.Digest.V5.Staged
public import Zcash.Transaction.SignatureDigest.V5.Spec
public import Zcash.Runtime.SignatureDigest.Blake2b

public section

namespace Zcash.Runtime.SignatureDigest.StagedProbe

open Lean
open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)
open Zcash.Runtime.SignatureDigest (exchange stageName TransportError)
open Zcash.Transaction.Digest.V5

abbrev Failure := String × String

/-- JSONL admission limits are operational, not transaction rules. -/
structure Admission where
  requestLineBytes : Nat
  sourceHexBytes : Nat
  previousOutputs : Nat
  scriptBytes : Nat
  contextScriptBytes : Nat

def productionAdmission : Admission := {
  requestLineBytes := 16 * 1024 * 1024,
  sourceHexBytes := 4_000_000,
  previousOutputs := 48_780,
  scriptBytes := 2_000_000,
  contextScriptBytes := 4_000_000
}

/-- Small limits exercise the same incremental reader without large inputs. -/
def controlAdmission : Admission := {
  requestLineBytes := 65_536,
  sourceHexBytes := 16_000,
  previousOutputs := 4,
  scriptBytes := 8_000,
  contextScriptBytes := 16_000
}

def protocol (value : Except String α) : Except Failure α :=
  value.mapError fun _ => ("protocol", "malformed-request")

def field (object : Json) (name : String) : Except Failure Json :=
  protocol (object.getObjVal? name)

def nat (object : Json) (name : String) : Except Failure Nat := do
  protocol (← field object name).getNat?

def text (object : Json) (name : String) : Except Failure String := do
  protocol (← field object name).getStr?

def isNull : Json → Bool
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

def parseSigning (admission : Admission) (json : Json) :
    Except Failure Zcash.Transaction.SignatureDigest.V5.Context := do
  let ordinal ← field json "inputIndex"
  let mode ← field json "hashType"
  let target : Zcash.Transaction.SignatureDigest.V5.Target ← match ← text json "target" with
    | "shielded" =>
      if isNull ordinal && isNull mode then pure .shielded else throw ("context", "signing-context")
    | "transparent" => do
      let index ← ordinal.getNat?.mapError fun _ => ("context", "input-index")
      let hashType ← mode.getInt?.mapError fun _ => ("context", "hash-type")
      pure (.transparent index hashType)
    | _ => throw ("context", "signing-context")
  let previous ← protocol (← field json "previousOutputs").getArr?
  return ⟨target, ← parsePreviousOutputs admission previous⟩

def source (admission : Admission) (json : Json) : Except Failure Cursor := do
  let supplied ← text json "sourceHex"
  if admission.sourceHexBytes < supplied.utf8ByteSize then throw ("resource", "source-length")
  let bytes ← decodeHex (toJson supplied) |>.mapError fun _ => ("protocol", "source-hex")
  let start ← nat json "start"
  let limit ← nat json "limit"
  if start ≤ limit && limit ≤ bytes.size then pure ⟨bytes, start, limit⟩
  else throw ("wire", "source-range")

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

def refused (request : Json) (failure : Failure) (layers : List Json := []) : Json :=
  response request "refused" layers [("kind", toJson failure.1), ("code", toJson failure.2)]

/-- Each plan is constructed in Lean before entering this I/O boundary. The
recorded layers include the first rejected reply, even on transport failure. -/
def observe (backend : String) (limit : Nat) (request : Json) (scope : Staged.Scope)
    (node : Node) (bytes : ByteArray) (span : Span) (classification : String) : IO Json := do
  let trace ← IO.mkRef ([] : List Json)
  let computed ← (Staged.runM (exchange backend trace) scope node limit).run
  let layers := (← trace.get).reverse
  match computed with
  | .error failure => pure (refused request (transportFailure failure) layers)
  | .ok (.error failure) => pure (refused request (scheduleFailure failure) layers)
  | .ok (.ok digest) =>
      pure (response request "ok" layers [
        ("classification", toJson classification),
        ("source", Json.mkObj [("start", toJson span.start), ("stop", toJson span.stop),
          ("wireHex", toJson (encodeHex (span.extract bytes)))]),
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

/-- Framing and resource checks stay identical between the version-specific
observers. Each must still select its own source and construct its own tree. -/
def serve (admission : Admission) (evaluate : Json → IO Json) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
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
        | .ok request => evaluate request
      writeJson output result

end Zcash.Runtime.SignatureDigest.StagedProbe
