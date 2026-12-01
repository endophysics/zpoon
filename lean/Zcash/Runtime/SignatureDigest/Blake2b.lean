import Lean.Data.Json
import Zcash.Primitives.Blake2b256.Batch.Exec
import Zcash.Runtime.LegacyIdentity.Sha256

namespace Zcash.Runtime.SignatureDigest

open Lean
open Zcash.Primitives.Blake2b256.Batch

/-- The worker JSON spelling is deliberately separate from the semantic stage
constructor and is checked canonically on input. -/
def stageName : Stage → String
  | .prevouts => "prevouts"
  | .sequence => "sequence"
  | .outputs => "outputs"
  | .joinSplits => "joinSplits"
  | .saplingSpends => "saplingSpends"
  | .saplingOutputs => "saplingOutputs"
  | .final => "final"
  | .primitive => "primitive"

def parseStage (name : String) : Except String Stage := do
  let stage : Stage ← match name with
    | "prevouts" => pure .prevouts
    | "sequence" => pure .sequence
    | "outputs" => pure .outputs
    | "joinSplits" => pure .joinSplits
    | "saplingSpends" => pure .saplingSpends
    | "saplingOutputs" => pure .saplingOutputs
    | "final" => pure .final
    | "primitive" => pure .primitive
    | _ => throw "unknown BLAKE2b stage"
  if stageName stage = name then pure stage else throw "noncanonical BLAKE2b stage"

private def requestJson (request : Request) : Json := Json.mkObj [
  ("job", toJson request.job), ("occurrence", toJson request.occurrence),
  ("stage", toJson (stageName request.stage)), ("index", toJson request.index),
  ("personalization", toJson (Zcash.Runtime.LegacyIdentity.encodeHex request.personalization.val)),
  ("input", toJson (Zcash.Runtime.LegacyIdentity.encodeHex request.input))]

private def decodePersonalization (json : Json) :
    Except String Zcash.Primitives.Blake2b256.Personalization := do
  let bytes ← Zcash.Runtime.LegacyIdentity.decodeHex json
  if width : bytes.size = 16 then
    pure (⟨bytes, width⟩ : Zcash.Primitives.Blake2b256.Personalization)
  else
    throw "expected a 16-byte personalization"

private def parseReply (value : Json) : Except String Reply := do
  let job ← (← value.getObjVal? "job").getNat?
  let occurrence ← (← value.getObjVal? "occurrence").getNat?
  let stage ← parseStage (← (← value.getObjVal? "stage").getStr?)
  let index ← (← value.getObjVal? "index").getNat?
  let personalization ← decodePersonalization (← value.getObjVal? "personalization")
  let input ← Zcash.Runtime.LegacyIdentity.decodeHex (← value.getObjVal? "input")
  let digest ← Zcash.Runtime.LegacyIdentity.decodeHex (← value.getObjVal? "digest")
  pure ⟨⟨job, occurrence, stage, index, personalization, input⟩, digest⟩

inductive TransportError where
  | processFailure
  | malformedReply
  | transportLimit
  | requestLimit

abbrev Transport := ExceptT TransportError IO

private def requestInRange (request : Request) : Bool :=
  request.job < 2 ^ 64 && request.occurrence < 2 ^ 64 && request.index < 2 ^ 64

/-- One physical call records the exact request and returned JSON before any
reply validation. Process and representation failures never become a digest. -/
def exchange (backend : String) (trace : IO.Ref (List Json))
    (requests : List Request) : Transport (List Reply) := do
  if requests.isEmpty then return []
  if !(requests.all requestInRange) then throw .requestLimit
  let request := toJson (requests.map requestJson)
  let encoded := request.compress
  if encoded.utf8ByteSize > 64 * 1024 * 1024 then throw .transportLimit
  let processed ← (try
    (do return some (← IO.Process.output { cmd := backend } (some encoded)))
    catch _ => pure none : IO (Option IO.Process.Output))
  let some output := processed | throw .processFailure
  let response := Json.parse output.stdout
  trace.modify (Json.mkObj [
    ("requests", request), ("replies", response.toOption.getD (.str output.stdout))] :: ·)
  if output.exitCode != 0 then throw .processFailure
  match response >>= Json.getArr? >>= (·.mapM parseReply) with
  | .ok replies => pure replies.toList
  | .error _ => throw .malformedReply

end Zcash.Runtime.SignatureDigest
