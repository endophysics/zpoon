module

public import Lean.Data.Json
public import Zcash.Primitives.Blake2b256.Batch.Exec
public import Zcash.Runtime.LegacyIdentity.Sha256
public import Zcash.Runtime.Historical.CompactJson

public section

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
  | .v5Header => "v5Header"
  | .v5Prevouts => "v5Prevouts"
  | .v5Sequence => "v5Sequence"
  | .v5Outputs => "v5Outputs"
  | .v5Transparent => "v5Transparent"
  | .v5SaplingSpendCompact => "v5SaplingSpendCompact"
  | .v5SaplingSpendNoncompact => "v5SaplingSpendNoncompact"
  | .v5SaplingSpends => "v5SaplingSpends"
  | .v5SaplingOutputCompact => "v5SaplingOutputCompact"
  | .v5SaplingOutputMemos => "v5SaplingOutputMemos"
  | .v5SaplingOutputNoncompact => "v5SaplingOutputNoncompact"
  | .v5SaplingOutputs => "v5SaplingOutputs"
  | .v5Sapling => "v5Sapling"
  | .v5OrchardCompact => "v5OrchardCompact"
  | .v5OrchardMemos => "v5OrchardMemos"
  | .v5OrchardNoncompact => "v5OrchardNoncompact"
  | .v5Orchard => "v5Orchard"
  | .v5TxId => "v5TxId"
  | .v5AuthTransparent => "v5AuthTransparent"
  | .v5AuthSapling => "v5AuthSapling"
  | .v5AuthOrchard => "v5AuthOrchard"
  | .v5Auth => "v5Auth"
  | .v5Amounts => "v5Amounts"
  | .v5ScriptPubKeys => "v5ScriptPubKeys"
  | .v5SelectedInput => "v5SelectedInput"
  | .v5TransparentSignature => "v5TransparentSignature"
  | .v5Signature => "v5Signature"
  | .v6SaplingSpendNoncompact => "v6SaplingSpendNoncompact"
  | .v6Orchard => "v6Orchard"
  | .v6IronwoodCompact => "v6IronwoodCompact"
  | .v6IronwoodMemos => "v6IronwoodMemos"
  | .v6IronwoodNoncompact => "v6IronwoodNoncompact"
  | .v6Ironwood => "v6Ironwood"
  | .v6TxId => "v6TxId"
  | .v6AuthSapling => "v6AuthSapling"
  | .v6AuthOrchard => "v6AuthOrchard"
  | .v6AuthIronwood => "v6AuthIronwood"
  | .v6Auth => "v6Auth"
  | .v6Signature => "v6Signature"
  | .blockAuthParent => "blockAuthParent"
  | .blockCommitment => "blockCommitment"
  | .historyCarry => "historyCarry"
  | .historyBag => "historyBag"
  | .historyRoot => "historyRoot"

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
    | "v5Header" => pure .v5Header
    | "v5Prevouts" => pure .v5Prevouts
    | "v5Sequence" => pure .v5Sequence
    | "v5Outputs" => pure .v5Outputs
    | "v5Transparent" => pure .v5Transparent
    | "v5SaplingSpendCompact" => pure .v5SaplingSpendCompact
    | "v5SaplingSpendNoncompact" => pure .v5SaplingSpendNoncompact
    | "v5SaplingSpends" => pure .v5SaplingSpends
    | "v5SaplingOutputCompact" => pure .v5SaplingOutputCompact
    | "v5SaplingOutputMemos" => pure .v5SaplingOutputMemos
    | "v5SaplingOutputNoncompact" => pure .v5SaplingOutputNoncompact
    | "v5SaplingOutputs" => pure .v5SaplingOutputs
    | "v5Sapling" => pure .v5Sapling
    | "v5OrchardCompact" => pure .v5OrchardCompact
    | "v5OrchardMemos" => pure .v5OrchardMemos
    | "v5OrchardNoncompact" => pure .v5OrchardNoncompact
    | "v5Orchard" => pure .v5Orchard
    | "v5TxId" => pure .v5TxId
    | "v5AuthTransparent" => pure .v5AuthTransparent
    | "v5AuthSapling" => pure .v5AuthSapling
    | "v5AuthOrchard" => pure .v5AuthOrchard
    | "v5Auth" => pure .v5Auth
    | "v5Amounts" => pure .v5Amounts
    | "v5ScriptPubKeys" => pure .v5ScriptPubKeys
    | "v5SelectedInput" => pure .v5SelectedInput
    | "v5TransparentSignature" => pure .v5TransparentSignature
    | "v5Signature" => pure .v5Signature
    | "v6SaplingSpendNoncompact" => pure .v6SaplingSpendNoncompact
    | "v6Orchard" => pure .v6Orchard
    | "v6IronwoodCompact" => pure .v6IronwoodCompact
    | "v6IronwoodMemos" => pure .v6IronwoodMemos
    | "v6IronwoodNoncompact" => pure .v6IronwoodNoncompact
    | "v6Ironwood" => pure .v6Ironwood
    | "v6TxId" => pure .v6TxId
    | "v6AuthSapling" => pure .v6AuthSapling
    | "v6AuthOrchard" => pure .v6AuthOrchard
    | "v6AuthIronwood" => pure .v6AuthIronwood
    | "v6Auth" => pure .v6Auth
    | "v6Signature" => pure .v6Signature
    | "blockAuthParent" => pure .blockAuthParent
    | "blockCommitment" => pure .blockCommitment
    | "historyCarry" => pure .historyCarry
    | "historyBag" => pure .historyBag
    | "historyRoot" => pure .historyRoot
    | _ => throw "unknown BLAKE2b stage"
  if stageName stage = name then pure stage else throw "noncanonical BLAKE2b stage"

def requestJson (request : Request) : Json :=
  let base := [
    ("job", toJson request.job), ("occurrence", toJson request.occurrence),
    ("stage", toJson (stageName request.stage)), ("index", toJson request.index),
    ("personalization", toJson (Zcash.Runtime.LegacyIdentity.encodeHex request.personalization.val)),
    ("input", toJson (Zcash.Runtime.LegacyIdentity.encodeHex request.input))]
  let base := match request.signingRequest with
    | none => base
    | some ordinal => ("request", toJson ordinal) :: base
  Json.mkObj (match request.version with
    | none => base
    | some version => ("version", toJson version) :: base)

private def decodePersonalization (json : Json) :
    Except String Zcash.Primitives.Blake2b256.Personalization := do
  let bytes ← Zcash.Runtime.LegacyIdentity.decodeHex json
  if width : bytes.size = 16 then
    pure (⟨bytes, width⟩ : Zcash.Primitives.Blake2b256.Personalization)
  else
    throw "expected a 16-byte personalization"

def parseReply (value : Json) : Except String Reply := do
  let job ← (← value.getObjVal? "job").getNat?
  let occurrence ← (← value.getObjVal? "occurrence").getNat?
  let stage ← parseStage (← (← value.getObjVal? "stage").getStr?)
  let index ← (← value.getObjVal? "index").getNat?
  let personalization ← decodePersonalization (← value.getObjVal? "personalization")
  let input ← Zcash.Runtime.LegacyIdentity.decodeHex (← value.getObjVal? "input")
  let digest ← Zcash.Runtime.LegacyIdentity.decodeHex (← value.getObjVal? "digest")
  let signingRequest ← match value.getObjVal? "request" with
    | .error _ => pure none
    | .ok ordinal => some <$> ordinal.getNat?
  let version ← match value.getObjVal? "version" with
    | .error _ => pure none
    | .ok encoded => some <$> encoded.getNat?
  pure ⟨⟨job, occurrence, stage, index, personalization, input, signingRequest, version⟩, digest⟩

inductive TransportError where
  | processFailure
  | malformedReply
  | transportLimit
  | requestLimit

abbrev Transport := ExceptT TransportError IO

@[expose] section

/-- The legacy stages admitted by the one-shot primitive for ZIP 243. -/
def v4Stage : Stage → Bool
  | .prevouts | .sequence | .outputs | .joinSplits | .saplingSpends | .saplingOutputs | .final => true
  | _ => false

/-- The one-shot ABI, not the incremental script backend's version domain. -/
def versionInScope (request : Request) : Bool :=
  match request.version, request.signingRequest with
  | none, _ | some 6, _ => true
  | some 4, some 3 => v4Stage request.stage
  | _, _ => false

def requestInRange (request : Request) : Bool :=
  request.job < 2 ^ 64 && request.occurrence < 2 ^ 64 && request.index < 2 ^ 64 &&
    (match request.signingRequest with | none => true | some ordinal => decide (ordinal < 2 ^ 64)) &&
    versionInScope request

def batchJson (requests : List Request) : Json := toJson (requests.map requestJson)

/-- The request grammar is an array of flat objects. Use the bounded-depth
compact renderer so the size of the actual native bytes can be proved. -/
def encodeBatch (request : Json) : String := Historical.CompactJson.core 3 request

def maxBatchBytes : Nat := 64 * 1024 * 1024

/-- The Lean envelope guards and the one-shot worker's per-message limit.
Personalization width is supplied by the request type. -/
def OrdinaryFits (requests : List Request) : Prop :=
  requests.all requestInRange = true ∧
  (∀ r ∈ requests, r.input.size ≤ maxInputBytes) ∧
  (encodeBatch (batchJson requests)).utf8ByteSize ≤ maxBatchBytes

/-- The selected local actor preserves the native coordinate and framing
domain even though it doesn't write this request to a pipe. -/
def envelope (requests : List Request) : Transport (Json × String) := do
  if !(requests.all requestInRange) then throw .requestLimit
  let request := batchJson requests
  let encoded := encodeBatch request
  if encoded.utf8ByteSize > maxBatchBytes then throw .transportLimit
  return (request, encoded)

def replyJson (reply : Reply) : Json :=
  (requestJson reply.request).setObjVal! "digest"
    (toJson (Zcash.Runtime.LegacyIdentity.encodeHex reply.digest))

def audit (trace : IO.Ref (List Json)) (request : Json) (stdout : String)
    (response : Except String Json) : IO Unit :=
  trace.modify (Json.mkObj [
    ("requests", request), ("replies", response.toOption.getD (.str stdout))] :: ·)

def parseReplies (response : Except String Json) : Except String (List Reply) :=
  (response >>= Json.getArr? >>= (·.mapM parseReply)).map Array.toList

/-- One physical call records the exact request and returned JSON before any
reply validation. Process and representation failures never become a digest. -/
def exchange (backend : String) (trace : IO.Ref (List Json))
    (requests : List Request) : Transport (List Reply) := do
  if requests.isEmpty then return []
  let (request, encoded) ← envelope requests
  let processed ← (try
    (do return some (← IO.Process.output { cmd := backend } (some encoded)))
    catch _ => pure none : IO (Option IO.Process.Output))
  let some output := processed | throw .processFailure
  let response := Json.parse output.stdout
  audit trace request output.stdout response
  if output.exitCode != 0 then throw .processFailure
  match parseReplies response with
  | .ok replies => pure replies
  | .error _ => throw .malformedReply

end

end Zcash.Runtime.SignatureDigest
