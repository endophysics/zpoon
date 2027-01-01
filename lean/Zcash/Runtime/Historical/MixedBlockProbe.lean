module

public import Zcash.Runtime.Historical.Frames
public import Zcash.Runtime.Historical.History
public import Zcash.Runtime.Historical.NoteTree
public import Zcash.Runtime.Historical.SaplingTree
public import Zcash.Runtime.Historical.SaplingTreePureReplay
public import Zcash.Runtime.Historical.ScriptProbe
public import Zcash.Runtime.Historical.Protocol
import all Zcash.Runtime.Historical.Protocol
public import Zcash.Runtime.Historical.JoinSplitSignatures
public import Zcash.Runtime.Historical.JoinSplitProofs
import Zcash.Runtime.Historical.StateOperations
public import Zcash.Runtime.Historical.HashBackend
import Zcash.Runtime.Historical.ExecutionConfig
public import Zcash.Runtime.SignatureDigest.Blake2b
public import Zcash.Validation.Historical.ConcreteRecovery
import Zcash.Validation.Historical.ConcreteEquihash
import Zcash.Validation.Historical.ConcretePedersen
import Zcash.Validation.Historical.SinsemillaExchange

public section

namespace Zcash.Runtime.Historical.MixedBlockProbe

open Lean Zcash.Types Zcash.Encoding.Fields Zcash.Validation.Historical
open Zcash.Commitments.Historical
open Zcash.Pools.Orchard.NoteTree

private abbrev Failure := String × String

private structure Refusal where
  failure : Failure
  ordinal : Option Nat := none
  detail : Option Json := none
  fromCompletion : Bool := false

private abbrev Transport := ExceptT Refusal IO

private def liftResult (result : Except Failure α) : Transport α :=
  ExceptT.mk <| pure <| result.mapError (fun failure => { failure })

private def liftRefusal (result : Except Refusal α) : Transport α :=
  ExceptT.mk <| pure result

private def plain (failure : Failure) : Refusal := { failure }

private def attributed (ordinal : Nat) (failure : Failure) : Refusal :=
  { failure, ordinal := some ordinal }

-- The backing buffer may contain data outside the bounded block cursor.
private def maxBackingBytes : Nat := 2_100_000
private def maxLineBytes : Nat := maxBackingBytes * 2 + 4096

private structure Request where
  id : String
  job : Nat
  cursor : Cursor
  parentRoot : Option Hash32

private def member (json : Json) (name : String) : Except Failure Json :=
  (json.getObjVal? name).mapError fun _ => ("protocol", "request-fields")

private def hashField (json : Json) : Except Failure (Option Hash32) := do
  if json == .null then return none
  let invalid := ("protocol", "parent-history-root")
  let value ← json.getStr?.mapError fun _ => invalid
  if value.length != 64 || !value.toList.all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) then
    throw invalid
  let some root := Hash32.ofDisplayHex value | throw invalid
  return some root

private def decode (json : Json) : Except Failure Request := do
  let keys := ["id", "job", "sourceHex", "start", "limit", "parentHistoryRoot"]
  let object ← json.getObj?.mapError fun _ => ("protocol", "request-fields")
  if !object.foldl (init := true) (fun ok key _ => ok && keys.contains key) then
    throw ("protocol", "request-fields")
  let id ← (← member json "id").getStr?.mapError fun _ => ("protocol", "id-job")
  let job ← (← member json "job").getNat?.mapError fun _ => ("protocol", "id-job")
  if id.isEmpty || job ≥ 2 ^ 64 then throw ("protocol", "id-job")
  let source ← member json "sourceHex"
  let text ← source.getStr?.mapError fun _ => ("protocol", "source-hex")
  if text.utf8ByteSize > 2 * maxBackingBytes then throw ("resource", "backing-limit")
  let bytes ← Zcash.Runtime.LegacyIdentity.decodeHex source |>.mapError fun _ => ("protocol", "source-hex")
  let start ← (← member json "start").getNat?.mapError fun _ => ("protocol", "interval")
  let limit ← (← member json "limit").getNat?.mapError fun _ => ("protocol", "interval")
  if start > limit || limit > bytes.size then throw ("protocol", "interval")
  let parentRoot ← hashField (← member json "parentHistoryRoot")
  return ⟨id, job, ⟨bytes, start, limit⟩, parentRoot⟩

private def shaExchange (backend : String) (trace : IO.Ref (List Json)) :
    List Zcash.Primitives.Sha256.Batch.Request → Transport (List Zcash.Primitives.Sha256.Batch.Reply) :=
  HashBackend.shaExchange (fun
    | .processFailure => plain ("provider", "sha-process")
    | .malformedReply => plain ("provider", "sha-reply")
    | .transportLimit => plain ("resource", "sha-transport")) .native backend trace

open Zcash.Primitives.Sha256.Batch in
private def recordSha (trace : IO.Ref (List Json)) (challenge : Option String)
    (request : Json) (expected : List Reply) : Transport Unit := do
  let first :: rest := expected | return
  let replies := match challenge with
    | some "sha-batch-digest" =>
      { first with digest := first.digest.set! 0 (first.digest[0]! ^^^ 1) } :: rest
    | some "sha-batch-echo" =>
      { first with request := { first.request with index := first.request.index + 1 } } :: rest
    | some "sha-batch-extra" => expected ++ [first]
    | _ => expected
  trace.modify (Json.mkObj [("requests", request),
    ("replies", toJson (replies.map Zcash.Runtime.LegacyIdentity.replyJson))] :: ·)
  unless replies = expected do throw (plain ("association", "sha-local-replay"))

private def localBatch (trace : IO.Ref (List Json))
    (batch : List Zcash.Primitives.Blake2b256.Batch.Request) :
    Zcash.Runtime.SignatureDigest.Transport (List Zcash.Primitives.Blake2b256.Batch.Reply) := do
  if batch.isEmpty then return []
  if batch.any (fun r => r.input.size > Zcash.Primitives.Blake2b256.Batch.maxInputBytes) then
    throw .transportLimit
  let (requests, _) ← Zcash.Runtime.SignatureDigest.envelope batch
  let replies := ConcreteBlake.exchange batch
  trace.modify (Json.mkObj [("requests", requests),
    ("replies", toJson (replies.map Zcash.Runtime.SignatureDigest.replyJson))] :: ·)
  return replies

private def exchangeInto (backend : String) (trace : IO.Ref (List Json))
    (batch : List Zcash.Primitives.Blake2b256.Batch.Request) (concrete : Bool := false) :
    Transport (List Zcash.Primitives.Blake2b256.Batch.Reply) :=
  ExceptT.mk do
    let selected := if concrete then localBatch else Zcash.Runtime.SignatureDigest.exchange backend
    match ← (selected trace batch).run with
    | .ok replies => pure (.ok replies)
    | .error .processFailure => pure (.error (plain ("provider", "blake-process")))
    | .error .malformedReply => pure (.error (plain ("provider", "blake-reply")))
    | .error .transportLimit => pure (.error (plain ("resource", "blake-transport")))
    | .error .requestLimit => pure (.error (plain ("resource", "blake-coordinate")))

private def blakeExchange (backend : String) (trace : IO.Ref (List Json))
    (batch : List Zcash.Primitives.Blake2b256.Batch.Request) :
    Transport (List Zcash.Primitives.Blake2b256.Batch.Reply) :=
  ExceptT.mk do
    -- Older completion clients consume the exact commitment trace. Signing
    -- requests are a separate channel, captured by the checked-history actor.
    let sink ← if (batch.head?.bind (·.signingRequest)).isSome then IO.mkRef [] else pure trace
    (exchangeInto backend sink batch).run

private def wireFailure : DecodeError → Failure
  | .truncated => ("source", "truncated")
  | .trailingBytes => ("source", "trailing-bytes")
  | .nonCanonical => ("source", "noncanonical-compact")
  | .outOfRange => ("source", "count-overflow")
  | .invalidCursor => ("source", "interval")
  | .resourceRefused => ("resource", "framing-count")

private def unsupportedFailure : Failure := ("source", "unsupported-version")

private def envelopeFailure : Zcash.Transaction.Envelope.Error → Failure
  | .version error | .group error => wireFailure error
  | .trailingBytes => ("source", "trailing-bytes")

private def v1Failure : Zcash.Transaction.V1.Error → Failure
  | .malformed error => wireFailure error
  | .unsupportedVersion _ => unsupportedFailure
  | .resourceRefused => ("resource", "transaction-count")

private def effectiveV2Failure : Zcash.Transaction.EffectiveV2.Error → Failure
  | .malformed error => wireFailure error
  | .unsupportedVersion _ => unsupportedFailure
  | .resourceRefused => ("resource", "transaction-count")

private def v3Failure : Zcash.Transaction.V3.Error → Failure
  | .envelope error => envelopeFailure error
  | .unsupported _ => unsupportedFailure
  | .malformed error => wireFailure error
  | .resourceRefused => ("resource", "transaction-count")

private def v4Failure : Zcash.Transaction.V4.Error → Failure
  | .envelope error => envelopeFailure error
  | .unsupported _ => unsupportedFailure
  | .malformed error => wireFailure error
  | .resourceRefused => ("resource", "transaction-count")

private def v5Failure : Zcash.Transaction.V5.Error → Failure
  | .envelope error => envelopeFailure error
  | .unsupported _ => unsupportedFailure
  | .malformed error => wireFailure error
  | .resourceRefused => ("resource", "transaction-count")

private def v6Failure : Zcash.Transaction.V6.Error → Failure
  | .envelope error => envelopeFailure error
  | .unsupported _ => unsupportedFailure
  | .malformed error => wireFailure error
  | .resourceRefused => ("resource", "transaction-count")

private def transactionFailure : Zcash.Transaction.Supported.Error → Failure
  | .envelope error => envelopeFailure error
  | .unsupported _ => unsupportedFailure
  | .v1 error => v1Failure error
  | .effectiveV2 error => effectiveV2Failure error
  | .v3 error => v3Failure error
  | .v4 error => v4Failure error
  | .v5 error => v5Failure error
  | .v6 error => v6Failure error
  | .trailingBytes => ("source", "trailing-bytes")

private def v5AdmissionFailure : Zcash.Validation.Historical.V5ComputedProjection.Error → Failure
  | .wire error => v5Failure error
  | .dtoAdmission .outputOrdinalRange => ("resource", "output-ordinal")
  | .dtoAdmission .orchardFlags => ("dto", "orchard-flags")
  | .dtoAdmission .saplingAnchor => ("dto", "sapling-spends-without-anchor")
  | .notV5 => ("source", "unsupported-version")

private def v6AdmissionFailure : V6Projection.GuardError → Failure
  | .outputsBounded => ("resource", "output-ordinal")
  | .saplingAnchor => ("dto", "sapling-spends-without-anchor")
  | .orchardFlags => ("dto", "orchard-flags")
  | .ironwoodFlags => ("dto", "ironwood-flags")

private def projectionFailure : MixedBlockProjection.Error → Refusal
  | .wire (.malformed error) => plain (wireFailure error)
  | .wire .resourceRefused => plain ("resource", "framing-count")
  | .wire (.transaction ordinal error) => attributed ordinal (transactionFailure error)
  | .outputOrdinalRange ordinal => attributed ordinal ("resource", "output-ordinal")
  | .v5Admission ordinal error => attributed ordinal (v5AdmissionFailure error)
  | .v6Admission ordinal error => attributed ordinal (v6AdmissionFailure error)

private def shaFailure : Zcash.Primitives.Sha256.Batch.Error → Failure
  | .inputLimit => ("resource", "sha-message")
  | .wrongCardinality => ("association", "sha-cardinality")
  | .requestMismatch => ("association", "sha-echo")
  | .digestWidth => ("association", "sha-width")

private def blakeFailure : Zcash.Primitives.Blake2b256.Batch.Error → Failure
  | .inputLimit => ("resource", "blake-message")
  | .wrongCardinality => ("association", "blake-cardinality")
  | .requestMismatch => ("association", "blake-echo")
  | .digestWidth => ("association", "blake-width")

private def authFailure : Zcash.Commitments.AuthorizationMerkle.Error → Failure
  | .empty => ("authorization", "empty-leaves")
  | .paddedLimit => ("resource", "padded-count")
  | .batch error => blakeFailure error
  | .levelLimit => ("resource", "authorization-level")

private def commitmentFailure : MixedBlockCommitments.Error → Refusal
  | .projection error => projectionFailure error
  | .empty => plain ("authorization", "empty-leaves")
  | .resource => plain ("resource", "tree-count")
  | .authorization error => plain (authFailure error)

private def stagedFailure : MixedBlockCommitments.Staged.Error → Refusal
  | .projection error => projectionFailure error
  | .commitment error => commitmentFailure error
  | .rawLimit => plain ("resource", "raw-limit")
  | .v5Resource _ => plain ("resource", "v5-digest-message")
  | .v6Resource ordinal => attributed ordinal ("resource", "v6-digest-message")
  | .sha error | .transactionMerkle (.sha error) => plain (shaFailure error)
  | .transactionMerkle .levelLimit => plain ("resource", "transaction-level")
  | .authorization error => plain (authFailure error)
  | .v5 (.batch error) | .v6 (.batch error) => plain (blakeFailure error)
  | .v5 .schedule | .v6 .schedule | .schedule => plain ("operational", "schedule")

private def noteTreeFailure : NoteTreeValidation.Error → Failure
  | .parentEncoding _ _ => ("note-tree", "parent-encoding")
  | .parentCount _ => ("note-tree", "parent-count")
  | .parentRoot _ => ("note-tree", "parent-root")
  | .activationParent _ => ("note-tree", "activation-parent")
  | .commitmentEncoding _ _ _ => ("source", "note-commitment-encoding")
  | .sourceCount _ => ("source", "note-source-count")
  | .capacity _ => ("note-tree", "capacity")
  | .resourceLimit => ("resource", "note-tree-limit")
  | .emptyRoot => ("note-tree", "empty-root")
  | .nativeRefusal _ => ("note-tree", "native-append-refusal")
  | .comparison _ => ("note-tree", "receipt-disagreement")

private def noteTransportFailure : NoteTreeStaged.Error → Failure
  | .requestLimit => ("resource", "note-tree-request")
  | .roundLimit => ("resource", "note-tree-round")
  | .malformedReply => ("provider", "note-tree-reply")
  | .association => ("association", "note-tree-echo")
  | .cardinality => ("association", "note-tree-cardinality")
  | .transportFailure => ("provider", "note-tree-process")
  | .nativeRefusal => ("provider", "note-tree-compression-refusal")

private def saplingTreeFailure : SaplingTreeValidation.Error → Failure
  | .parentEncoding _ => ("sapling-tree", "parent-encoding")
  | .parentCount => ("sapling-tree", "parent-count")
  | .parentRoot => ("sapling-tree", "parent-root")
  | .activationParent => ("sapling-tree", "activation-parent")
  | .commitmentEncoding _ _ => ("source", "sapling-commitment-encoding")
  | .sourceCount => ("source", "sapling-source-count")
  | .capacity => ("sapling-tree", "capacity")
  | .resourceLimit => ("resource", "sapling-tree-limit")
  | .emptyRoot => ("sapling-tree", "empty-root")
  | .nativeRefusal => ("sapling-tree", "native-append-refusal")
  | .comparison => ("sapling-tree", "receipt-disagreement")

private def saplingTransportFailure : SaplingTreeStaged.Error → Failure
  | .requestLimit => ("resource", "sapling-tree-request")
  | .roundLimit => ("resource", "sapling-tree-round")
  | .malformedReply => ("provider", "sapling-tree-reply")
  | .association => ("association", "sapling-tree-echo")
  | .cardinality => ("association", "sapling-tree-cardinality")
  | .transportFailure => ("provider", "sapling-tree-process")
  | .nativeRefusal => ("provider", "sapling-tree-compression-refusal")

private def validationFailure : MixedBlockValidation.Error → Refusal
  | .commitments error => commitmentFailure error
  | .staged error => stagedFailure error
  | .transactionRoot => plain ("prepare", "transaction-root")
  | .policy _ => plain ("prepare", "policy-selection")
  | .policyMismatch => plain ("prepare", "policy-mismatch")
  | .prepare (.unsupported .nu8) => plain ("capability", "nu8")
  | .prepare .localFuture => plain ("operational", "local-future")
  | .prepare (.rejected _ .transactionVersion) => plain ("prepare", "transaction-version")
  | .prepare (.rejected _ .headerTime) => plain ("prepare", "header-time")
  | .prepare (.rejected _ .orchardRestricted) => plain ("prepare", "orchard-restricted")
  | .prepare (.rejected _ .coinbase) => plain ("prepare", "coinbase")
  | .prepare (.rejected _ .commitment) => plain ("prepare", "legacy-header-commitment")
  | .prepare (.rejected .prepare .amount) =>
      { plain ("prepare", "historical-guard") with detail := some (.str "amount") }
  | .prepare (.rejected _ .parent) => plain ("prepare", "parent")
  | .prepare _ => plain ("prepare", "historical-guard")
  | .missingParentHistory => plain ("header", "missing-parent-history")
  | .historyAuthorization error => plain (blakeFailure error)
  | .headerCommitment => plain ("header", "combined-commitment")
  | .combinedReceipt => plain ("complete", "combined-receipt")
  | .sigopsProvider => plain ("operational", "sigops_provider")
  | .scriptExecution (.script tx input reason) =>
      { attributed tx ("script", "evaluation") with
        detail := some (Json.mkObj [("input", toJson input), ("failure", .str (reprStr reason))]) }
  | .scriptExecution .context => plain ("source", "script-context")
  | .scriptExecution error =>
      { plain ("provider", "script-transcript") with detail := some (.str (reprStr error)) }
  | .saplingRecovery error =>
      { plain ("provider", "sapling-recovery") with detail := some (toJson (reprStr error)) }
  | .ironwoodRecovery error =>
      { plain ("provider", "ironwood-recovery") with detail := some (toJson (reprStr error)) }
  | .completion .receipt => plain ("provider", "receipt-association")
  | .completion .sigops => plain ("complete", "sigops")
  | .completion .commitment => plain ("complete", "legacy-header-commitment")
  | .completion _ => plain ("complete", "historical-receipts")
  | .history .receiptDisagreement => plain ("history", "receipt-disagreement")
  | .history .nativeHistoryShape => plain ("history", "native-history-shape")
  | .history .constructedHistoryShape => plain ("history", "constructed-history-shape")
  | .history (.history .rootMismatch) => plain ("history", "parent-root")
  | .history _ => plain ("history", "checked-finalization")
  | .historyTransport (.reply error) => plain (blakeFailure error)
  | .historyTransport _ => plain ("history", "primitive-transport")
  | .noteTree error =>
      let detail := match error with
        | .comparison pool | .nativeRefusal pool =>
            Json.mkObj [("pool", .str (match pool with | .orchard => "orchard" | .ironwood => "ironwood"))]
        | _ => toJson (reprStr error)
      let refusal := match error with
        | .commitmentEncoding _ transaction _ => attributed transaction (noteTreeFailure error)
        | _ => plain (noteTreeFailure error)
      { refusal with detail := some detail }
  | .noteTreeTransport error => plain (noteTransportFailure error)
  | .saplingTree error =>
      let refusal := match error with
        | .commitmentEncoding transaction _ => attributed transaction (saplingTreeFailure error)
        | _ => plain (saplingTreeFailure error)
      { refusal with detail := some (toJson (reprStr error)) }
  | .saplingTreeTransport error => plain (saplingTransportFailure error)
  | .sproutConstruction .sourceMismatch => plain ("source", "sprout-construction")
  | .sproutConstruction .currentCache => plain ("provider", "sprout-current-cache")
  | .sproutConstruction (.anchorCache tx js) =>
      { attributed tx ("provider", "sprout-anchor-cache") with detail := some (toJson js) }
  | .sproutConstruction .globalCapacity => plain ("prepare", "sprout-capacity")
  | .sproutConstruction (.anchorCapacity tx js) =>
      { attributed tx ("complete", "sprout-anchor-capacity") with detail := some (toJson js) }
  | .sproutConstruction (.unknownAnchor tx js) =>
      { attributed tx ("complete", "sprout-anchor") with detail := some (toJson js) }
  | .sproutNativeRefusal _ => plain ("provider", "sprout-native-refusal")
  | .sproutCurrentComparison => plain ("provider", "sprout-current-comparison")
  | .sproutTraceComparison => plain ("provider", "sprout-trace-comparison")
  | .saplingInputs (.schedule (.batch error)) => plain (blakeFailure error)
  | .saplingInputs error => { plain ("provider", "sapling-inputs") with detail := some (toJson (reprStr error)) }
  | .saplingV4Inputs (.schedule (.batch error)) => plain (blakeFailure error)
  | .saplingV4Inputs error => { plain ("provider", "sapling-v4-inputs") with detail := some (toJson (reprStr error)) }
  | .joinSplitInputs (.shaBatch error) => plain (shaFailure error)
  | .joinSplitInputs (.hashBatch error) => plain (blakeFailure error)
  | .joinSplitInputs (.source tx) => attributed tx ("source", "joinsplit-inputs")
  | .joinSplitInputs (.signatureDigest tx) => attributed tx ("source", "joinsplit-signature-digest")
  | .joinSplitInputs (.signature tx) => attributed tx ("provider", "joinsplit-inputs")
  | .joinSplitInputs (.localSignatureUnsupported tx) => attributed tx ("capability", "joinsplit-signature")
  | .joinSplitInputs (.localSignatureDisagreement tx adapter input) =>
      { attributed tx ("provider", "joinsplit-signature-disagreement") with
        detail := some (JoinSplitSignatures.signatureDetail tx adapter input) }
  | .joinSplitInputs (.localSignatureInvalid tx adapter input) =>
      { attributed tx ("complete", "joinsplit-signature") with
        detail := some (JoinSplitSignatures.signatureDetail tx adapter input) }
  | .joinSplitInputs (.localGroth16Invalid tx index reason) =>
      { attributed tx ("complete", "sprout-groth16") with detail := some (Json.mkObj
          [("txIndex", toJson tx), ("joinSplitIndex", toJson index), ("checkError", toJson (reprStr reason))]) }
  | .joinSplitInputs (.localGroth16Disagreement tx index) =>
      { attributed tx ("provider", "sprout-groth16-disagreement") with detail := some (Json.mkObj
          [("txIndex", toJson tx), ("joinSplitIndex", toJson index)]) }
  | .joinSplitInputs (.localPhgrInvalid tx index reason) =>
      { attributed tx ("complete", "sprout-phgr") with detail := some (Json.mkObj
          [("txIndex", toJson tx), ("joinSplitIndex", toJson index), ("checkError", toJson (reprStr reason))]) }
  | .joinSplitInputs (.localPhgrDisagreement tx index) =>
      { attributed tx ("provider", "sprout-phgr-disagreement") with detail := some (Json.mkObj
          [("txIndex", toJson tx), ("joinSplitIndex", toJson index)]) }
  | .joinSplitInputs (.proof tx index) =>
      { attributed tx ("provider", "joinsplit-inputs") with detail := some (toJson index) }
  | .joinSplitInputs .receipt => plain ("provider", "joinsplit-inputs")

-- A failed receipt fold is not a candidate rejection. Check the typed
-- boundary here; the staged session checks the serialized pairs separately.
example : (validationFailure (.completion .receipt)).failure = ("provider", "receipt-association") := rfl
example : (validationFailure (.completion .nativeInvalid)).failure = ("complete", "historical-receipts") := rfl
example : (validationFailure (.completion .coinbase)).failure = ("complete", "historical-receipts") := rfl
example : (validationFailure (.completion .amount)).failure = ("complete", "historical-receipts") := rfl

private def hashJson (hash : Hash32) : Json := .str hash.displayHex
private def optionalHash (hash : Option Hash32) : Json := hash.map hashJson |>.getD .null
private def spanJson (span : Span) : Json := toJson #[span.start, span.stop]

private def formatName : Zcash.Transaction.Supported.View → String
  | .legacy (.v1 _) => "v1"
  | .legacy (.effectiveV2 _) => "effective-v2"
  | .v3 _ => "v3"
  | .v4 _ => "v4"
  | .v5 _ => "v5"
  | .v6 _ => "v6"

private def occurrenceRows : Nat → List Zcash.Transaction.Supported.View → List Hash32 → List Hash32 → List Json
  | ordinal, view :: views, txid :: ids, auth :: auths =>
      Json.mkObj [("ordinal", toJson ordinal), ("span", spanJson view.span),
        ("format", toJson (formatName view)), ("txid", hashJson txid), ("authorizationLeaf", hashJson auth)] ::
      occurrenceRows (ordinal + 1) views ids auths
  | _, _, _, _ => []

private def resultFields (result : MixedBlockCommitments.Result) (combined : Option Hash32) : List (String × Json) :=
  let projection := result.projection
  let ids := projection.transactionLeaves
  let view := projection.view
  [("block", Protocol.encodeBlockProjection projection.block), ("span", spanJson view.span),
   ("headerSpan", spanJson view.header.span), ("countSpan", spanJson view.countSpan),
   ("occurrences", toJson (occurrenceRows 0 view.transactions ids projection.authorizationLeaves)),
   ("transactionRoot", hashJson result.transactionTree.root), ("authorizationRoot", hashJson result.authorizationRoot),
   ("legacyTailMutated", toJson result.transactionTree.mutated),
   ("duplicateTxids", toJson (Zcash.Commitments.TransactionMerkle.duplicateIds ids)),
   ("combined", optionalHash combined)]

private def inventoryJson (table : Std.TreeMap Hash32 Hash32) : Json :=
  .arr (table.foldl (fun rows key value => rows.push (.arr #[hashJson key, hashJson value])) #[])

private def stateJson (state : State) (saplingBalance : Bool := false) (ironwoodBalance : Bool := false)
    (saplingTree : Bool := false) (inventory : Bool := false) : Json := Json.mkObj <| [
  ("height", toJson state.height), ("tip", hashJson state.tip),
  ("profile", toJson state.profile.profileId), ("profileSha256", toJson state.profile.profileSha256),
  ("historyRoot", optionalHash (state.history.map (·.root))),
  ("historyBranch", toJson (state.history.map (·.branchId))), ("historyLeaves", toJson (state.history.map (·.leafCount)))] ++
  (if saplingBalance then [("saplingValueBalance", toJson state.sapling.valueBalance)] else []) ++
  (if saplingTree then [
    ("saplingTree", Json.mkObj [("active", toJson state.sapling.active),
      ("root", hashJson state.sapling.current.root),
      ("frontier", toJson (Zcash.Runtime.LegacyIdentity.encodeHex state.sapling.current.frontier)),
      ("leafCount", toJson state.sapling.current.leafCount)])] else []) ++
  (if inventory then [("saplingAnchors", inventoryJson state.sapling.anchors),
    ("saplingNullifiers", inventoryJson state.sapling.nullifiers)] else []) ++
  (if ironwoodBalance then [("ironwoodValueBalance", toJson state.ironwood.valueBalance)] else [])

private def snapshotJson (state : State) : IO Json := do
  let mut cursor := Protocol.snapshotCursor state
  let mut frames := #[]
  while true do
    let some (frame, next) := Protocol.nextSnapshotFrame cursor | break
    frames := frames.push frame
    cursor := next
  return .arr frames

private def nextFields (after : State) : IO (List (String × Json)) := do
  return [("next", stateJson after), ("nextSnapshot", ← snapshotJson after)]

private def headerRule : HeaderRoot → String
  | .unchecked => "unchecked"
  | .sapling => "sapling"
  | .activationZero => "activation-zero"
  | .parentHistory => "parent-history"
  | .historyAndAuthorization => "history-and-authorization"

private structure TreeBackends where
  note : NoteTree.Backend
  sapling : NoteTree.Backend
  saplingTrace : IO.Ref (Array Json)

private def TreeBackends.create (path : String) : IO TreeBackends := do
  pure ⟨← NoteTree.Backend.create path, ← NoteTree.Backend.createSapling path, ← IO.mkRef #[]⟩

private def TreeBackends.stop (trees : TreeBackends) : IO Unit := do
  trees.note.stop
  trees.sapling.stop

private structure CompletionContext where
  noteBackend : TreeBackends
  backend : History.Backend
  receipts : List Zcash.Primitives.Historical.Receipt
  trace : IO.Ref (Array Json)
  noteTrace : IO.Ref (Array Json)

private structure Context where
  state : State
  receivedAt : Nat
  -- A component observation has neither a receipt plan nor an installation result.
  completion : Option CompletionContext
  withoutHistory : Bool := false

private def effectiveState (context : Context) (request : Request) : Except Failure State :=
  match context.completion, request.parentRoot with
  | some _, some _ => .error ("protocol", "supplied-context-parent")
  | _, some root => .ok { context.state with history := context.state.history.map (fun history => { history with root }) }
  | _, none => .ok <| if context.withoutHistory then { context.state with history := none } else context.state

private def policyFields (state : State) : List (String × Json) :=
  match MixedBlockValidation.selectNextPolicy state with
  | .error _ => []
  | .ok selected => [("headerRule", toJson (headerRule selected.headerRoot)),
      ("historyReset", toJson selected.history.reset), ("branch", toJson selected.history.branch)]

/-- Exposes the exact candidate tested by the final aggregate amount guard.
It is emitted only for a completion `.amount` refusal, after both history
rounds and receipt folding have succeeded. -/
private def installedAmountWitness (scope : MixedBlockValidation.Prepared) : Json :=
  let prepared := scope.prepared
  let before := prepared.before
  let consensus := before.profile.consensus
  let coordinates : List (String × Int) :=
    [("transparent", before.transparentValueBalance + prepared.transparentDelta),
      ("sprout", before.sprout.valueBalance + prepared.sproutDelta),
      ("sapling", before.sapling.valueBalance + prepared.saplingDelta),
      ("orchard", before.orchard.valueBalance + prepared.orchardDelta),
      ("ironwood", before.ironwood.valueBalance + prepared.ironwoodDelta),
      ("deferred", before.deferredValueBalance + prepared.deferredNetChange)]
  let total : Int := coordinates.foldl (fun sum (_, value) => sum + value) 0
  Json.mkObj [("stage", toJson "post-history-issued-bounds"),
    ("maxMoney", toJson consensus.subsidy.maxMoney),
    ("coordinates", .arr <| coordinates.toArray.map fun (name, value) =>
      Json.mkObj [("pool", toJson name), ("value", toJson value),
        ("moneyRange", toJson (moneyRange consensus value))]),
    ("allIndividualMoneyRange", toJson <| coordinates.all fun (_, value) => moneyRange consensus value),
    ("total", toJson total), ("aggregateExceedsMax", toJson (decide (total > consensus.subsidy.maxMoney)))]

/-- Qualification only. Challenge the reached two-input failure prefix, not
the first Script job (the funding transaction also performed a CHECKSIG).
For the failing digest control submit the altered message to the real
primitive as well: a correctly echoed negative reply must not authorize it. -/
private def challengeOld (path : String) (job : Nat) (name : String)
    (receipts : List Zcash.Primitives.Historical.Receipt) :
    IO (List Zcash.Primitives.Historical.Receipt) := do
  let mut result := #[]
  let mut changed := false
  for r in receipts do
    let some t := r.scriptExecution | result := result.push r; continue
    if t.job.txIndex != 2 || t.version > 4 then
      result := result.push r
      continue
    let [first, second] := t.inputs | throw (IO.userError "expected two reached inputs")
    let earlier := name == "old-earlier-digest"
    let row := if earlier then first else second
    let [hash, attempt, check] := row.events | throw (IO.userError "expected a P2PKH trial")
    let .verify trial digest valid := check | throw (IO.userError "missing trial")
    unless valid == earlier do throw (IO.userError "wrong reached verdict")
    let events : List Zcash.Pools.Transparent.Script.VM.Event ← match name with
      | "old-missing" => pure [hash, attempt]
      | "old-surplus" => pure (row.events ++ row.events)
      | "old-reorder" => pure [attempt, hash, check]
      | "old-foreign-key" =>
        pure [hash, attempt, .verify {trial with candidate := {trial.candidate with key := .empty}} digest valid]
      | "old-earlier-digest" => pure [hash, attempt, .verify trial (digest.set! 0 (digest[0]! ^^^ 1)) valid]
      | "old-wrong-digest" =>
        let source := Json.mkObj [("rawSha256", .str t.job.rawSha256.displayHex),
          ("parent", .str t.job.parentHash.displayHex), ("profile", .str t.job.profileSha256),
          ("height", toJson t.job.height)]
        let context := Json.mkObj [("source", source), ("job", toJson job),
          ("transaction", toJson t.job.txIndex), ("version", toJson t.version), ("branch", toJson t.branch),
          ("input", toJson row.index), ("ordinal", toJson 2)]
        let provider ← ScriptBackend.Backend.create path
        try
          let reply ← provider.call context (.verify trial (digest.set! 0 (digest[0]! ^^^ 1)) false)
          let .verify _ _ false := reply | throw (IO.userError "wrong message verified")
          pure [hash, attempt, reply]
        finally
          provider.stop
      | _ => throw (IO.userError "unknown old-format challenge")
    let inputs := if earlier then [{first with events}, second] else [first, {second with events}]
    result := result.push {r with scriptExecution := some {t with inputs}}
    changed := true
  unless changed do throw (IO.userError "missing old-format failure prefix")
  return result.toList

/-- Only the concrete actor supplies these private choices. There is no
    user-supplied primitive here, and the default actor needs neither curve. -/
private structure LocalNotes where
  localHistory : Bool := false
  exchange : IO.Ref (Array Json) → NoteTreeStaged.Request →
    Transport (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
  meaning : Sinsemilla

private structure LocalSapling where
  checkProfile : Zcash.Network.Historical.Profile → Bool
  exchange : IO.Ref (Array Json) → SaplingTreeStaged.Request →
    IO (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
  meaning : Zcash.Pools.Sapling.NoteTree.Pedersen
  recover : MixedBlockValidation.Prepared → List Zcash.Primitives.Historical.Receipt →
    Except MixedBlockValidation.Error Unit × Array Json

private abbrev LocalRecoveryKeys := MixedBlockValidation.Prepared →
  List Zcash.Primitives.Historical.Receipt → MixedBlockValidation.ReceiptMode →
    Except MixedBlockValidation.Error Unit × (Array Json × Array Json)

open Zcash.Primitives.Historical (Job Receipt)
open Zcash.Primitives.Blake2b256 (Interpretation)

private structure AuthorizationReadback where
  sapling : Json := .arr #[]
  action : Json := .arr #[]

private structure LocalAuthorization where
  mode : MixedBlockValidation.ReceiptMode
  actionMode : Option String := none
  Evidence : Type
  Ready : MixedBlockValidation.Prepared → Type
  prepare : (scope : MixedBlockValidation.Prepared) → Except Refusal (Ready scope)
  accepted : Evidence → MixedBlockValidation.Accepted
  observe : Evidence → AuthorizationReadback
  staged : (List Zcash.Primitives.Blake2b256.Batch.Request → Transport (List Zcash.Primitives.Blake2b256.Batch.Reply)) →
    (Zcash.Commitments.History.HashCall → Zcash.Primitives.Blake2b256.Batch.Request →
      Transport (Except HistoryStaged.Error (List Zcash.Primitives.Blake2b256.Batch.Reply))) →
    (NoteTreeStaged.Request → Transport (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))) →
    (SaplingTreeStaged.Request → Transport (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))) →
    Nat → Nat → (scope : MixedBlockValidation.Prepared) → Ready scope → List Receipt →
    Option (MixedBlockValidation.SproutReady scope) →
    Transport (Except MixedBlockValidation.Error Evidence)
  replay : Interpretation → Sinsemilla → Zcash.Pools.Sapling.NoteTree.Pedersen →
    (scope : MixedBlockValidation.Prepared) → List Receipt → Option (MixedBlockValidation.SproutReady scope) →
    Except String Evidence

private abbrev LocalRoute := Option (LocalAuthorization × IO.Ref AuthorizationReadback)

private def ReadyFor (route : LocalRoute) (scope : MixedBlockValidation.Prepared) : Type :=
  match route with
  | some (auth, _) => auth.Ready scope
  | none => Unit

private def preauthorize (scope : MixedBlockValidation.Prepared) : (route : LocalRoute) →
    Except Refusal (ReadyFor route scope)
  | some (auth, _) => auth.prepare scope
  | none => .ok ()

private def FinishedBy : Option LocalAuthorization → Type
  | none => MixedBlockValidation.Accepted
  | some route => route.Evidence

private def FinishedBy.accepted {route : Option LocalAuthorization} : FinishedBy route → MixedBlockValidation.Accepted :=
  match route with
  | none => id
  | some route => route.accepted

private def finishSelected
    (blake : List Zcash.Primitives.Blake2b256.Batch.Request → Transport (List Zcash.Primitives.Blake2b256.Batch.Reply))
    (history : Zcash.Commitments.History.HashCall → Zcash.Primitives.Blake2b256.Batch.Request →
      Transport (Except HistoryStaged.Error (List Zcash.Primitives.Blake2b256.Batch.Reply)))
    (notes : NoteTreeStaged.Request → Transport (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (sapling : SaplingTreeStaged.Request → Transport (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (scope : MixedBlockValidation.Prepared) (rows : List Receipt)
    (sprout : Option (MixedBlockValidation.SproutReady scope)) :
    (route : LocalRoute) → ReadyFor route scope →
      Transport (Except MixedBlockValidation.Error (FinishedBy (route.map Prod.fst)))
  | some (route, out), ready => do
    match ← route.staged blake history notes sapling job noteJob scope ready rows sprout with
    | .error e => pure (.error e)
    | .ok finished =>
      liftM (out.set (route.observe finished) : IO Unit)
      pure (.ok finished)
  | none, _ =>
    match sprout with
    | none => MixedBlockValidation.finishM blake history notes sapling job noteJob scope rows
    | some ready => MixedBlockValidation.finishSproutM blake history notes sapling job noteJob scope ready rows

private def finish (backend : History.Backend) (noteBackend : TreeBackends)
    (rounds noteRounds : IO.Ref (Array Json))
    (blake : List Zcash.Primitives.Blake2b256.Batch.Request → Transport (List Zcash.Primitives.Blake2b256.Batch.Reply))
    (job : Nat) (scope : MixedBlockValidation.Prepared) (jobs : List Job) (receipts : List Receipt)
    (challenge : Option String := none) (scriptReport : Option (IO.Ref Json) := none)
    (replay : Option SaplingTreePureReplay.Recorder := none) (concrete : Bool := false)
    (localSha : Bool := false)
    (authorization : Option (List Zcash.Primitives.Historical.Receipt → Transport (Option Refusal)) := none)
    (localNotes : Option LocalNotes := none)
    (localSapling : Option (LocalSapling × IO.Ref (Array Json)) := none)
    (localKeys : Option (LocalRecoveryKeys × IO.Ref (Array Json × Array Json)) := none)
    (profile : ScriptLocal.Profile := {}) (sprout : Option (MixedBlockValidation.SproutReady scope) := none)
    (localAuth : LocalRoute := none) (token : ReadyFor localAuth scope := by exact ()) :
    Transport (FinishedBy (localAuth.map Prod.fst)) := do
  let receiptMode := (localAuth.map (·.1.mode)).getD .native
  let selectedHistory := if concrete || localNotes.any (·.localHistory) then History.concreteExchange else backend.exchange
  let historyCall := fun call request => ExceptT.mk do
    let response ← selectedHistory rounds call request
    if !concrete then
      if let .ok replies := response then
        if let some recorder := replay then SaplingTreePureReplay.recordBlake recorder replies
    return .ok response
  liftM (noteBackend.saplingTrace.set #[] : IO Unit)
  let noteCall : NoteTreeStaged.Request → Transport _ := match localNotes with
    | some route => route.exchange noteRounds
    | none => fun request => ExceptT.mk do
      let response ← noteBackend.note.exchange (some noteRounds) request
      if let .ok replies := response then
        if let some recorder := replay then SaplingTreePureReplay.recordNote recorder request replies
      return .ok response
  let saplingCall := fun request => ExceptT.mk do
    match localSapling with
    | some (route, _) => return .ok (← route.exchange noteBackend.saplingTrace request)
    | none =>
      let response ← SaplingTree.exchange noteBackend.sapling (some noteBackend.saplingTrace) request
      if let .ok replies := response then
        if let some recorder := replay then SaplingTreePureReplay.recordSapling recorder request replies
      return .ok response
  let noteJob ← (← noteBackend.note.allocateJob).mapError (fun e => validationFailure (.noteTreeTransport e)) |> liftRefusal
  if localSapling.isNone then
    let saplingJob ← (← noteBackend.sapling.allocateJob).mapError (fun e => validationFailure (.noteTreeTransport e)) |> liftRefusal
    unless saplingJob == noteJob do throw (plain ("association", "sapling-tree-job"))
  let run ← ExceptT.mk do
    try
      return .ok (← ScriptTrace.capture noteBackend.note.path job scope.commitments.projection scope.prepared
        receipts concrete localSha profile jobs)
    catch e =>
      let kind := if e.toString.contains "script-backend resource:" then "resource" else "provider"
      return .error (plain (kind, "script-exchange"))
  let (run, checked) ← match challenge with
    | none => pure (run, run.receipts)
    | some name =>
      if localSha && (name == "sha-event" || name == "sha-signing") then
        pure (run, ← liftM (ScriptTrace.challengeSha name run.receipts))
      else if profile.enabled && !name.startsWith "replay-" then
        pure (run, ← liftM (ScriptTrace.challenge name run.receipts))
      else if concrete then
        pure (← liftM (run.challengeReplay name), run.receipts)
      else if name.startsWith "old-" then
        pure (run, ← liftM (challengeOld noteBackend.note.path job name run.receipts))
      else
        pure (run, ← liftM (ScriptTrace.challenge name run.receipts))
  -- The opt-in actor checks exactly the rows passed on to finishM, after
  -- Script enrichment but before header, tree, history or publication work.
  let later ← match authorization with
    | some check => check checked
    | none => pure none
  let recordedBlake := fun batch => do
    let replies ← run.exchange blake batch
    if !concrete then
      if let some recorder := replay then
        liftM (SaplingTreePureReplay.recordBlake recorder replies)
    pure replies
  if profile.enabled && !(run.shaBound checked && profile.check checked) then
    let detail := Json.mkObj [("original", ScriptTrace.traceJson run.receipts),
      ("retained", ScriptTrace.traceJson checked)]
    throw { failure := ("association", "script-local"), detail := some detail }
  if localSha && !profile.enabled && !(run.shaBound checked && ScriptSha.check checked) then
    let detail := Json.mkObj [("original", ScriptTrace.traceJson run.receipts),
      ("retained", ScriptTrace.traceJson checked)]
    throw { failure := ("association", "script-local-sha"), detail := some detail }
  let gate ← match localKeys, localSapling with
    | some (keys, out), _ => do
      let (decision, observation) := keys scope checked receiptMode
      liftM (out.set observation : IO Unit)
      pure decision
    | none, some (route, out) => do
      let (decision, observation) := route.recover scope checked
      liftM (out.set observation : IO Unit)
      pure (if concrete then decision.bind (fun () => MixedBlockValidation.ironwoodConcreteCheck scope checked)
        else decision)
    | none, none => pure (if concrete then MixedBlockValidation.checkConcreteRecovery scope checked else .ok ())
  let result : Except MixedBlockValidation.Error (FinishedBy (localAuth.map Prod.fst)) ← match gate with
    | .error e => pure (.error e)
    | .ok () => do
      if let some reason := later then throw reason
      finishSelected recordedBlake historyCall noteCall saplingCall job noteJob scope checked sprout localAuth token
  if let some report := scriptReport then
    let observation ← liftM (ScriptProbe.observe scope job run checked challenge (result.map FinishedBy.accepted))
    liftM (report.set observation : IO Unit)
  if ← run.replayMismatch then throw (plain ("association", "script-local-replay"))
  match result with
  | .ok _ | .error (.scriptExecution (.script ..)) =>
    unless ← run.exhausted do throw (plain ("provider", "script-surplus"))
  | _ => pure ()
  if let .error (.historyTransport error) := result then
    backend.retireRejectedStream error
  result.mapError (fun error =>
    match error with
    | .completion .amount =>
        { validationFailure error with detail := some (installedAmountWitness scope), fromCompletion := true }
    | _ => { validationFailure error with fromCompletion := true }) |> liftRefusal

private def runRequest (sha blake : String) (trace : IO.Ref (List Json)) (context : Option Context)
    (request : Request) : Transport (List (String × Json)) := do
  let shaCall := shaExchange sha trace
  let blakeCall := blakeExchange blake trace
  match context with
  | none =>
      let result ← (← MixedBlockCommitments.Staged.decodeExactM shaCall blakeCall request.job request.cursor)
        |>.mapError stagedFailure |> liftRefusal
      let combined ← match request.parentRoot with
        | none => pure none
        | some parent => do
            let answer ← Zcash.Commitments.HistoryAuthorization.combineM blakeCall request.job parent result.authorizationRoot
            some <$> liftResult (answer.mapError blakeFailure)
      return resultFields result combined
  | some context =>
      let state ← liftResult (effectiveState context request)
      let scope ← (← MixedBlockValidation.prepareExactM shaCall blakeCall request.job state request.cursor context.receivedAt)
        |>.mapError validationFailure |> liftRefusal
      match context.completion with
      | none =>
          let checked ← (← MixedBlockValidation.checkHeaderM blakeCall request.job scope) |>.mapError validationFailure |> liftRefusal
          return resultFields scope.commitments checked.combined
      | some completion =>
          let accepted ← finish completion.backend completion.noteBackend completion.trace completion.noteTrace
            blakeCall request.job scope scope.prepared.jobs completion.receipts
          return (← nextFields accepted.after) ++ resultFields accepted.commitments accepted.checked.combined

private def evaluate (sha blake : String) (context : Option Context) (request : Json) : IO Json := do
  let trace ← IO.mkRef []
  if let some completion := context.bind (·.completion) then
    completion.trace.set #[]
    completion.noteTrace.set #[]
    completion.noteBackend.saplingTrace.set #[]
  let decoded := decode request
  let result ← match decoded with
    | .error failure => pure (.error (plain failure))
    | .ok source => (runRequest sha blake trace context source).run
  let contextFields := match context, decoded with
    | some context, .ok source =>
        match effectiveState context source with
        | .ok effective =>
            [("restored", stateJson context.state), ("effective", stateJson effective),
              ("before", stateJson effective),
              ("scope", toJson (if context.completion.isSome then "completion" else "header-component"))] ++
              policyFields effective
        | .error _ => [("restored", stateJson context.state),
          ("scope", toJson (if context.completion.isSome then "completion" else "header-component"))]
    | some context, .error _ => [("restored", stateJson context.state),
      ("scope", toJson (if context.completion.isSome then "completion" else "header-component"))]
    | none, _ => []
  let completionFields ← match context with
    | some context =>
      match context.completion with
      | some completion =>
        pure [("beforeSnapshot", ← snapshotJson context.state), ("historyTrace", .arr (← completion.trace.get)),
          ("noteTreeTrace", .arr (← completion.noteTrace.get)),
          ("saplingTreeTrace", .arr (← completion.noteBackend.saplingTrace.get))]
      | none => pure []
    | none => pure []
  return Json.mkObj <| [("request", request), ("provider", "lean-staged"), ("trace", toJson (← trace.get).reverse)] ++
    contextFields ++ completionFields ++ match result with
    | .ok fields => ("status", toJson "ok") :: fields
    | .error refusal =>
        let (kind, code) := refusal.failure
        [("status", toJson "refused"), ("kind", toJson kind), ("code", toJson code)] ++
          (match refusal.detail with
          | none => []
          | some detail => [("completionDetail", detail)]) ++
          match refusal.ordinal with
          | none => []
          | some ordinal => [("ordinal", toJson ordinal)]

private def serve (sha blake : String) (context : Option Context) : IO Unit := do
  let reader ← Frames.Reader.ofStream (← IO.getStdin) maxLineBytes
  let output ← IO.getStdout
  while true do
    let response ← match ← reader.readFrame with
      | .ok none => break
      | .ok (some line) => evaluate sha blake context ((Json.parse line).toOption.getD .null)
      | .error reason => pure <| Json.mkObj [("request", .null), ("provider", "lean-staged"),
          ("status", "refused"), ("kind", "protocol"), ("code", toJson reason), ("trace", .arr #[])]
    output.putStrLn response.compress
    output.flush

private def ioResult (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error reason => throw (IO.userError reason)

/-- Restore a supplied parent by replaying the compatibility protocol.
This prefix has receipts but no original raw note source; only the candidate
in the mixed request undergoes source-bound note-tree reconstruction. -/
private def loadParent (history : History.Backend) (path : System.FilePath) : IO State := IO.FS.withFile path .read fun handle => do
  let reader ← Frames.Reader.ofStream (IO.FS.Stream.ofHandle handle) Protocol.maxFrameBytes
  let mut worker : Worker := .cold
  for _ in [:1024] do
    let some line ← ioResult (← reader.readFrame)
      | match worker with
        | .ready state none => return state
        | _ => throw (IO.userError "prefix does not end at an accepted parent")
    let (next, output) ← Protocol.processLineWith (History.finalize history) worker line
    let .single frame := output | throw (IO.userError "non-transition frame in parent prefix")
    match worker, next, (frame.getObjValAs? String "outcome").toOption with
    | .cold, .ready _ none, some "initialized"
    | .ready _ none, .ready _ (some _), some "prepared"
    | .ready _ (some _), .ready _ none, some "accepted" => worker := next
    | _, _, _ => throw (IO.userError "unaccepted transition in parent prefix")
  throw (IO.userError "parent prefix exceeds probe frame bound")

/-- A deliberately supplied, non-authorizing parent for the late installed-total
component control. It retains the accepted parent's trees, indexes, history and
reserve, changing only issued-pool balances to values individually in range but
collectively over the configured bound. -/
private def suppliedInstalledTotalParent (state : State) : State :=
  let half := state.profile.consensus.subsidy.maxMoney / 2
  { state with
    sprout := { state.sprout with valueBalance := half }
    sapling := { state.sapling with valueBalance := half }
    orchard := { state.orchard with valueBalance := half }
    ironwood := { state.ironwood with valueBalance := half }
    transparentValueBalance := half
    deferredValueBalance := half }
private def fullTip : (height : Nat) → Tip Node height
  | 0 => .leaf uncommitted
  | h + 1 => .right uncommitted (fullTip h)

private def oneSlotTip : (height : Nat) → Tip Node (height + 1)
  | 0 => .left (.leaf uncommitted)
  | h + 1 => .right uncommitted (oneSlotTip h)

private def twoSlotTip : (height : Nat) → Tip Node (height + 2)
  | 0 => .left (.right uncommitted (.leaf uncommitted))
  | h + 1 => .right uncommitted (twoSlotTip h)

/-- Supplied-cache controls preserve the accepted parent except for the one
tree field under test. They do not claim a reachable historical state. -/
private def suppliedNoteParent (state : State) (orchard : Bool) (fault : String) : State :=
  let pool := if orchard then state.orchard else state.ironwood
  let current := match fault with
    | "large" => { pool.current with leafCount := 2 ^ 32 }
    | "small" => { pool.current with leafCount := pool.current.leafCount + 1 }
    | "malformed" => { pool.current with frontier := ByteArray.empty }
    | _ =>
      let frontier : Frontier Node depth :=
        if fault == "full" then some (fullTip depth)
        else if orchard then some (twoSlotTip 30) else some (oneSlotTip 31)
      { pool.current with frontier := Codec.encode frontier, leafCount := frontier.count }
  if orchard then { state with orchard := { pool with current } }
  else { state with ironwood := { pool with current } }


private def loadReceipts (path : System.FilePath) : IO (List Zcash.Primitives.Historical.Receipt) :=
  IO.FS.withFile path .read fun handle => do
    let reader ← Frames.Reader.ofStream (IO.FS.Stream.ofHandle handle) Protocol.maxFrameBytes
    let some line ← ioResult (← reader.readFrame) | throw (IO.userError "missing finalize frame")
    if !(← ioResult (← reader.readFrame)).isNone then throw (IO.userError "more than one finalize frame")
    match Protocol.decodeFinalizeFrame line with
    | .ok receipts => pure receipts
    | .error (.malformed reason) => throw (IO.userError reason)

private def receivedTime (text : String) : IO Nat :=
  ioResult <| match text.toNat? with
    | some value => if value < 2 ^ 64 then .ok value else .error "received time exceeds u64"
    | none => .error "invalid received time"

private def sameTreeState (left right : TreeState) : Bool :=
  left.root == right.root && left.frontier == right.frontier && left.leafCount == right.leafCount

private def sameTreeStateMapGo (left right : Std.TreeMap Hash32 TreeState) : Nat → Nat → Bool
  | _, 0 => true
  | index, remaining + 1 =>
      match left.entryAtIdx? index, right.entryAtIdx? index with
      | some (leftKey, leftValue), some (rightKey, rightValue) =>
          leftKey == rightKey && sameTreeState leftValue rightValue &&
            sameTreeStateMapGo left right (index + 1) remaining
      | _, _ => false

private def sameTreeStateMap (left right : Std.TreeMap Hash32 TreeState) : Bool :=
  left.size == right.size && sameTreeStateMapGo left right 0 left.size

private def sameSproutState (left right : SproutState) : Bool :=
  sameTreeState left.current right.current &&
    sameTreeStateMap left.anchors right.anchors &&
    left.nullifiers.toList == right.nullifiers.toList &&
    left.valueBalance == right.valueBalance

private def sameNotePoolState (left right : NotePoolState) : Bool :=
  left.active == right.active &&
    sameTreeState left.current right.current &&
    left.anchors.toList == right.anchors.toList &&
    left.nullifiers.toList == right.nullifiers.toList &&
    left.valueBalance == right.valueBalance

private def sameStateFields (left right : State) : Bool :=
  left.profile == right.profile &&
    left.height == right.height &&
    left.tip == right.tip &&
    left.chainWork == right.chainWork &&
    left.headers == right.headers &&
    left.utxos.toList == right.utxos.toList &&
    sameSproutState left.sprout right.sprout &&
    sameNotePoolState left.sapling right.sapling &&
    sameNotePoolState left.orchard right.orchard &&
    sameNotePoolState left.ironwood right.ironwood &&
    left.history == right.history &&
    left.transparentValueBalance == right.transparentValueBalance &&
    left.deferredValueBalance == right.deferredValueBalance &&
    left.nsmValueBalance == right.nsmValueBalance &&
    left.prefix.toList == right.prefix.toList


private def sameCompletion (left right : Completion) : Bool :=
  left.sigops == right.sigops &&
    sameTreeState left.sprout right.sprout &&
    sameTreeState left.sapling right.sapling &&
    left.trace == right.trace && left.history == right.history &&
    left.recovered == right.recovered &&
    sameTreeState left.orchard right.orchard &&
    left.orchardRecovered == right.orchardRecovered &&
    left.blockCommitment == right.blockCommitment &&
    sameTreeState left.ironwood right.ironwood &&
    left.ironwoodRecovered == right.ironwoodRecovered

private def completionContextFields (state : State) : List (String × Json) :=
  [("restored", stateJson state), ("effective", stateJson state), ("before", stateJson state),
    ("scope", toJson "completion")] ++ policyFields state

/-- Reuse the checked staged exchanges as a finite interpretation for the
same raw input. This control is scoped to the supplied-cache continuation;
it makes no cryptographic or provider-liveness claim. -/
private def rawInterpretations (trace : List Json) :
    Except String (Zcash.Primitives.Sha256.Interpretation × Zcash.Primitives.Blake2b256.Interpretation) := do
  let mut shaRows : List (ByteArray × Zcash.Primitives.Sha256.Digest) := []
  let mut blakeRows : List (ByteArray × ByteArray × Zcash.Primitives.Blake2b256.Digest) := []
  for batch in trace do
    let replies ← batch.getObjValAs? (List Json) "replies"
    for reply in replies do
      let input ← Zcash.Runtime.LegacyIdentity.decodeHex (← reply.getObjVal? "input")
      let bytes ← Zcash.Runtime.LegacyIdentity.decodeHex (← reply.getObjVal? "digest")
      if width : bytes.size = 32 then
        let digest := ⟨bytes, width⟩
        match reply.getObjVal? "personalization" with
        | .ok value =>
          let personal ← Zcash.Runtime.LegacyIdentity.decodeHex value
          blakeRows := (personal, input, digest) :: blakeRows
        | .error _ => shaRows := (input, digest) :: shaRows
      else throw "primitive digest width"
  let sha : Zcash.Primitives.Sha256.Interpretation := fun input =>
    (shaRows.find? fun row => row.1 == input).map Prod.snd |>.getD Zcash.Primitives.Blake2b256.zero
  let blake : Zcash.Primitives.Blake2b256.Interpretation := fun personal input =>
    (blakeRows.find? fun row => row.1 == personal.val && row.2.1 == input).map Prod.snd |>.map Prod.snd
      |>.getD Zcash.Primitives.Blake2b256.zero
  return (sha, blake)

private def rawPreflightControl (trace : List Json) (state : State) (request : Request)
    (receivedAt : Nat) (expected : Refusal) : Except String Bool := do
  let (sha, blake) ← rawInterpretations trace
  match MixedBlockValidation.validateExact sha blake (fun _ _ => none)
      (fun _ _ => Zcash.Pools.Sapling.NoteTree.uncommitted)
      state request.cursor receivedAt (fun _ => []) with
  | .error error =>
    let observed := validationFailure error
    return observed.failure == expected.failure && observed.detail == expected.detail
  | .ok _ => return false
private def rawAdmissionControl (trace : List Json) (state : State) (request : Request)
    (receivedAt : Nat) : Except String Bool := do
  let (sha, blake) ← rawInterpretations trace
  match MixedBlockValidation.prepare sha blake state request.cursor receivedAt with
  | .error _ => return false
  | .ok _ => return true

private def rawHealthyControl (trace : List Json) (state : State) (request : Request)
    (receivedAt : Nat) (accepted : MixedBlockValidation.Accepted) : Except String Bool := do
  let (sha, blake) ← rawInterpretations trace
  match MixedBlockValidation.prepare sha blake state request.cursor receivedAt with
  | .error _ => return false
  | .ok scope =>
    return scope.prepared.block == accepted.prepared.block &&
      scope.prepared.effective == accepted.prepared.effective


/-- The selected sequential validator prepares the exact original cursor
without any source of supplied SHA or BLAKE replies. -/
def prepareLocal (job : Nat) (state : State) (cursor : Cursor) (receivedAt : Nat) :
    IO (Except MixedBlockValidation.Error MixedBlockValidation.Prepared) :=
  pure (MixedBlockValidation.prepareExactM (m := Id) Zcash.Primitives.Sha256.Batch.localExchange
    ConcreteBlake.exchange job state cursor receivedAt)

private def guardPreparation (config : Option ExecutionConfig)
    (preparation : Except Refusal MixedBlockValidation.Prepared) :
    Except Refusal MixedBlockValidation.Prepared := do
  let scope ← preparation
  if config.any (fun selected => !selected.supportsEra scope.prepared.era) then
    throw {failure := ("capability", "joinsplit-signature"), detail := some (.str ExecutionConfig.Error.signatureEra.message)}
  return scope

private def sessionPrepareWith
    (sha : List Zcash.Primitives.Sha256.Batch.Request →
      Transport (List Zcash.Primitives.Sha256.Batch.Reply))
    (blake : List Zcash.Primitives.Blake2b256.Batch.Request →
      Transport (List Zcash.Primitives.Blake2b256.Batch.Reply))
    (state : State) (receivedAt : Nat) (request : Request) : Transport MixedBlockValidation.Prepared := do
  (← MixedBlockValidation.prepareExactM sha blake request.job state request.cursor receivedAt)
    |>.mapError validationFailure |> liftRefusal

private def sessionPrepare (sha blake : String) (trace : IO.Ref (List Json)) (state : State)
    (receivedAt : Nat) (request : Request) : Transport MixedBlockValidation.Prepared :=
  sessionPrepareWith (shaExchange sha trace) (blakeExchange blake trace) state receivedAt request

/-- Exercise the actor's actual request decoder and staged preparation with
counted, refusing primitive exchanges. The caller supplies the parent state. -/
def observeRawPreparation (state : State) (frame : String) : IO Json := do
  let buffer ← IO.mkRef ({ data := (frame ++ "\n").toUTF8 } : IO.FS.Stream.Buffer)
  let reader ← Frames.Reader.ofStream (IO.FS.Stream.ofBuffer buffer) maxLineBytes
  let some line ← IO.ofExcept (← reader.readFrame)
    | throw (IO.userError "missing raw request frame")
  let json ← IO.ofExcept (Json.parse line)
  let request ← IO.ofExcept ((decode json).mapError fun (_, code) => code)
  let shaCalls ← IO.mkRef 0
  let blakeCalls ← IO.mkRef 0
  let sha _ : Transport (List Zcash.Primitives.Sha256.Batch.Reply) := ExceptT.mk do
    shaCalls.modify (· + 1)
    pure (.error (plain ("provider", "unexpected-sha")))
  let blake _ : Transport (List Zcash.Primitives.Blake2b256.Batch.Reply) := ExceptT.mk do
    blakeCalls.modify (· + 1)
    pure (.error (plain ("provider", "unexpected-blake")))
  let result ← (sessionPrepareWith sha blake state 0 request).run
  let refusal ← match result with
    | .error refusal => pure refusal
    | .ok _ => throw (IO.userError "malformed raw source unexpectedly prepared")
  let after := MixedBlockValidation.publishState state
    (.error refusal : Except Refusal MixedBlockValidation.Accepted)
  let (stage, kind, code) :=
    (if refusal.failure.1 == "capability" then "prepare" else "decode",
      refusal.failure.1, refusal.failure.2)
  return Json.mkObj [("stage", toJson stage), ("kind", toJson kind), ("code", toJson code),
    ("stateUnchanged", toJson (sameStateFields state after)),
    ("shaCalls", toJson (← shaCalls.get)), ("blakeCalls", toJson (← blakeCalls.get)),
    ("providerCalls", toJson ((← shaCalls.get) + (← blakeCalls.get)))]

private def sessionStep (sha blake : String) (history : History.Backend) (notes : TreeBackends)
    (trace : IO.Ref (List Json)) (rounds noteRounds : IO.Ref (Array Json)) (state : State)
    (receivedAt : Nat) (receipts : List Zcash.Primitives.Historical.Receipt)
    (request : Request) : Transport MixedBlockValidation.Accepted := do
  liftM (notes.saplingTrace.set #[] : IO Unit)
  let scope ← sessionPrepare sha blake trace state receivedAt request
  finish history notes rounds noteRounds (blakeExchange blake trace) request.job scope scope.prepared.jobs receipts

private def sessionRefusal (notes : TreeBackends) (request : Json) (trace : List Json) (rounds noteRounds : Array Json) (state : State)
    (equality : List (String × Json)) (refusal : Refusal) : IO Json := do
  let (kind, code) := refusal.failure
  return Json.mkObj <| [("request", request), ("provider", "lean-staged"), ("trace", toJson trace),
    ("beforeSnapshot", ← snapshotJson state), ("historyTrace", .arr rounds), ("noteTreeTrace", .arr noteRounds),
    ("saplingTreeTrace", .arr (← notes.saplingTrace.get))] ++
    completionContextFields state ++ [("status", toJson "refused"), ("kind", toJson kind), ("code", toJson code),
      ("stateEquality", Json.mkObj equality)] ++
      (match refusal.detail with
      | none => []
      | some detail => [("completionDetail", detail)]) ++
      match refusal.ordinal with
      | none => []
      | some ordinal => [("ordinal", toJson ordinal)]

private def sigopFields (enabled : Bool) (accepted : MixedBlockValidation.Accepted) :
    IO (List (String × Json)) := do
  if !enabled then return []
  let some plan := Sigops.fromOriginal accepted.commitments.projection accepted.prepared
    | throw (IO.userError "accepted Script inventory lost its context")
  let rows := plan.transactions.map fun row =>
    let inputs := row.inputs.map fun input =>
      let redeem := match input.redeem with
        | none => Json.null
        | some r => Json.mkObj [("start", toJson r.start), ("stop", toJson r.stop), ("count", toJson r.count)]
      Json.mkObj [("span", spanJson input.span), ("legacy", toJson input.legacy), ("redeem", redeem)]
    let outputs := row.outputs.map fun output =>
      Json.mkObj [("span", spanJson output.span), ("legacy", toJson output.legacy)]
    Json.mkObj [("index", toJson row.index), ("inputs", toJson inputs), ("outputs", toJson outputs),
      ("p2sh", toJson row.additional)]
  return [("sigops", Json.mkObj [("legacy", toJson plan.legacy), ("total", toJson accepted.completion.sigops),
    ("transactions", toJson rows)])]

private def sessionSuccess (notes : TreeBackends) (counts : Bool) (request : Json) (trace : List Json) (rounds noteRounds : Array Json) (state : State)
    (accepted : MixedBlockValidation.Accepted)
    (equality : List (String × Json)) : IO Json := do
  return Json.mkObj <| [("request", request), ("provider", "lean-staged"), ("trace", toJson trace),
    ("beforeSnapshot", ← snapshotJson state), ("historyTrace", .arr rounds), ("noteTreeTrace", .arr noteRounds),
    ("saplingTreeTrace", .arr (← notes.saplingTrace.get))] ++
    completionContextFields state ++ [("status", toJson "ok"), ("stateEquality", Json.mkObj equality)] ++
    (← sigopFields counts accepted) ++ (← nextFields accepted.after) ++
    resultFields accepted.commitments accepted.checked.combined

private def readSessionRequest (reader : Frames.Reader) : IO (Json × Request) := do
  let some line ← ioResult (← reader.readFrame) | throw (IO.userError "continuation request is missing")
  let request := (Json.parse line).toOption.getD .null
  let decoded ← ioResult <| (decode request).mapError fun (_, code) => code
  if decoded.parentRoot.isSome then
    throw (IO.userError "continuation cannot import a parent root")
  pure (request, decoded)

private def writeSessionResponse (output : IO.FS.Stream) (response : Json) : IO Unit := do
  output.putStrLn response.compress
  output.flush

private def requireSessionEnd (reader : Frames.Reader) : IO Unit := do
  match ← reader.readFrame with
  | .ok none => pure ()
  | .ok (some _) => throw (IO.userError "continuation has an unexpected request")
  | .error reason => throw (IO.userError reason)

private def serveContinuation (sha blake : String) (history : History.Backend) (notes : TreeBackends)
    (poisonInitial : State) (suppliedReset : Option State) (received : Nat)
    (poisoned healthy : List Zcash.Primitives.Historical.Receipt) (nextReceived : Nat)
    (nextReceipts : List Zcash.Primitives.Historical.Receipt)
    (resetAfterHealthy rawControl rawAdmissionOnly counts : Bool) : IO Unit := do
  let reader ← Frames.Reader.ofStream (← IO.getStdin) maxLineBytes
  let output ← IO.getStdout
  let retained ← IO.mkRef poisonInitial
  let (poisonJson, poisonRequest) ← readSessionRequest reader
  let poisonTrace ← IO.mkRef []
  let rounds ← IO.mkRef #[]
  let noteRounds ← IO.mkRef #[]
  let poisonBefore ← retained.get
  let poisonResult ← (sessionStep sha blake history notes poisonTrace rounds noteRounds poisonBefore received poisoned poisonRequest).run
  let poisonAfter := MixedBlockValidation.publishState poisonBefore poisonResult
  retained.set poisonAfter
  let rawMatch ← if rawControl then
    if rawAdmissionOnly then
      IO.ofExcept (rawAdmissionControl (← poisonTrace.get).reverse poisonBefore poisonRequest received)
    else match poisonResult with
      | .error refusal => IO.ofExcept (rawPreflightControl (← poisonTrace.get).reverse
          poisonBefore poisonRequest received refusal)
      | .ok _ => pure false
    else pure false
  if rawControl && !rawMatch then throw (IO.userError "raw preflight did not reproduce staged refusal")
  let poisonEquality := [("scheme", toJson "State.fields"),
    ("initialRetained", toJson (sameStateFields poisonInitial poisonAfter))] ++
      if rawControl then [(if rawAdmissionOnly then "pureRawAdmission" else "pureRawRefusal", toJson rawMatch)] else []
  match poisonResult with
  | .error refusal =>
      writeSessionResponse output (← sessionRefusal notes poisonJson (← poisonTrace.get).reverse (← rounds.get)
        (← noteRounds.get) poisonBefore poisonEquality refusal)
  | .ok accepted =>
      writeSessionResponse output (← sessionSuccess notes counts poisonJson (← poisonTrace.get).reverse (← rounds.get)
        (← noteRounds.get) poisonBefore accepted poisonEquality)
      throw (IO.userError "poisoned completion was accepted")
  if let some parent := suppliedReset then retained.set parent
  let healthyInitial := suppliedReset.getD poisonInitial
  let (healthyJson, healthyRequest) ← readSessionRequest reader
  if !counts && poisonRequest.cursor != healthyRequest.cursor then
    throw (IO.userError "healthy continuation does not repeat the poisoned source")
  if healthyRequest.id = poisonRequest.id || healthyRequest.job = poisonRequest.job then
    throw (IO.userError "healthy continuation repeats the poisoned invocation")
  let healthyTrace ← IO.mkRef []
  rounds.set #[]
  noteRounds.set #[]
  let healthyBefore ← retained.get
  let healthyResult ← (sessionStep sha blake history notes healthyTrace rounds noteRounds healthyBefore received healthy healthyRequest).run
  let healthyEquality (after : State) := [("scheme", toJson "State.fields"),
    ("initialRetained", toJson (sameStateFields healthyInitial healthyBefore)),
    ("installed", toJson (!(sameStateFields healthyBefore after)))]
  let healthyAccepted ← match healthyResult with
    | .error refusal =>
        writeSessionResponse output (← sessionRefusal notes healthyJson (← healthyTrace.get).reverse (← rounds.get)
          (← noteRounds.get) healthyBefore
          [("scheme", toJson "State.fields"),
            ("initialRetained", toJson (sameStateFields healthyInitial healthyBefore))] refusal)
        throw (IO.userError "healthy continuation was refused")
    | .ok accepted => pure accepted
  let rawHealthy ← if rawControl then
    IO.ofExcept (rawHealthyControl (← healthyTrace.get).reverse healthyBefore healthyRequest received healthyAccepted)
    else pure false
  if rawControl && !rawHealthy then throw (IO.userError "raw healthy preparation disagrees")
  retained.set healthyAccepted.after
  writeSessionResponse output (← sessionSuccess notes counts healthyJson (← healthyTrace.get).reverse (← rounds.get)
    (← noteRounds.get) healthyBefore healthyAccepted
      (healthyEquality healthyAccepted.after ++ if rawControl then [("pureRawPrepared", toJson rawHealthy)] else []))
  if resetAfterHealthy then retained.set healthyInitial
  let (followupJson, followupRequest) ← readSessionRequest reader
  if followupRequest.id = poisonRequest.id || followupRequest.id = healthyRequest.id ||
      followupRequest.job = poisonRequest.job || followupRequest.job = healthyRequest.job then
    throw (IO.userError "followup repeats a prior invocation")
  let followupTrace ← IO.mkRef []
  rounds.set #[]
  noteRounds.set #[]
  let followupBefore ← retained.get
  let followupResult ← (sessionStep sha blake history notes followupTrace rounds noteRounds followupBefore nextReceived nextReceipts followupRequest).run
  let resetApplied := resetAfterHealthy && sameStateFields healthyInitial followupBefore
  match followupResult with
  | .error refusal =>
      writeSessionResponse output (← sessionRefusal notes followupJson (← followupTrace.get).reverse (← rounds.get)
        (← noteRounds.get) followupBefore
        [("scheme", toJson "State.fields"), ("consumedInstalled", toJson false),
          ("resetAfterHealthy", toJson resetApplied)] refusal)
      if resetAfterHealthy then requireSessionEnd reader
      else throw (IO.userError "followup continuation was refused")
  | .ok followupAccepted =>
      let consumed := sameStateFields healthyAccepted.after followupAccepted.prepared.before &&
        sameStateFields healthyAccepted.after followupBefore
      retained.set followupAccepted.after
      writeSessionResponse output (← sessionSuccess notes counts followupJson (← followupTrace.get).reverse (← rounds.get)
        (← noteRounds.get) followupBefore followupAccepted
        [("scheme", toJson "State.fields"), ("consumedInstalled", toJson consumed),
          ("installed", toJson (!(sameStateFields followupBefore followupAccepted.after)))])
      requireSessionEnd reader

private def equihashFailure : ConcreteEquihash.Refusal → Refusal
  | .unsupportedProfile | .header (.verifier .unsupportedProfile) => plain ("capability", "equihash-profile")
  | .association => plain ("association", "equihash-header")
  | .invalidSolution => plain ("header", "equihash-solution")
  | .nativeDisagreement => plain ("provider", "equihash-disagreement")
  | .header (.verifier .budget) => plain ("resource", "equihash-budget")
  | .header (.framing _) | .header (.verifier .fixedHeaderLength) => plain ("source", "equihash-framing")
  | .genesis _ => plain ("initialize", "genesis-receipt-or-profile")

private def localHeaderFailure : LocalHeader.Error → Refusal
  | .association => plain ("association", "local-header")
  | .equihash e => equihashFailure e
  | .proofOfWork => plain ("header", "proof-of-work")
  | .merkle => plain ("prepare", "transaction-root")
  | .mutated => plain ("header", "merkle-mutation")
  | .projection e => projectionFailure e
  | .genesis e => { failure := ("initialize", "local-genesis"), detail := some (.str (Protocol.rejectName e)) }

private def localGenesis (profile : Zcash.Network.Historical.Profile) (raw : ByteArray) : Except Refusal State :=
  (LocalHeader.initializeGenesis profile raw).mapError localHeaderFailure

private def readGenesisRaw (path : System.FilePath) : IO ByteArray := do
  let raw ← IO.FS.withFile path .read (fun file => file.read (maxBackingBytes + 1).toUSize)
  if raw.size > maxBackingBytes then throw (IO.userError "resource: equihash-genesis-size")
  return raw

private def readCheckedGenesis (path : System.FilePath) (original : Option System.FilePath := none)
    (localHeader : Bool := false) (config : Option ExecutionConfig := none) :
    IO (State × Json) :=
  IO.FS.withFile path .read fun handle => do
    let reader ← Frames.Reader.ofStream (IO.FS.Stream.ofHandle handle) Protocol.maxFrameBytes
    let some line ← ioResult (← reader.readFrame) | throw (IO.userError "missing initialization")
    let response ← match original with
      | none =>
        if localHeader then throw (IO.userError "initialize: original genesis required")
        pure (Protocol.processLine .cold line)
      | some rawPath => do
        let result ← if localHeader then do
          let profile ← match Protocol.decodeProfileLine line with
            | .ok row => pure row
            | .error (.malformed detail) => throw (IO.userError detail)
          if let some selected := config then
            if let .error error := selected.checkProfile profile then
              throw (IO.userError ("configuration: " ++ error.message))
          pure (localGenesis profile (← readGenesisRaw rawPath))
        else do
          let (profile, block, receipt) ← match Protocol.decodeGenesisLine line with
            | .ok row => pure row
            | .error (.malformed detail) => throw (IO.userError detail)
          pure ((ConcreteEquihash.initializeRaw profile (← readGenesisRaw rawPath) block receipt).mapError equihashFailure)
        let initial ← match result with
          | .ok state => pure state
          | .error reason =>
            let (kind, code) := reason.failure
            throw (IO.userError (kind ++ ": " ++ code ++
              (reason.detail.map (fun detail => ": " ++ detail.compress)).getD ""))
        pure (Protocol.frameResponse (.ready initial none, .initialized initial.height initial.tip, none))
    let (.ready state none, .single reply) := response
      | throw (IO.userError "expected successful initialization")
    unless (reply.getObjValAs? String "outcome").toOption == some "initialized" do
      throw (IO.userError "unexpected initialization reply")
    requireSessionEnd reader
    return (state, reply)

private def fullState (state : State) : IO Json := do
  return Json.mkObj [("snapshot", ← snapshotJson state), ("modern", Protocol.modernSnapshot state),
    ("saplingActive", toJson state.sapling.active), ("nsmRaw", toJson state.nsmValueBalance)]

-- The original staged SHA requests alone supply the finite SHA interpretation.
-- There is no BLAKE table in the local replay.
private def observedSha (trace : List Json) : Except String Zcash.Primitives.Sha256.Interpretation := do
  let mut table : List (ByteArray × Zcash.Primitives.Sha256.Digest) := []
  for batch in trace do
    for row in (← batch.getObjValAs? (List Json) "replies") do
      if (row.getObjVal? "personalization").isOk then continue
      let input ← Zcash.Runtime.LegacyIdentity.decodeHex (← row.getObjVal? "input")
      let digest ← Zcash.Runtime.LegacyIdentity.decodeHex (← row.getObjVal? "digest")
      if h : digest.size = 32 then
        if table.any (fun pair => pair.1 == input && pair.2.val != digest) then throw "conflicting SHA replies"
        table := (input, ⟨digest, h⟩) :: table
      else throw "bad SHA width"
  return fun input => ((table.find? fun pair => pair.1 == input).map Prod.snd).getD
    Zcash.Primitives.Blake2b256.zero

-- The checkpoint is deliberately after both the replay action and publication.
-- Passing the clock explicitly permits a deterministic ordering control.
private def completeTimed {α β : Type} (clock : IO Nat) (started : Nat)
    (replay : IO α) (publish : α → IO β) : IO (α × β × Nat) := do
  let checked ← replay
  let installed ← publish checked
  let stopped ← clock
  pure (checked, installed, stopped - started)

-- Only the concrete actors select a signature gate.
private abbrev SignatureCheck := Json → MixedBlockValidation.Prepared → MixedBlockValidation.ReceiptMode →
  List Job → List Receipt → Json × Except (Option Job × Refusal) Unit

/-- Associations and coinbase authorizations precede recovery. A signature
    or Item refusal belonging to a later transaction cannot vouch for a
    preceding positive recovery. Save that refusal until the gate succeeds. -/
private def checkSignatures (finalize : Json) (scope : MixedBlockValidation.Prepared)
    (mode : MixedBlockValidation.ReceiptMode) (jobs : List Job)
    (redPallas redJubjub : Option SignatureCheck) (readback jubjubReadback : Option (IO.Ref Json))
    (keys : Bool) (rows : List Zcash.Primitives.Historical.Receipt) : Transport (Option Refusal) := do
  let mut later : Option (Nat × Refusal) := none
  for (check, out) in [(redPallas, readback), (redJubjub, jubjubReadback)] do
    if let (some check, some out) := (check, out) then
      let (items, decision) := check finalize scope mode jobs rows
      liftM (out.set items : IO Unit)
      if let .error (owner, reason) := decision then
        let some job := owner | throw reason
        unless keys && job.txIndex > 0 && rows.any (fun r => r.ok &&
            (r.job.kind == .coinbaseRecovery || r.job.kind == .ironwoodCoinbaseRecovery)) do
          throw reason
        -- Within one transaction Sapling precedes the Action jobs.
        if later.all (fun x => job.txIndex ≤ x.1) then later := some (job.txIndex, reason)
  if later.isSome then
    -- Deferral bypasses ordinary completion. A skipped recovery gate on a
    -- malformed prefix is not permission to blame the later transaction.
    let p := scope.prepared
    unless exactFailedPrefix p jobs rows || (completeReceipts p jobs rows 0).isOk do
      throw (validationFailure (.completion .receipt))
  return later.map Prod.snd

private abbrev Admission := (scope : MixedBlockValidation.Prepared) ×
  Option (MixedBlockValidation.SproutReady scope) × List Job × List Receipt

private def jobJson (job : Job) : Json := Protocol.jobJson job

private def withLocalJob (job : Job) (owner : String) (reason : Refusal) : Refusal :=
  let fields := match reason.detail with
    | none => []
    | some (.obj fields) => fields.toList
    | some detail => [("reason", detail)]
  { reason with
    ordinal := some job.txIndex
    detail := some (Json.mkObj (("job", jobJson job) :: ("owner", .str owner) :: fields)) }

/-- Invalid original ciphertext is a candidate failure. A source or
interpreter contract error is not a negative cryptographic observation. -/
private def stateFailure (error : LocalState.Error) : Refusal :=
  let stopped (pool : String) (index : Nat) (operation : Option String) (calls : Nat) :=
    let detail := Json.mkObj [("pool", .str pool), ("index", toJson index),
      ("operation", toJson operation), ("completedCalls", toJson calls)]
    let kind := match error.validation with
      | .completion .nativeInvalid => "complete"
      | _ => "operational"
    { failure := (kind, "local-coinbase-recovery"), ordinal := some 0, detail := some detail : Refusal }
  match error with
  | .sapling _ (.note i stop) => stopped "sapling" i stop.operation stop.calls.length
  | .ironwood _ (.note i stop) => stopped "ironwood" i stop.operation stop.calls.length
  | .orchard job (.note i stop) =>
    withLocalJob job "orchardRecovery" (stopped "orchard" i stop.operation stop.calls.length)
  | .orchard job .source => withLocalJob job "orchardRecovery" (plain ("association", "local-state-source"))
  | .header job e => withLocalJob job "header" (localHeaderFailure e)
  | .scripts job (.script _ failure input) => withLocalJob job "scripts" {
      failure := ("script", "evaluation"), detail := some (Json.mkObj [
        ("input", toJson input.index), ("failure", .str (reprStr failure)),
        ("events", .arr (input.events.toArray.map ScriptBackend.eventJson)),
        ("signing", .arr (input.signing.toArray.map ScriptBackend.eventJson))]) }
  | .scripts job _ => withLocalJob job "scripts" (validationFailure error.validation)
  | .commitment job _ => withLocalJob job "commitment" (validationFailure error.validation)
  | .sapling .. | .ironwood .. | .localAssociation _ => plain ("association", "local-state-source")
  | _ => validationFailure error.validation

private def guardStateAuthorization (state : Option (List Receipt → Bool))
    (signatures : Option (List Receipt → Transport (Option Refusal))) :
    Option (List Receipt → Transport (Option Refusal)) :=
  match state with
  | none => signatures
  | some guard => some fun checked =>
    if guard checked then
      match signatures with
      | none => pure none
      | some check => check checked
    else pure (some (plain ("association", "local-state-enrichment")))

private structure HistoryWire where
  finalize : Json
  joinSplitSignatures : Option JoinSplitPlan.LocalSignatureMode
  localEquihash : Bool
  sproutGroth16 : JoinSplitPlan.Groth16Route
  sproutPhgr : JoinSplitPlan.PhgrRoute := .native

private def HistoryWire.proofRoute (wire : HistoryWire) : JoinSplitPlan.ProofRoute :=
  ⟨wire.sproutGroth16, wire.sproutPhgr⟩

private def HistoryWire.configured (config : ExecutionConfig) (keys : JoinSplitProofs.CoveredKeys config)
    (finalize : Json) : HistoryWire :=
  ⟨finalize, some config.signatureMode, false, keys.route.groth16, keys.route.phgr⟩

private def HistoryWire.decode (wire : HistoryWire) :=
  JoinSplitSignatures.decode wire.joinSplitSignatures wire.finalize.compress

private def HistoryWire.jobs (wire : HistoryWire) (jobs : List Job) : List Job :=
  wire.proofRoute.wireJobs (JoinSplitSignatures.wireJobs wire.joinSplitSignatures jobs)

private def residualFailure (expected received : Option Job) : Refusal :=
  { failure := ("association", "local-state-residual"),
    ordinal := (expected.or received).map (·.txIndex),
    detail := some (Json.mkObj [
      ("expectedJob", (expected.map jobJson).getD .null),
      ("receivedJob", (received.map jobJson).getD .null)]) }

-- Record the first mismatched occurrence before either standalone
-- authorizer restores its local slots. A properly bound terminal native
-- refusal ends the external prefix, but cannot conceal surplus rows.
private def checkResidualJobs : List Job → List Receipt → Except Refusal Unit
  | [], [] => .ok ()
  | [], r :: _ => .error (residualFailure none (some r.job))
  | j :: _, [] => .error (residualFailure (some j) none)
  | j :: js, r :: rs =>
    if j ≠ r.job then .error (residualFailure (some j) (some r.job))
    else if r.ok then checkResidualJobs js rs
    else match rs with
      | [] => .ok ()
      | extra :: _ => .error (residualFailure none (some extra.job))

private def HistoryWire.equihash (wire : HistoryWire) (scope : Except Refusal MixedBlockValidation.Prepared)
    (decoded : Protocol.Decode (List Receipt)) :=
  if wire.localEquihash then
    match decoded with
    | .ok rows => scope.toOption.map (fun p => ConcreteEquihash.checkCandidate p rows)
    | .error _ => none
  else none

private def HistoryWire.rows (wire : HistoryWire) (scope : MixedBlockValidation.Prepared)
    (jobs : List Job) (original : List Receipt) : Except Refusal (List Receipt) := do
  let proofJobs := JoinSplitSignatures.wireJobs wire.joinSplitSignatures jobs
  let rows ← (wire.proofRoute.normalize scope proofJobs original).mapError
    (validationFailure ∘ MixedBlockValidation.Error.joinSplitInputs)
  match wire.joinSplitSignatures with
  | none => .ok rows
  | some mode => (MixedBlockValidation.localSignatureReceipts mode scope rows jobs).mapError validationFailure

private def historyReceiptMode (route : LocalRoute) : MixedBlockValidation.ReceiptMode :=
  (route.map (·.1.mode)).getD .native

private abbrev HistorySchedule (route : LocalRoute) :=
  (scope : MixedBlockValidation.Prepared) × ReadyFor route scope × List Job

private def scheduleHistory (route : LocalRoute) (state : LocalState.Mode)
    (preparation : Except Refusal MixedBlockValidation.Prepared) : Except Refusal (HistorySchedule route) := do
  let scope ← preparation
  let token ← preauthorize scope route
  let plan : LocalState.Plan := ⟨state, historyReceiptMode route, scope⟩
  return ⟨scope, token, if state.enabled then plan.residualJobs else plan.jobs⟩

private structure HistoryAdmission (route : LocalRoute) (state : LocalState.Mode) where
  admitted : Admission
  token : ReadyFor route admitted.1
  packet : Option (LocalState.Materialized ⟨state, historyReceiptMode route, admitted.1⟩)

private def prepareHistorySprout (localSprout : Bool) (state : LocalState.Mode)
    (scope : MixedBlockValidation.Prepared) : Except Refusal (Option (MixedBlockValidation.SproutReady scope)) :=
  if localSprout && !state.trees then
    some <$> (MixedBlockValidation.prepareSprout scope).mapError validationFailure
  else .ok none

private def admitHistory {route : LocalRoute} (wire : HistoryWire) (state : LocalState.Mode)
    (localSprout : Bool) (scheduled : Except Refusal (HistorySchedule route))
    (decoded : Protocol.Decode (List Receipt)) (equihash : Option (Except ConcreteEquihash.Refusal Unit)) :
    Except Refusal (HistoryAdmission route state) := do
  let ⟨scope, token, jobs⟩ ← scheduled
  let .ok original := decoded
    | throw (plain ("provider", "equihash-receipt"))
  if let some (.error error) := equihash then throw (equihashFailure error)
  let ready ← prepareHistorySprout localSprout state scope
  let rows ← wire.rows scope jobs original
  if !state.enabled then return ⟨⟨scope, ready, jobs, rows⟩, token, none⟩
  let plan : LocalState.Plan := ⟨state, historyReceiptMode route, scope⟩
  let packet ← (StateOperations.collect plan rows).mapError stateFailure
  let sprout := if state.trees then packet.produced.sprout else ready
  return ⟨⟨scope, sprout, plan.jobs, packet.receipts⟩, token, some packet⟩

private def admitCoveredHistory {route : LocalRoute} (wire : HistoryWire) (state : LocalState.Mode)
    (scheduled : Except Refusal (HistorySchedule route))
    (decoded : Protocol.Decode (List Receipt)) : Except Refusal (HistoryAdmission route state) := do
  let entry ← scheduled
  let rows ← decoded.mapError fun
    | .malformed why => { failure := ("provider", "receipt-envelope"), detail := some (.str why) }
  checkResidualJobs (wire.jobs entry.2.2) rows
  admitHistory wire state true scheduled decoded none

-- This branch has no Script capture, native tree allocation, or native
-- history transport. The common staged interpreter checks the already
-- normalized Script transcript and recomputes its reached signing requests
-- with the same concrete BLAKE primitive as every other staged digest.
private def finishCovered {route : LocalRoute} {state : LocalState.Mode}
    (job : Nat) (entry : HistoryAdmission route state) :
    Transport (FinishedBy (route.map Prod.fst)) := do
  let scope := entry.admitted.1
  let sprout := entry.admitted.2.1
  let jobs := entry.admitted.2.2.1
  let rows := entry.admitted.2.2.2
  let result ← finishSelected
    (pure ∘ ConcreteBlake.exchange)
    (fun call req => pure (ConcreteBlake.historyExchange call req))
    (pure ∘ ConcreteSinsemilla.exchange)
    (pure ∘ ConcretePedersen.exchange)
    job job scope rows sprout route entry.token
  let failure := fun error =>
    let reason := validationFailure error
    match error, rows.getLast? with
    | .completion .nativeInvalid, some row =>
      if !row.ok && exactFailedPrefix scope.prepared jobs rows then
        withLocalJob row.job "residual" { reason with detail := some (Json.mkObj [
          ("nativeCode", toJson (Protocol.nativeCodeJson row.code))]) }
      else reason
    | .completion .amount, _ => {reason with detail := some (installedAmountWitness scope)}
    | _, _ => reason
  liftRefusal (result.mapError fun error => {failure error with fromCompletion := true})

private structure HistoryAccess where
  redPallas : Option SignatureCheck
  redJubjub : Option SignatureCheck
  readback : Option (IO.Ref Json)
  jubjubReadback : Option (IO.Ref Json)
  deferForKeys : Bool

private def HistoryAccess.check (access : HistoryAccess) (wire : HistoryWire)
    {route state} (entry : HistoryAdmission route state) :
    Option (List Receipt → Transport (Option Refusal)) :=
  let a := entry.admitted
  let signatures := if access.redPallas.isSome || access.redJubjub.isSome then
    some (checkSignatures wire.finalize a.1 (historyReceiptMode route) a.2.2.1
      access.redPallas access.redJubjub access.readback access.jubjubReadback access.deferForKeys)
    else none
  guardStateAuthorization (entry.packet.map fun p => p.checkEnriched) signatures

private def localStateFields {plan : LocalState.Plan} (packet : LocalState.Materialized plan) :
    List (String × Json) :=
  let describe (pool : String) (index version : Nat) (plaintext : ByteArray) :=
    Json.mkObj [("pool", .str pool), ("index", toJson index), ("version", toJson version),
      ("plaintext", .str (Protocol.hexOfBytes plaintext))]
  let notes := packet.produced.slots.flatMap fun slot =>
    match slot.localResult with
    | some (.sapling result) => result.rows.map fun row =>
        describe "sapling" row.index result.source.version.tag row.note.plaintext
    | some (.ironwood result) => result.rows.map fun row => describe "ironwood" row.index 3 row.note.plaintext
    | some (.orchard result) => result.rows.map fun row =>
        let output := row.note.project row.index
        Json.mkObj [("pool", .str "orchard"), ("index", toJson row.index),
          ("version", toJson output.plaintextVersion), ("plaintext", .str (Protocol.hexOfBytes row.note.plaintext)),
          ("recipient", .str (Protocol.hexOfBytes output.recipient)), ("value", toJson output.value)]
    | _ => []
  let localJobs := packet.produced.slots.filterMap fun slot => if slot.native then none else some slot.job
  ("localStateJobs", Protocol.encodeJobs localJobs) ::
    if plan.mode.recovery || plan.mode.orchardRecovery then [("localCoinbaseNotes", .arr notes.toArray)] else []

private def compareAccepted (accepted pureAccepted : MixedBlockValidation.Accepted) : IO Json := do
  let completion := sameCompletion pureAccepted.completion accepted.completion
  let after := sameStateFields pureAccepted.after accepted.after
  let header := pureAccepted.checked.combined == accepted.checked.combined
  unless completion && after && header do
    throw (IO.userError "pure finish replay differs from staged result")
  pure (Json.mkObj [("status", toJson "ok"), ("completionEqual", toJson completion),
    ("stateEqual", toJson after), ("headerEqual", toJson header)])

private def compareReplay (accepted : MixedBlockValidation.Accepted)
    (direct : Except String MixedBlockValidation.Accepted) : IO Json := do
  compareAccepted accepted (← IO.ofExcept (direct.mapError ("pure finish replay: " ++ ·)))

private structure ReplayInputs where
  recorder : Option SaplingTreePureReplay.Recorder
  localNote : Option Sinsemilla
  localSapling : Option Zcash.Pools.Sapling.NoteTree.Pedersen
  trace : IO.Ref (List Json)
  concrete : Bool
  localSha : Bool
  localSprout : Bool

private def ReplayInputs.configured (recorder : Option SaplingTreePureReplay.Recorder)
    (trace : IO.Ref (List Json)) : ReplayInputs :=
  ⟨recorder, some Zcash.Primitives.Sinsemilla.tree, some Zcash.Primitives.Pedersen.Protocol.tree,
    trace, true, true, true⟩

private def replayJoinSplitSignatures (mode : JoinSplitPlan.LocalSignatureMode)
    (scope : MixedBlockValidation.Prepared) (jobs : List Job)
    (accepted : MixedBlockValidation.Accepted) : IO Unit := do
  let supplied := JoinSplitSignatures.replayReceipts mode accepted.receipts
  let .ok signed := MixedBlockValidation.localSignatureReceipts mode scope supplied jobs
    | throw (IO.userError "pure JoinSplit authorization refused")
  unless signed = accepted.receipts do throw (IO.userError "pure JoinSplit receipts differ")

private def configuredReplayAction (config : ExecutionConfig) (admitted : Except Refusal Admission)
    (result : Except Refusal MixedBlockValidation.Accepted) : IO (Option Json) := do
  match admitted, result with
  | .ok ⟨scope, _, jobs, _⟩, .ok accepted =>
    unless ScriptLocal.combined.check accepted.receipts do throw (IO.userError "pure Script primitive disagreement")
    replayJoinSplitSignatures config.signatureMode scope jobs accepted
    return none
  | _, .error _ => return some (Json.mkObj [("status", toJson "staged-refused")])
  | _, _ => return none

private def replayLocal (route : LocalAuthorization) (inputs : ReplayInputs) (before : State)
    (cursor : Cursor) (received : Nat) (a : Admission) (finished : route.Evidence) :
    IO (route.Evidence × Json) := do
  let some recorder := inputs.recorder | throw (IO.userError "missing local authorization recorder")
  let (observed, sinsemilla, pedersen) ← IO.ofExcept (← SaplingTreePureReplay.selectedInputs recorder
    inputs.localNote inputs.localSapling)
  let hash := if inputs.concrete then Zcash.Primitives.Blake2b256.Model.hash else observed
  let ⟨scope, sprout⟩ ← if inputs.concrete then do
    let sha ← if inputs.localSha then pure Zcash.Primitives.Sha256.hash else
      IO.ofExcept (observedSha (← inputs.trace.get))
    let scope ← IO.ofExcept ((MixedBlockValidation.prepare sha hash before cursor received).mapError
      fun _ => "local authorization original-byte preparation refused")
    let ready ← if inputs.localSprout then some <$> IO.ofExcept ((MixedBlockValidation.prepareSprout scope).mapError
        fun _ => "local authorization original-byte Sprout preparation refused") else pure none
    pure (⟨scope, ready⟩ : (scope : MixedBlockValidation.Prepared) × Option (MixedBlockValidation.SproutReady scope))
  else pure ⟨a.1, a.2.1⟩
  let accepted := route.accepted finished
  let pureFinished ← IO.ofExcept ((route.replay hash sinsemilla pedersen scope accepted.receipts sprout).mapError
    ("pure finish replay: " ++ ·))
  let observation ← compareAccepted accepted (route.accepted pureFinished)
  pure (pureFinished, observation)

private structure HistoryStep (route : Option LocalAuthorization) where
  staged : Except Refusal (FinishedBy route)
  replayed : Option (FinishedBy route)
  pureFinish : Option Json
  published : State
  elapsed : Nat
  total : Option Nat

/-- This is the actor's state boundary. Keep the staged typed authorization
and the selected replay result until after the installed state is fixed. -/
private def checkedHistoryStep (route : Option LocalAuthorization) (before : State)
    (cursor : Cursor) (received started : Nat) (inputs : ReplayInputs)
    (admitted : Except Refusal Admission) (finish : Transport (FinishedBy route))
    (otherReplay : Except Refusal MixedBlockValidation.Accepted → IO (Option Json)) :
    IO (HistoryStep route) := do
  let staged ← match admitted with
    | .error e => pure (.error e)
    | .ok _ => finish.run
  let elapsed := (← IO.monoNanosNow) - started
  let result := staged.map FinishedBy.accepted
  let replay := do
    let observation ← otherReplay result
    let selected : (selection : Option LocalAuthorization) → Except Refusal (FinishedBy selection) →
        IO (Option (FinishedBy selection) × Option Json)
      | some auth, .ok out => do
        let .ok a := admitted | pure (none, observation)
        let (direct, compared) ← replayLocal auth inputs before cursor received a out
        pure (some direct, some compared)
      | _, _ => pure (none, observation)
    selected route staged
  let publish : Option (FinishedBy route) × Option Json → IO State :=
    fun _ => pure (MixedBlockValidation.publishState before result)
  let ((direct, observation), installed, total) ← if inputs.localSha then do
      let (replayed, installed, total) ← completeTimed IO.monoNanosNow started replay publish
      pure (replayed, installed, some total)
    else do
      let replayed ← replay
      pure (replayed, ← publish replayed, none)
  pure ⟨staged, direct, observation, installed, elapsed, total⟩

private def coveredHistoryStep {route : LocalRoute} {state : LocalState.Mode}
    (before : State) (cursor : Cursor) (received started job : Nat) (inputs : ReplayInputs)
    (admission : Except Refusal (HistoryAdmission route state))
    (otherReplay : Except Refusal MixedBlockValidation.Accepted → IO (Option Json)) :
    IO (HistoryStep (route.map Prod.fst)) :=
  checkedHistoryStep (route.map Prod.fst) before cursor received started inputs
    (admission.map HistoryAdmission.admitted)
    (match admission with | .error e => throw e | .ok entry => finishCovered job entry)
    otherReplay

private def configuredHistoryStep {route : LocalRoute} {state : LocalState.Mode}
    (config : ExecutionConfig) (before : State) (cursor : Cursor) (received started job : Nat)
    (recorder : Option SaplingTreePureReplay.Recorder) (trace : IO.Ref (List Json))
    (admission : Except Refusal (HistoryAdmission route state)) :
    IO (HistoryStep (route.map Prod.fst)) :=
  coveredHistoryStep before cursor received started job (ReplayInputs.configured recorder trace) admission
    (configuredReplayAction config (admission.map HistoryAdmission.admitted))

/-- Bounded live raw history. Only genesis can enter externally; every other
state is the publication result of this actor's raw prepare/checked finish. -/
private def serveCheckedHistory (sha blake : String) (history : History.Backend) (notes : TreeBackends)
    (genesis : System.FilePath) (mode : String) (audit : List Nat) (inventory : Bool)
    (redPallas : Option SignatureCheck := none) (localNotes : Option LocalNotes := none)
    (redJubjub : Option SignatureCheck := none) (localEquihash : Option System.FilePath := none)
    (localSapling : Option LocalSapling := none) (localKeys : Option (String × LocalRecoveryKeys) := none)
    (profile : ScriptLocal.Profile := {}) (localSprout : Bool := false)
    (joinSplitSignatures : Option JoinSplitPlan.LocalSignatureMode := none)
    (compareSaplingProofs : Bool := false) (localAuth : Option LocalAuthorization := none)
    (stateMode : LocalState.Mode := {}) (sproutGroth16 : JoinSplitPlan.Groth16Route := .native)
    (sproutPhgr : JoinSplitPlan.PhgrRoute := .native)
    (selected : Option ((config : ExecutionConfig) × JoinSplitProofs.CoveredKeys config) := none)
    (initialized : Option (State × Json) := none) : IO Unit := do
  let config := selected.map Sigma.fst
  let stateMode := if config.isSome then AuthorizationMode.covered.state else stateMode
  let covered := stateMode.verdicts
  let localSha := covered || mode == "--concrete-sha-history"
  let concrete := localSha || mode == "--concrete-blake-history"
  let paired := !audit.isEmpty
  let script := profile.enabled || mode == "--script-history" || (concrete && paired)
  let ironwood := mode == "--ironwood-history"
  let recoveryReplay := mode == "--sapling-recovery-history"
  let recovery := recoveryReplay || localSapling.isSome || localKeys.isSome || stateMode.recovery
  let tree := mode == "--sapling-tree-history" || concrete || paired || redJubjub.isSome || localSapling.isSome ||
    localAuth.isSome
  let receiptMode := (localAuth.map (·.mode)).getD .native
  let actionMode := localAuth.bind (·.actionMode)
  let observe := fun s => stateJson s (mode == "--sapling-history" || tree) ironwood tree inventory
  let pureSelection ← if mode == "--sapling-tree-history" || recoveryReplay then IO.getEnv "ZPOON_SAPLING_PURE_REPLAY" else pure none
  let selection := config.toList.flatMap (fun selected =>
    [("executionProfile", .str selected.name), ("joinSplitSignatureDeployment", .str selected.deploymentName)]) ++
    (if localEquihash.isSome then [("equihashMode", toJson "local")] else []) ++
    (if stateMode.trees then [("treeOperations", toJson "local")] else []) ++
    (if stateMode.recovery then [("coinbaseRecovery", toJson "local")] else []) ++
    (if stateMode.orchardRecovery then [("orchardRecovery", .str "local")] else []) ++
    (if covered then [("verdicts", .str "local")] else []) ++
    (if profile.enabled then [("scriptMode", toJson profile.name)] else []) ++
    (if localSprout then [("sproutMode", toJson "local")] else []) ++
    (joinSplitSignatures.toList.map (fun mode => ("joinSplitSignatureMode", toJson (JoinSplitSignatures.name mode)))) ++
    JoinSplitProofs.fields sproutGroth16.mode ++ JoinSplitProofs.phgrFields sproutPhgr.mode ++
    (if redJubjub.isSome then [("saplingSignatureMode", toJson "local-redjubjub")] else []) ++
    (if receiptMode.localSapling then [("saplingProofMode", toJson "local-sapling")]
      else if compareSaplingProofs then [("saplingProofMode", toJson "local-groth16-with-native-combined-batch")] else []) ++
    (actionMode.toList.map (fun mode => ("ironwoodProofMode", toJson mode))) ++
    (if localNotes.isSome then [("noteMode", toJson "local-sinsemilla")] else []) ++
    (if localSapling.isSome then [("saplingTreeMode", toJson "local-pedersen"),
      ("saplingRecoveryMode", toJson "local-pedersen")] else []) ++
    (localKeys.toList.map (fun route => ("recoveryKeyMode", toJson route.1))) ++
    (if concrete || paired then
      [("blakeMode", toJson (if concrete then "local" else "native")), ("auditHeights", toJson audit)] ++
        (if localSha then [("shaMode", toJson "local")] else [])
    else [])
  let reader ← Frames.Reader.ofStream (← IO.getStdin) (maxLineBytes + Protocol.maxFrameBytes)
  let output ← IO.getStdout
  let (initial, reply) ← match initialized with
    | some started => pure started
    | none => readCheckedGenesis genesis localEquihash covered config
  if localSprout && !ConcreteSprout.checkProfile initial.profile then
    throw (IO.userError "initialize: sprout-empty-tree")
  if localSapling.any (fun route => !route.checkProfile initial.profile) then
    throw (IO.userError "initialize: sapling-empty-tree")
  let mut state := initial
  writeSessionResponse output (Json.mkObj <| selection ++ [
    ("initialization", reply), ("installed", observe state), ("modern", Protocol.modernSnapshot state)])
  let mut job := 0
  for _ in [:1024] do
    let some line ← ioResult (← reader.readFrame) | return ()
    let frame ← ioResult (Json.parse line)
    let object ← ioResult (frame.getObj?)
    -- Read only the published state. This consumes a frame, not a validation job.
    if concrete && !paired && object.size == 1 &&
        (frame.getObjValAs? String "command").toOption == some "snapshot" then
      writeSessionResponse output (← fullState state)
      continue
    job := job + 1
    let challenge := if script && !covered then
        (frame.getObjValAs? String "challenge").toOption else none
    unless object.size == (if challenge.isSome then 4 else 3) do
      throw (IO.userError "invalid raw history frame fields")
    let request ← ioResult (frame.getObjVal? "request")
    let source ← ioResult ((decode request).mapError fun (_, code) => code)
    let received ← ioResult (frame.getObjValAs? Nat "receivedAt")
    unless source.job == job && source.parentRoot.isNone && received < 2 ^ 64 &&
        source.cursor.position == 0 && source.cursor.limit == source.cursor.bytes.size do
      throw (IO.userError "raw history requires an exact original block and fresh sequential job")
    let finalize ← ioResult (frame.getObjVal? "finalize")
    let wire : HistoryWire := match selected with
      | some ⟨config, keys⟩ => HistoryWire.configured config keys finalize
      | none => ⟨finalize, joinSplitSignatures, !covered && localEquihash.isSome, sproutGroth16, sproutPhgr⟩
    let finalizeDecode := if covered then JoinSplitSignatures.decodeJson wire.joinSplitSignatures finalize else wire.decode
    if let .error (.malformed reason) := finalizeDecode then
      unless covered || wire.localEquihash do throw (IO.userError reason)
    let before := state
    let selected := audit.contains (before.height + 1)
    let started ← IO.monoNanosNow
    let trace ← IO.mkRef []
    let saplingTrace ← IO.mkRef []
    let exchange := fun (batch : List Zcash.Primitives.Blake2b256.Batch.Request) =>
      if covered then pure (ConcreteBlake.exchange batch) else
        exchangeInto blake (if (batch.head?.bind (·.signingRequest)).isSome then saplingTrace else trace) batch concrete
    let rounds ← IO.mkRef #[]
    let noteRounds ← IO.mkRef #[]
    notes.saplingTrace.set #[]
    let preparation ← if covered then
      (·.mapError validationFailure) <$> prepareLocal source.job before source.cursor received
    else if localSha then
      (do
        let result ← ConcreteSha.prepareObservedM (pure ∘ LegacyIdentity.batchJson) (recordSha trace challenge)
          exchange source.job before source.cursor received
        liftRefusal (result.mapError validationFailure) : Transport _).run
    else (sessionPrepareWith (shaExchange sha trace) exchange before received source).run
    let preparation := guardPreparation config preparation
    let scriptReport ← if script && !covered then some <$> IO.mkRef Json.null else pure none
    let localRecovery ← (if covered then none else localSapling).mapM (fun route => do
      let out ← IO.mkRef #[]
      pure (route, out))
    let keyRecovery ← localKeys.mapM (fun route => do
      let out ← IO.mkRef (#[], #[])
      pure (route.2, out))
    let replay ← if localKeys.isSome || localSapling.isSome || localNotes.isSome || redPallas.isSome ||
        redJubjub.isSome || localAuth.isSome || localSha || profile.enabled || (concrete && selected) || pureSelection == some "all" ||
        (joinSplitSignatures.isSome && preparation.toOption.any (fun scope => scope.prepared.sproutCommitments != 0)) ||
        (localSprout && preparation.toOption.any (fun scope => scope.prepared.sproutCommitments != 0)) ||
          (pureSelection.map (fun ids => (ids.splitOn ",").contains source.id)).getD false then
      some <$> SaplingTreePureReplay.create
    else pure none
    let readback ← redPallas.mapM fun _ => IO.mkRef (Json.arr #[])
    let jubjubReadback ← redJubjub.mapM fun _ => IO.mkRef (Json.arr #[])
    let localOutput ← if localAuth.isSome then some <$> IO.mkRef ({} : AuthorizationReadback) else pure none
    let localReadback := localAuth.bind fun route => localOutput.map (route, ·)
    let equihashCheck := wire.equihash preparation finalizeDecode
    let scheduled := scheduleHistory localReadback stateMode preparation
    let admission := if covered then admitCoveredHistory wire stateMode scheduled finalizeDecode
      else admitHistory wire stateMode localSprout scheduled finalizeDecode equihashCheck
    let admitted := admission.map HistoryAdmission.admitted
    let access : HistoryAccess := ⟨redPallas, redJubjub, readback, jubjubReadback, localKeys.isSome⟩
    let stage : Transport (FinishedBy (localReadback.map Prod.fst)) := match admission with
      | .error e => throw e
      | .ok entry =>
        let a := entry.admitted
        finish history notes rounds noteRounds exchange source.job a.1 a.2.2.1 a.2.2.2 challenge scriptReport replay
          concrete localSha (access.check wire entry) localNotes localRecovery keyRecovery profile a.2.1 localReadback entry.token
    let replayAction (result : Except Refusal MixedBlockValidation.Accepted) : IO (Option Json) := do
      match replay, admitted, result with
      | some recorder, .ok ⟨scope, sprout, jobs, _⟩, .ok accepted =>
        unless profile.check accepted.receipts do throw (IO.userError "pure Script primitive disagreement")
        for (check, name) in [(redPallas, "RedPallas"), (redJubjub, "RedJubjub")] do
          if let some check := check then
            let .ok () := (check finalize scope receiptMode jobs accepted.receipts).2
              | throw (IO.userError s!"pure {name} authorization refused")
        if let some (route, out) := keyRecovery then
          let (recovered, observation) := route scope accepted.receipts receiptMode
          unless recovered.isOk && observation == (← out.get) do
            throw (IO.userError "pure key recovery differs from staged result")
        else if let some (route, out) := localRecovery then
          let (recovered, observation) := route.recover scope accepted.receipts
          unless recovered.isOk && observation == (← out.get) do
            throw (IO.userError "pure Sapling recovery differs from staged result")
        -- Recompute the authorization on the enriched receipts, then run
        -- the selected pure validator, including its original-cursor checks.
        if let some mode := joinSplitSignatures then replayJoinSplitSignatures mode scope jobs accepted
        if localAuth.isSome then return none
        let compareResult := compareReplay accepted
        if let some ready := sprout then
          let (hash, sinsemilla, pedersen) ← IO.ofExcept (← SaplingTreePureReplay.selectedInputs recorder
            (localNotes.map (·.meaning)) (localSapling.map (·.meaning)))
          let hash := if concrete then Zcash.Primitives.Blake2b256.Model.hash else hash
          let checked ← compareResult ((MixedBlockValidation.finishSprout hash sinsemilla pedersen scope ready
            accepted.receipts).mapError fun _ => "local Sprout finisher refused")
          if !concrete || joinSplitSignatures.isNone then return some checked
        let direct ← if localNotes.isSome || localSapling.isSome then do
          let (hash, sinsemilla, pedersen) ← IO.ofExcept (← SaplingTreePureReplay.selectedInputs recorder
            (localNotes.map (·.meaning)) (localSapling.map (·.meaning)))
          if localSha then
            pure ((ConcreteSha.validateExact sinsemilla pedersen before source.cursor received
              (fun _ => accepted.receipts)).mapError fun _ => "local SHA finisher refused")
          else if concrete then
            let interpreted ← IO.ofExcept (observedSha (← trace.get))
            pure ((ConcreteBlake.validateExact interpreted sinsemilla pedersen before source.cursor received
              (fun _ => accepted.receipts)).mapError fun _ => "local BLAKE finisher refused")
          else
            pure ((MixedBlockValidation.finish hash sinsemilla pedersen scope accepted.receipts).mapError
              fun _ => "local tree finisher refused")
        else if localSha then
          SaplingTreePureReplay.shaExact recorder before source.cursor received accepted.receipts
        else if concrete then do
          let interpreted ← IO.ofExcept (observedSha (← trace.get))
          SaplingTreePureReplay.concreteExact recorder interpreted before source.cursor received accepted.receipts
        else do
          let attempt ← IO.ofExcept (← SaplingTreePureReplay.replay recorder scope accepted.receipts)
          pure (attempt.mapError fun _ => "pure finisher refused")
        some <$> compareResult direct
      | some recorder, .ok ⟨scope, sprout, _, rows⟩, .error refusal =>
        -- Only this legacy comparison replays a typed rejection from the
        -- finisher. Independent state production and the signature access
        -- guard can refuse before that finisher has recorded any inputs.
        if !refusal.fromCompletion || !recoveryReplay || stateMode.recovery || localAuth.isSome ||
            localSapling.isSome || localKeys.isSome || sprout.isSome then
          pure <| some (Json.mkObj [("status", toJson "staged-refused")])
        else do
          -- Recovery failures precede Script evaluation. Use the same input
          -- receipts and require the exact pure failure, not just any refusal.
          let attempt ← IO.ofExcept (← SaplingTreePureReplay.replay recorder scope rows)
          let .error error := attempt | throw (IO.userError "pure finisher accepted rejected recovery")
          let direct := validationFailure error
          unless direct.failure == refusal.failure && direct.detail == refusal.detail &&
              sameStateFields before (MixedBlockValidation.publishState before attempt) do
            throw (IO.userError "pure recovery refusal differs from staged result")
          pure <| some (Json.mkObj [("status", toJson "refused"), ("retained", toJson true),
            ("kind", toJson direct.failure.1), ("code", toJson direct.failure.2)])
      | some _, _, .error _ => pure <| some (Json.mkObj [("status", toJson "staged-refused")])
      | _, _, _ => pure none
    let inputs : ReplayInputs :=
      ⟨replay, localNotes.map (·.meaning), localSapling.map (·.meaning), trace, concrete, localSha, localSprout⟩
    let step ← if let some config := config then
        configuredHistoryStep config before source.cursor received started source.job replay trace admission
      else if covered then
        coveredHistoryStep before source.cursor received started source.job inputs admission replayAction
      else
        checkedHistoryStep (localReadback.map Prod.fst) before source.cursor received started
          inputs admitted stage replayAction
    let result := step.staged.map (FinishedBy.accepted (route := localReadback.map Prod.fst))
    let pureResult := step.pureFinish
    let elapsed := step.elapsed
    let totalValidationNanos := step.total
    state := step.published
    let diagnostics ← if paired then do
        let snapshots ← if selected then
            pure [("fullBefore", ← fullState before), ("fullInstalled", ← fullState state)]
          else pure []
        pure (("stepNanos", toJson elapsed) :: snapshots)
      else pure []
    let timing := match totalValidationNanos with
      | some total => [("totalValidationNanos", toJson total),
          ("timingClassification", toJson (if result.isOk then
            "accepted-replayed-published" else "staged-refused-retained"))]
      | none => []
    let fields := selection ++ diagnostics ++ timing ++ [("request", request), ("provider", toJson "lean-staged"), ("receivedAt", toJson received),
      ("before", observe before), ("installed", observe state), ("modern", Protocol.modernSnapshot state),
      ("preparedJobs", preparation.toOption.map (fun scope => Protocol.encodeJobs scope.prepared.jobs) |>.getD .null),
      ("trace", toJson (← trace.get).reverse), ("historyTrace", .arr (← rounds.get)),
      ("saplingTrace", toJson (← saplingTrace.get).reverse),
      ("noteTreeTrace", .arr (← noteRounds.get))] ++
      (admission.toOption.bind fun entry => entry.packet.map localStateFields).getD [] ++
      (if localAuth.isSome || stateMode.enabled || joinSplitSignatures.isSome || wire.proofRoute.enabled then
        [("receiptJobs", scheduled.toOption.map (fun entry =>
          Protocol.encodeJobs (wire.jobs entry.2.2)) |>.getD .null)]
       else []) ++ policyFields before
    let fields ← if tree then pure (("saplingTreeTrace", .arr (← notes.saplingTrace.get)) :: fields)
      else pure fields
    let fields ← match keyRecovery, localRecovery with
      | some (_, out), _ => do
        let (pedersen, keys) ← out.get
        pure (("saplingRecoveryLocal", .arr pedersen) :: ("recoveryKeysLocal", .arr keys) :: fields)
      | none, some (_, out) => pure (("saplingRecoveryLocal", .arr (← out.get)) :: fields)
      | none, none => pure fields
    let fields ← match readback with
      | some out => pure (("redPallas", ← out.get) :: fields)
      | none => pure fields
    let fields ← match jubjubReadback with
      | some out => pure (("redJubjub", ← out.get) :: fields)
      | none => pure fields
    let fields ← match localReadback with
      | some (_, out) => do
        let observation ← out.get
        let fields := if actionMode.isSome then ("localAction", observation.action) :: fields else fields
        pure (if receiptMode.localSapling then ("localSapling", observation.sapling) :: fields else fields)
      | none => pure fields
    let fields ← match scriptReport with
      | some report => pure (("scriptCheck", ← report.get) :: fields)
      | none => pure fields
    let fields := match equihashCheck with
      | some (.ok ()) => ("equihashCheck", toJson "ok") :: fields
      | some (.error e) => ("equihashCheck", toJson (equihashFailure e).failure.2) :: fields
      | none => fields
    let fields := match pureResult with
      | some observation => ("pureFinish", observation) :: fields
      | none => fields
    let verdict ← match result with
      | .ok accepted => do
        pure <| [("status", toJson "ok")] ++ (← sigopFields (mode == "--sigops-history") accepted) ++
          (if script then [("scriptTrace", ScriptTrace.traceJson accepted.receipts)] else []) ++
          (if covered then [("scriptCheck", Json.mkObj [("staged", .str "ok"), ("pure", .str "ok")])] else []) ++
          (if localSprout then [("sproutCompletion", Protocol.sproutCompletionJson accepted.completion)] else []) ++
          (joinSplitSignatures.toList.map (fun mode =>
            ("joinSplitSignatures", JoinSplitSignatures.observations mode accepted))) ++
          (if sproutGroth16.mode == .native then [] else
            [("sproutGroth16Proofs", JoinSplitProofs.observations accepted)]) ++
          (if sproutPhgr.mode == .native then [] else
            [("sproutPhgrProofs", JoinSplitProofs.phgrObservations accepted)]) ++
          (if recovery then [("saplingRecovered", .arr (accepted.completion.recovered.toArray.map
            Protocol.recoveredJson))] else []) ++
          (if ironwood || localKeys.isSome || stateMode.recovery then [("ironwoodRecovered", .arr (accepted.completion.ironwoodRecovered.toArray.map
            Protocol.recoveredJson))] else []) ++
          (if stateMode.orchardRecovery then [("orchardRecovered", .arr (accepted.completion.orchardRecovered.toArray.map
            Protocol.recoveredJson))] else []) ++ resultFields accepted.commitments accepted.checked.combined
      | .error refusal => pure <| [("status", toJson "refused"), ("kind", toJson refusal.failure.1),
          ("code", toJson refusal.failure.2), ("retained", toJson (sameStateFields before state))] ++
          (if covered || localSprout || joinSplitSignatures.isSome || wire.proofRoute.enabled then
             [("ordinal", toJson refusal.ordinal), ("detail", refusal.detail.getD .null)]
           else if ironwood || recovery || redPallas.isSome || redJubjub.isSome || localAuth.isSome then [("detail", refusal.detail.getD .null)]
           else if scriptReport.isSome then [("ordinal", toJson refusal.ordinal), ("detail", refusal.detail.getD .null)]
           else [])
    writeSessionResponse output (Json.mkObj (fields ++ verdict))
  requireSessionEnd reader

private def usage : IO UInt32 := do
  IO.eprintln "usage: mixed_block_commitments_probe SHA_BATCH BLAKE_BATCH [PARENT_PREFIX RECEIVED_AT [--without-history | FINALIZE_FRAME --note-tree NATIVE] | MODE PREFIX TIME POISON_FINALIZE FINALIZE NEXT_TIME NEXT_FINALIZE --note-tree NATIVE | (--checked-history|--sigops-history|--script-history|--sapling-history|--sapling-tree-history|--sapling-recovery-history|--ironwood-history|--concrete-blake-history|--concrete-sha-history) INITIALIZE --note-tree NATIVE [--local-equihash GENESIS_RAW] [--blake-audit HEIGHTS [--sapling-inventory]]]"
  IO.eprintln "checked history options: [--local-sprout-groth16 | --compare-sprout-groth16] [--local-joinsplit-signature legacy|modern | --compare-joinsplit-signature legacy|modern]"
  return 2

private def checkedHistoryOptions (mode : String) (extra : List String) (localSapling : Bool := false) :
    Option (Option System.FilePath × List Nat × Bool) := do
  let (equihash, extra) := match extra with
    | "--local-equihash" :: raw :: rest => (some (System.FilePath.mk raw), rest)
    | _ => (none, extra)
  match extra with
  | [] => return (equihash, [], false)
  | "--blake-audit" :: heights :: tail =>
    guard (localSapling || mode == "--script-history" || mode == "--concrete-blake-history" || mode == "--concrete-sha-history")
    guard (tail.isEmpty || (mode == "--concrete-blake-history" && tail == ["--sapling-inventory"]))
    return (equihash, ← (heights.splitOn ",").mapM String.toNat?, !tail.isEmpty)
  | _ => none

def run (args : List String) : IO UInt32 := do
  match args with
  | [sha, blake] => serve sha blake none
  | sha :: blake :: options =>
    let history ← History.Backend.create blake
    try
      match options with
      | mode :: genesis :: "--note-tree" :: notePath :: extra =>
          unless mode == "--checked-history" || mode == "--sigops-history" || mode == "--sapling-history" ||
              mode == "--ironwood-history" || mode == "--sapling-tree-history" || mode == "--script-history" ||
              mode == "--sapling-recovery-history" || mode == "--concrete-blake-history" ||
              mode == "--concrete-sha-history" do return ← usage
          let (proofFlags, extra) := extra.partition JoinSplitPlan.Groth16Mode.isFlag
          let some proofMode := JoinSplitPlan.Groth16Mode.select proofFlags | return ← usage
          let some (extra, joinSplitSignatures) := JoinSplitSignatures.options extra | return ← usage
          let some (localEquihash, audit, inventory) := checkedHistoryOptions mode extra | return ← usage
          let sproutGroth16 ← JoinSplitProofs.initializeRoute proofMode
          let notes ← TreeBackends.create notePath
          try
            serveCheckedHistory sha blake history notes genesis mode audit inventory (localEquihash := localEquihash)
              (joinSplitSignatures := joinSplitSignatures) (sproutGroth16 := sproutGroth16)
            return 0
          finally
            notes.stop
      | [prefixPath, received] =>
          serve sha blake (some ⟨← loadParent history prefixPath, ← receivedTime received, none, false⟩)
      | [prefixPath, received, "--without-history"] =>
          serve sha blake (some ⟨← loadParent history prefixPath, ← receivedTime received, none, true⟩)
      | [prefixPath, received, finalize, "--note-tree", notePath] =>
          let notes ← TreeBackends.create notePath
          try
            let completion : CompletionContext := ⟨notes, history, ← loadReceipts finalize, ← IO.mkRef #[], ← IO.mkRef #[]⟩
            serve sha blake (some ⟨← loadParent history prefixPath, ← receivedTime received, some completion, false⟩)
          finally
            notes.stop
      | [mode, prefixPath, received, poisoned, healthy, nextReceived, next, "--note-tree", notePath] =>
          let afterHealthy := mode == "--continuation-reset-after-healthy"
          let supplied := mode == "--supplied-installed-total-continuation"
          let noteFault : Option (Bool × String) :=
            match mode with
            | "--supplied-orchard-large" => some (true, "large")
            | "--supplied-orchard-small" => some (true, "small")
            | "--supplied-orchard-malformed" => some (true, "malformed")
            | "--supplied-orchard-full" => some (true, "full")
            | "--supplied-orchard-last-slots" => some (true, "last-slots")
            | "--supplied-ironwood-large" => some (false, "large")
            | "--supplied-ironwood-small" => some (false, "small")
            | "--supplied-ironwood-malformed" => some (false, "malformed")
            | "--supplied-ironwood-full" => some (false, "full")
            | "--supplied-ironwood-last-slots" => some (false, "last-slots")
            | _ => none
          unless mode == "--continuation" || mode == "--sigops-continuation" || afterHealthy || supplied || noteFault.isSome do return ← usage
          let accepted ← loadParent history prefixPath
          let initial := if supplied then suppliedInstalledTotalParent accepted
            else match noteFault with
              | some (orchard, fault) => suppliedNoteParent accepted orchard fault
              | none => accepted
          let reset := if supplied || noteFault.isSome then some accepted else none
          let notes ← TreeBackends.create notePath
          try
            serveContinuation sha blake history notes initial reset (← receivedTime received)
              (← loadReceipts poisoned) (← loadReceipts healthy) (← receivedTime nextReceived)
              (← loadReceipts next) afterHealthy
              noteFault.isSome
              (match noteFault with
                | some (_, fault) => fault == "last-slots"
                | none => false)
              (mode == "--sigops-continuation")
          finally
            notes.stop
      | _ => return ← usage
    finally
      history.stop
  | _ => return ← usage
  return 0

end Zcash.Runtime.Historical.MixedBlockProbe
