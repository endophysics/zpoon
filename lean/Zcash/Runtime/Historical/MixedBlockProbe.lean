import Zcash.Runtime.Historical.Frames
import Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.LegacyIdentity.Sha256
import Zcash.Runtime.SignatureDigest.Blake2b
import Zcash.Validation.Historical.MixedBlockValidationExec

namespace Zcash.Runtime.Historical.MixedBlockProbe

open Lean Zcash.Types Zcash.Encoding.Fields Zcash.Validation.Historical
open Zcash.Commitments.Historical

private abbrev Failure := String × String
private abbrev Transport := ExceptT Failure IO

private def liftResult (result : Except Failure α) : Transport α :=
  ExceptT.mk (pure result)

-- The backing buffer may contain data outside the bounded block cursor.
private def maxBackingBytes : Nat := 2_100_000
private def maxLineBytes : Nat := maxBackingBytes * 2 + 4096

private structure Request where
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
  return ⟨job, ⟨bytes, start, limit⟩, parentRoot⟩

private def shaExchange (backend : String) (trace : IO.Ref (List Json))
    (batch : List Zcash.Primitives.Sha256.Batch.Request) :
    Transport (List Zcash.Primitives.Sha256.Batch.Reply) :=
  ExceptT.mk do
    match ← (Zcash.Runtime.LegacyIdentity.exchange backend trace batch).run with
    | .ok replies => pure (.ok replies)
    | .error .processFailure => pure (.error ("provider", "sha-process"))
    | .error .malformedReply => pure (.error ("provider", "sha-reply"))
    | .error .transportLimit => pure (.error ("resource", "sha-transport"))

private def blakeExchange (backend : String) (trace : IO.Ref (List Json))
    (batch : List Zcash.Primitives.Blake2b256.Batch.Request) :
    Transport (List Zcash.Primitives.Blake2b256.Batch.Reply) :=
  ExceptT.mk do
    match ← (Zcash.Runtime.SignatureDigest.exchange backend trace batch).run with
    | .ok replies => pure (.ok replies)
    | .error .processFailure => pure (.error ("provider", "blake-process"))
    | .error .malformedReply => pure (.error ("provider", "blake-reply"))
    | .error .transportLimit => pure (.error ("resource", "blake-transport"))
    | .error .requestLimit => pure (.error ("resource", "blake-coordinate"))

private def wireFailure : DecodeError → Failure
  | .truncated => ("source", "truncated")
  | .trailingBytes => ("source", "trailing-bytes")
  | .nonCanonical => ("source", "noncanonical-compact")
  | .outOfRange => ("source", "count-overflow")
  | .invalidCursor => ("source", "interval")
  | .resourceRefused => ("resource", "framing-count")

private def projectionFailure : MixedBlockProjection.Error → Failure
  | .wire (.malformed error) => wireFailure error
  | .wire .resourceRefused => ("resource", "framing-count")
  | .wire (.transaction _ (.unsupported envelope)) => ("source",
      if envelope.version.overwintered && envelope.version.raw == 6 then "unsupported-v6" else "unsupported-version")
  | .wire (.transaction _ _) => ("source", "truncated")
  | .outputOrdinalRange _ => ("resource", "output-ordinal")
  | .v5Admission _ => ("dto", "orchard-flags")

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

private def commitmentFailure : MixedBlockCommitments.Error → Failure
  | .projection error => projectionFailure error
  | .empty => ("authorization", "empty-leaves")
  | .resource => ("resource", "tree-count")
  | .authorization error => authFailure error

private def stagedFailure : MixedBlockCommitments.Staged.Error → Failure
  | .projection error => projectionFailure error
  | .commitment error => commitmentFailure error
  | .rawLimit => ("resource", "raw-limit")
  | .v5Resource _ => ("resource", "v5-digest-message")
  | .sha error | .transactionMerkle (.sha error) => shaFailure error
  | .transactionMerkle .levelLimit => ("resource", "transaction-level")
  | .authorization error => authFailure error
  | .v5 (.batch error) => blakeFailure error
  | .v5 .schedule | .schedule => ("operational", "schedule")

private def validationFailure : MixedBlockValidation.Error → Failure
  | .commitments error => commitmentFailure error
  | .staged error => stagedFailure error
  | .transactionRoot => ("prepare", "transaction-root")
  | .policy _ => ("prepare", "policy-selection")
  | .policyMismatch => ("prepare", "policy-mismatch")
  | .prepare (.rejected _ .transactionVersion) => ("prepare", "transaction-version")
  | .prepare (.rejected _ .commitment) => ("prepare", "legacy-header-commitment")
  | .prepare _ => ("prepare", "historical-guard")
  | .missingParentHistory => ("header", "missing-parent-history")
  | .historyAuthorization error => blakeFailure error
  | .headerCommitment => ("header", "combined-commitment")
  | .combinedReceipt => ("complete", "combined-receipt")
  | .completion .commitment => ("complete", "legacy-header-commitment")
  | .completion _ => ("complete", "historical-receipts")

private def hashJson (hash : Hash32) : Json := .str hash.displayHex
private def optionalHash (hash : Option Hash32) : Json := hash.map hashJson |>.getD .null
private def spanJson (span : Span) : Json := toJson #[span.start, span.stop]

private def formatName : Zcash.Transaction.Supported.View → String
  | .legacy (.v1 _) => "v1"
  | .legacy (.effectiveV2 _) => "effective-v2"
  | .v3 _ => "v3"
  | .v4 _ => "v4"
  | .v5 _ => "v5"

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

private def stateJson (state : State) : Json := Json.mkObj [
  ("height", toJson state.height), ("tip", hashJson state.tip),
  ("profile", toJson state.profile.profileId), ("profileSha256", toJson state.profile.profileSha256),
  ("historyRoot", optionalHash (state.history.map (·.root))),
  ("historyBranch", toJson (state.history.map (·.branchId))), ("historyLeaves", toJson (state.history.map (·.leafCount)))]

private def headerRule : HeaderRoot → String
  | .unchecked => "unchecked"
  | .sapling => "sapling"
  | .activationZero => "activation-zero"
  | .parentHistory => "parent-history"
  | .historyAndAuthorization => "history-and-authorization"

private structure Context where
  state : State
  receivedAt : Nat
  -- A component observation cannot finalize or publish a successor.
  receipts : Option (List Zcash.Primitives.Historical.Receipt)
  withoutHistory : Bool := false

private def runRequest (sha blake : String) (trace : IO.Ref (List Json)) (context : Option Context)
    (request : Request) : Transport (List (String × Json)) := do
  let shaCall := shaExchange sha trace
  let blakeCall := blakeExchange blake trace
  match context with
  | none =>
      let result ← (← MixedBlockCommitments.Staged.decodeExactM shaCall blakeCall request.job request.cursor)
        |>.mapError stagedFailure |> liftResult
      let combined ← match request.parentRoot with
        | none => pure none
        | some parent => do
            let answer ← Zcash.Commitments.HistoryAuthorization.combineM blakeCall request.job parent result.authorizationRoot
            some <$> liftResult (answer.mapError blakeFailure)
      return resultFields result combined
  | some context =>
      let state ← match context.receipts, request.parentRoot with
        | some _, some _ => throw ("protocol", "supplied-context-parent")
        | _, some root => pure { context.state with history := context.state.history.map (fun history => { history with root }) }
        | _, none => pure <| if context.withoutHistory then { context.state with history := none } else context.state
      let scope ← (← MixedBlockValidation.prepareExactM shaCall blakeCall request.job state request.cursor context.receivedAt)
        |>.mapError validationFailure |> liftResult
      let observed := [("headerRule", toJson (headerRule scope.selected.headerRoot)),
        ("historyReset", toJson scope.selected.history.reset), ("branch", toJson scope.selected.history.branch)]
      match context.receipts with
      | none =>
          let checked ← (← MixedBlockValidation.checkHeaderM blakeCall request.job scope) |>.mapError validationFailure |> liftResult
          return observed ++ resultFields scope.commitments checked.combined
      | some receipts =>
          let accepted ← (← MixedBlockValidation.finishM blakeCall request.job scope receipts) |>.mapError validationFailure |> liftResult
          return [("next", stateJson accepted.after)] ++ observed ++ resultFields scope.commitments accepted.checked.combined

private def evaluate (sha blake : String) (context : Option Context) (request : Json) : IO Json := do
  let trace ← IO.mkRef []
  let result ← match decode request with
    | .error failure => pure (.error failure)
    | .ok source => (runRequest sha blake trace context source).run
  let contextFields := match context with
    | none => []
    | some context => [("before", stateJson context.state),
      ("scope", toJson (if context.receipts.isSome then "completion" else "header-component"))]
  return Json.mkObj <| [("request", request), ("provider", "lean-staged"), ("trace", toJson (← trace.get).reverse)] ++
    contextFields ++ match result with
    | .ok fields => ("status", "ok") :: fields
    | .error (kind, code) => [("status", "refused"), ("kind", toJson kind), ("code", toJson code)]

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

/-- The qualification context is restored by feeding accepted original prefix
frames to the unchanged worker. No snapshot-import or arbitrary-state decoder
is added to the historical worker. -/
private def loadParent (path : System.FilePath) : IO State := IO.FS.withFile path .read fun handle => do
  let reader ← Frames.Reader.ofStream (IO.FS.Stream.ofHandle handle) Protocol.maxFrameBytes
  let mut worker : Worker := .cold
  for _ in [:1024] do
    let some line ← ioResult (← reader.readFrame)
      | match worker with
        | .ready state none => return state
        | _ => throw (IO.userError "prefix does not end at an accepted parent")
    let (next, output) := Protocol.processLine worker line
    let .single frame := output | throw (IO.userError "non-transition frame in parent prefix")
    match worker, next, (frame.getObjValAs? String "outcome").toOption with
    | .cold, .ready _ none, some "initialized"
    | .ready _ none, .ready _ (some _), some "prepared"
    | .ready _ (some _), .ready _ none, some "accepted" => worker := next
    | _, _, _ => throw (IO.userError "unaccepted transition in parent prefix")
  throw (IO.userError "parent prefix exceeds probe frame bound")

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

def run (args : List String) : IO UInt32 := do
  match args with
  | [sha, blake] => serve sha blake none
  | [sha, blake, prefixPath, received] =>
      serve sha blake (some ⟨← loadParent prefixPath, ← receivedTime received, none, false⟩)
  | [sha, blake, prefixPath, received, "--without-history"] =>
      serve sha blake (some ⟨← loadParent prefixPath, ← receivedTime received, none, true⟩)
  | [sha, blake, prefixPath, received, finalize] =>
      serve sha blake (some ⟨← loadParent prefixPath, ← receivedTime received, some (← loadReceipts finalize), false⟩)
  | _ =>
      IO.eprintln "usage: mixed_block_commitments_probe SHA_BATCH BLAKE_BATCH [PARENT_PREFIX RECEIVED_AT [FINALIZE_FRAME | --without-history]]"
      return 2
  return 0

end Zcash.Runtime.Historical.MixedBlockProbe

def main : List String → IO UInt32 := Zcash.Runtime.Historical.MixedBlockProbe.run
