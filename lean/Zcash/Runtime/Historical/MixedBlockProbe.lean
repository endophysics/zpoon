import Zcash.Runtime.Historical.Frames
import Zcash.Runtime.Historical.History
import Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.LegacyIdentity.Sha256
import Zcash.Runtime.SignatureDigest.Blake2b
import Zcash.Validation.Historical.MixedBlockValidationExec

namespace Zcash.Runtime.Historical.MixedBlockProbe

open Lean Zcash.Types Zcash.Encoding.Fields Zcash.Validation.Historical
open Zcash.Commitments.Historical

private abbrev Failure := String × String

private structure Refusal where
  failure : Failure
  ordinal : Option Nat := none
  detail : Option Json := none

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

private def shaExchange (backend : String) (trace : IO.Ref (List Json))
    (batch : List Zcash.Primitives.Sha256.Batch.Request) :
    Transport (List Zcash.Primitives.Sha256.Batch.Reply) :=
  ExceptT.mk do
    match ← (Zcash.Runtime.LegacyIdentity.exchange backend trace batch).run with
    | .ok replies => pure (.ok replies)
    | .error .processFailure => pure (.error (plain ("provider", "sha-process")))
    | .error .malformedReply => pure (.error (plain ("provider", "sha-reply")))
    | .error .transportLimit => pure (.error (plain ("resource", "sha-transport")))

private def blakeExchange (backend : String) (trace : IO.Ref (List Json))
    (batch : List Zcash.Primitives.Blake2b256.Batch.Request) :
    Transport (List Zcash.Primitives.Blake2b256.Batch.Reply) :=
  ExceptT.mk do
    match ← (Zcash.Runtime.SignatureDigest.exchange backend trace batch).run with
    | .ok replies => pure (.ok replies)
    | .error .processFailure => pure (.error (plain ("provider", "blake-process")))
    | .error .malformedReply => pure (.error (plain ("provider", "blake-reply")))
    | .error .transportLimit => pure (.error (plain ("resource", "blake-transport")))
    | .error .requestLimit => pure (.error (plain ("resource", "blake-coordinate")))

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

private def validationFailure : MixedBlockValidation.Error → Refusal
  | .commitments error => commitmentFailure error
  | .staged error => stagedFailure error
  | .transactionRoot => plain ("prepare", "transaction-root")
  | .policy _ => plain ("prepare", "policy-selection")
  | .policyMismatch => plain ("prepare", "policy-mismatch")
  | .prepare (.rejected _ .transactionVersion) => plain ("prepare", "transaction-version")
  | .prepare (.rejected _ .headerTime) => plain ("prepare", "header-time")
  | .prepare (.rejected _ .orchardRestricted) => plain ("prepare", "orchard-restricted")
  | .prepare (.rejected _ .coinbase) => plain ("prepare", "coinbase")
  | .prepare (.rejected _ .commitment) => plain ("prepare", "legacy-header-commitment")
  | .prepare (.rejected _ .parent) => plain ("prepare", "parent")
  | .prepare _ => plain ("prepare", "historical-guard")
  | .missingParentHistory => plain ("header", "missing-parent-history")
  | .historyAuthorization error => plain (blakeFailure error)
  | .headerCommitment => plain ("header", "combined-commitment")
  | .combinedReceipt => plain ("complete", "combined-receipt")
  | .completion .commitment => plain ("complete", "legacy-header-commitment")
  | .completion _ => plain ("complete", "historical-receipts")
  | .history .receiptDisagreement => plain ("history", "receipt-disagreement")
  | .history .nativeHistoryShape => plain ("history", "native-history-shape")
  | .history .constructedHistoryShape => plain ("history", "constructed-history-shape")
  | .history (.history .rootMismatch) => plain ("history", "parent-root")
  | .history _ => plain ("history", "checked-finalization")
  | .historyTransport (.reply error) => plain (blakeFailure error)
  | .historyTransport _ => plain ("history", "primitive-transport")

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

private def stateJson (state : State) : Json := Json.mkObj [
  ("height", toJson state.height), ("tip", hashJson state.tip),
  ("profile", toJson state.profile.profileId), ("profileSha256", toJson state.profile.profileSha256),
  ("historyRoot", optionalHash (state.history.map (·.root))),
  ("historyBranch", toJson (state.history.map (·.branchId))), ("historyLeaves", toJson (state.history.map (·.leafCount)))]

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

private structure CompletionContext where
  backend : History.Backend
  receipts : List Zcash.Primitives.Historical.Receipt
  trace : IO.Ref (Array Json)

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

private def finish (backend : History.Backend) (rounds : IO.Ref (Array Json))
    (blake : List Zcash.Primitives.Blake2b256.Batch.Request → Transport (List Zcash.Primitives.Blake2b256.Batch.Reply))
    (job : Nat) (scope : MixedBlockValidation.Prepared) (receipts : List Zcash.Primitives.Historical.Receipt) :
    Transport MixedBlockValidation.Accepted := do
  let historyCall := fun call request => ExceptT.mk (Except.ok <$> backend.exchange rounds call request)
  let result ← MixedBlockValidation.finishM blake historyCall job scope receipts
  if let .error (.historyTransport error) := result then
    backend.retireRejectedStream error
  result.mapError (fun error =>
    match error with
    | .completion .amount =>
        { validationFailure error with detail := some (installedAmountWitness scope) }
    | _ => validationFailure error) |> liftRefusal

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
          let accepted ← finish completion.backend completion.trace blakeCall request.job scope completion.receipts
          return (← nextFields accepted.after) ++ resultFields accepted.commitments accepted.checked.combined

private def evaluate (sha blake : String) (context : Option Context) (request : Json) : IO Json := do
  let trace ← IO.mkRef []
  if let some completion := context.bind (·.completion) then completion.trace.set #[]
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
        pure [("beforeSnapshot", ← snapshotJson context.state), ("historyTrace", .arr (← completion.trace.get))]
      | none => pure []
    | none => pure []
  return Json.mkObj <| [("request", request), ("provider", "lean-staged"), ("trace", toJson (← trace.get).reverse)] ++
    contextFields ++ completionFields ++ match result with
    | .ok fields => ("status", toJson "ok") :: fields
    | .error refusal =>
        let (kind, code) := refusal.failure
        [("status", toJson "refused"), ("kind", toJson kind), ("code", toJson code)] ++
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

/-- Restore the actual parent by replaying the retained protocol with the
normal checked worker. No state or root snapshot is imported. -/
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


private def completionContextFields (state : State) : List (String × Json) :=
  [("restored", stateJson state), ("effective", stateJson state), ("before", stateJson state),
    ("scope", toJson "completion")] ++ policyFields state

private def sessionStep (sha blake : String) (history : History.Backend) (trace : IO.Ref (List Json))
    (rounds : IO.Ref (Array Json)) (state : State)
    (receivedAt : Nat) (receipts : List Zcash.Primitives.Historical.Receipt)
    (request : Request) : Transport MixedBlockValidation.Accepted := do
  let shaCall := shaExchange sha trace
  let blakeCall := blakeExchange blake trace
  let scope ← (← MixedBlockValidation.prepareExactM shaCall blakeCall request.job state request.cursor receivedAt)
    |>.mapError validationFailure |> liftRefusal
  finish history rounds blakeCall request.job scope receipts

private def sessionRefusal (request : Json) (trace : List Json) (rounds : Array Json) (state : State)
    (equality : List (String × Json)) (refusal : Refusal) : IO Json := do
  let (kind, code) := refusal.failure
  return Json.mkObj <| [("request", request), ("provider", "lean-staged"), ("trace", toJson trace),
    ("beforeSnapshot", ← snapshotJson state), ("historyTrace", .arr rounds)] ++
    completionContextFields state ++ [("status", toJson "refused"), ("kind", toJson kind), ("code", toJson code),
      ("stateEquality", Json.mkObj equality)] ++
      (match refusal.detail with
      | none => []
      | some detail => [("completionDetail", detail)]) ++
      match refusal.ordinal with
      | none => []
      | some ordinal => [("ordinal", toJson ordinal)]

private def sessionSuccess (request : Json) (trace : List Json) (rounds : Array Json) (state : State)
    (accepted : MixedBlockValidation.Accepted)
    (equality : List (String × Json)) : IO Json := do
  return Json.mkObj <| [("request", request), ("provider", "lean-staged"), ("trace", toJson trace),
    ("beforeSnapshot", ← snapshotJson state), ("historyTrace", .arr rounds)] ++
    completionContextFields state ++ [("status", toJson "ok"), ("stateEquality", Json.mkObj equality)] ++
    (← nextFields accepted.after) ++ resultFields accepted.commitments accepted.checked.combined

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

private def serveContinuation (sha blake : String) (history : History.Backend)
    (poisonInitial : State) (suppliedReset : Option State) (received : Nat)
    (poisoned healthy : List Zcash.Primitives.Historical.Receipt) (nextReceived : Nat)
    (nextReceipts : List Zcash.Primitives.Historical.Receipt) (resetAfterHealthy : Bool) : IO Unit := do
  let reader ← Frames.Reader.ofStream (← IO.getStdin) maxLineBytes
  let output ← IO.getStdout
  let retained ← IO.mkRef poisonInitial
  let (poisonJson, poisonRequest) ← readSessionRequest reader
  let poisonTrace ← IO.mkRef []
  let rounds ← IO.mkRef #[]
  let poisonBefore ← retained.get
  let poisonResult ← (sessionStep sha blake history poisonTrace rounds poisonBefore received poisoned poisonRequest).run
  let poisonAfter ← retained.get
  let poisonEquality := [("scheme", toJson "State.fields"),
    ("initialRetained", toJson (sameStateFields poisonInitial poisonAfter))]
  match poisonResult with
  | .error refusal =>
      writeSessionResponse output (← sessionRefusal poisonJson (← poisonTrace.get).reverse (← rounds.get)
        poisonBefore poisonEquality refusal)
  | .ok accepted =>
      writeSessionResponse output (← sessionSuccess poisonJson (← poisonTrace.get).reverse (← rounds.get)
        poisonBefore accepted poisonEquality)
      throw (IO.userError "poisoned completion was accepted")
  if let some parent := suppliedReset then retained.set parent
  let healthyInitial := suppliedReset.getD poisonInitial
  let (healthyJson, healthyRequest) ← readSessionRequest reader
  if poisonRequest.cursor != healthyRequest.cursor then
    throw (IO.userError "healthy continuation does not repeat the poisoned source")
  if healthyRequest.id = poisonRequest.id || healthyRequest.job = poisonRequest.job then
    throw (IO.userError "healthy continuation repeats the poisoned invocation")
  let healthyTrace ← IO.mkRef []
  rounds.set #[]
  let healthyBefore ← retained.get
  let healthyResult ← (sessionStep sha blake history healthyTrace rounds healthyBefore received healthy healthyRequest).run
  let healthyEquality (after : State) := [("scheme", toJson "State.fields"),
    ("initialRetained", toJson (sameStateFields healthyInitial healthyBefore)),
    ("installed", toJson (!(sameStateFields healthyBefore after)))]
  let healthyAccepted ← match healthyResult with
    | .error refusal =>
        writeSessionResponse output (← sessionRefusal healthyJson (← healthyTrace.get).reverse (← rounds.get) healthyBefore
          [("scheme", toJson "State.fields"),
            ("initialRetained", toJson (sameStateFields healthyInitial healthyBefore))] refusal)
        throw (IO.userError "healthy continuation was refused")
    | .ok accepted => pure accepted
  retained.set healthyAccepted.after
  writeSessionResponse output (← sessionSuccess healthyJson (← healthyTrace.get).reverse (← rounds.get)
    healthyBefore healthyAccepted (healthyEquality healthyAccepted.after))
  if resetAfterHealthy then retained.set healthyInitial
  let (followupJson, followupRequest) ← readSessionRequest reader
  if followupRequest.id = poisonRequest.id || followupRequest.id = healthyRequest.id ||
      followupRequest.job = poisonRequest.job || followupRequest.job = healthyRequest.job then
    throw (IO.userError "followup repeats a prior invocation")
  let followupTrace ← IO.mkRef []
  rounds.set #[]
  let followupBefore ← retained.get
  let followupResult ← (sessionStep sha blake history followupTrace rounds followupBefore nextReceived nextReceipts followupRequest).run
  let resetApplied := resetAfterHealthy && sameStateFields healthyInitial followupBefore
  match followupResult with
  | .error refusal =>
      writeSessionResponse output (← sessionRefusal followupJson (← followupTrace.get).reverse (← rounds.get) followupBefore
        [("scheme", toJson "State.fields"), ("consumedInstalled", toJson false),
          ("resetAfterHealthy", toJson resetApplied)] refusal)
      if resetAfterHealthy then requireSessionEnd reader
      else throw (IO.userError "followup continuation was refused")
  | .ok followupAccepted =>
      let consumed := sameStateFields healthyAccepted.after followupAccepted.prepared.before &&
        sameStateFields healthyAccepted.after followupBefore
      retained.set followupAccepted.after
      writeSessionResponse output (← sessionSuccess followupJson (← followupTrace.get).reverse (← rounds.get)
        followupBefore followupAccepted
        [("scheme", toJson "State.fields"), ("consumedInstalled", toJson consumed),
          ("installed", toJson (!(sameStateFields followupBefore followupAccepted.after)))])
      requireSessionEnd reader

private def usage : IO UInt32 := do
  IO.eprintln "usage: mixed_block_commitments_probe SHA_BATCH BLAKE_BATCH [PARENT_PREFIX RECEIVED_AT [FINALIZE_FRAME | --without-history] | --continuation PREFIX TIME POISON_FINALIZE FINALIZE NEXT_TIME NEXT_FINALIZE | --supplied-installed-total-continuation PREFIX TIME FINALIZE FINALIZE NEXT_TIME NEXT_FINALIZE]"
  return 2

def run (args : List String) : IO UInt32 := do
  match args with
  | [sha, blake] => serve sha blake none
  | sha :: blake :: options =>
    let history ← History.Backend.create blake
    try
      match options with
      | [prefixPath, received] =>
          serve sha blake (some ⟨← loadParent history prefixPath, ← receivedTime received, none, false⟩)
      | [prefixPath, received, "--without-history"] =>
          serve sha blake (some ⟨← loadParent history prefixPath, ← receivedTime received, none, true⟩)
      | [prefixPath, received, finalize] =>
          let completion : CompletionContext := ⟨history, ← loadReceipts finalize, ← IO.mkRef #[]⟩
          serve sha blake (some ⟨← loadParent history prefixPath, ← receivedTime received, some completion, false⟩)
      | [mode, prefixPath, received, poisoned, healthy, nextReceived, next] =>
          let accepted ← loadParent history prefixPath
          let afterHealthy := mode == "--continuation-reset-after-healthy"
          if mode == "--continuation" || afterHealthy then
            serveContinuation sha blake history accepted none (← receivedTime received)
              (← loadReceipts poisoned) (← loadReceipts healthy) (← receivedTime nextReceived)
              (← loadReceipts next) afterHealthy
          else if mode == "--supplied-installed-total-continuation" then
            serveContinuation sha blake history (suppliedInstalledTotalParent accepted) (some accepted) (← receivedTime received)
              (← loadReceipts poisoned) (← loadReceipts healthy) (← receivedTime nextReceived)
              (← loadReceipts next) false
          else return ← usage
      | _ => return ← usage
    finally
      history.stop
  | _ => return ← usage
  return 0

end Zcash.Runtime.Historical.MixedBlockProbe

def main : List String → IO UInt32 := Zcash.Runtime.Historical.MixedBlockProbe.run
