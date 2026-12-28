module

import Zcash.Runtime.Historical.Frames
import Zcash.Runtime.Historical.NoteTree
import Zcash.Runtime.Historical.SaplingTree
import Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.Historical.ScriptTrace
import Zcash.Runtime.SignatureDigest.Blake2b
import Zcash.Validation.Historical.MixedBlockValidationExec
import Zcash.Validation.Historical.V5SignatureDigestExec
import Zcash.Validation.Historical.V6SignatureDigestExec
meta import Zcash.Runtime.Historical.Frames
meta import Zcash.Runtime.Historical.NoteTree
meta import Zcash.Runtime.Historical.SaplingTree
meta import Zcash.Runtime.Historical.Protocol
meta import Zcash.Runtime.Historical.ScriptTrace
meta import Zcash.Runtime.SignatureDigest.Blake2b
meta import Zcash.Validation.Historical.MixedBlockValidationExec
meta import Zcash.Validation.Historical.V5SignatureDigestExec
meta import Zcash.Validation.Historical.V6SignatureDigestExec

namespace Tests.UtxoMixedExecution

open Lean Zcash.Types Zcash.Validation.Historical Zcash.Runtime.Historical
open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)
open Zcash.Primitives.Historical (Receipt)

private abbrev ShaRequest := Zcash.Primitives.Sha256.Batch.Request
private abbrev ShaReply := Zcash.Primitives.Sha256.Batch.Reply
private abbrev BlakeRequest := Zcash.Primitives.Blake2b256.Batch.Request
private abbrev BlakeReply := Zcash.Primitives.Blake2b256.Batch.Reply
private abbrev BlakeDigest := Zcash.Primitives.Blake2b256.Digest

private local instance : Inhabited BlakeDigest := ⟨Zcash.Primitives.Blake2b256.zero⟩
private abbrev HashCall := Zcash.Commitments.History.HashCall

private def childConfig : IO.Process.StdioConfig := ⟨.piped, .piped, .inherit⟩

private structure Provider where
  child : IO.Process.Child childConfig
  reader : Frames.Reader

private def exchange (provider : Provider) (primitive : String) (requests : Array Json) : IO (Array Json) := do
  if requests.isEmpty then return #[]
  provider.child.stdin.putStrLn (Json.mkObj [("primitive", toJson primitive), ("requests", .arr requests)]).compress
  provider.child.stdin.flush
  match ← provider.reader.readFrame with
  | .error reason => throw (IO.userError s!"primitive frame: {reason}")
  | .ok none => throw (IO.userError "primitive provider ended before its reply")
  | .ok (some row) => IO.ofExcept (Json.parse row >>= Json.getArr?)

private def shaRequestFields (request : ShaRequest) : List (String × Json) := [
  ("job", toJson request.job), ("stage", toJson (reprStr request.stage)),
  ("index", toJson request.index), ("input", toJson (encodeHex request.input))]

private def shaExchange (provider : Provider) (requests : List ShaRequest) : IO (List ShaReply) := do
  let encoded := requests.toArray.map shaRequestFields
  let replies ← exchange provider "sha256" (encoded.map Json.mkObj)
  unless replies.size = encoded.size do throw (IO.userError "SHA reply cardinality mismatch")
  IO.ofExcept <| (requests.zip (encoded.toList.zip replies.toList)).mapM fun (request, fields, reply) => do
    let digest ← reply.getObjVal? "digest"
    unless reply == Json.mkObj (("digest", digest) :: fields) do
      throw "SHA reply association mismatch"
    pure ⟨request, ← decodeHex digest⟩

private def blakeExchange (provider : Provider) (requests : List BlakeRequest) : IO (List BlakeReply) := do
  let rows ← exchange provider "blake2b256" (requests.toArray.map Zcash.Runtime.SignatureDigest.requestJson)
  IO.ofExcept (rows.toList.mapM Zcash.Runtime.SignatureDigest.parseReply)

private def historyExchange (provider : Provider) (trace : IO.Ref (Array Json))
    (call : HashCall) (request : BlakeRequest) : IO (Except HistoryStaged.Error (List BlakeReply)) := do
  let encoded := Zcash.Runtime.SignatureDigest.requestJson request
  let rows ← exchange provider "blake2b256" #[encoded]
  let replies ← IO.ofExcept (rows.toList.mapM Zcash.Runtime.SignatureDigest.parseReply)
  match HistoryStaged.checkReply request replies with
  | .error error => return .error error
  | .ok _ =>
    let format : Nat := match call.epoch.format with | .v1 => 1 | .v2 => 2 | .v3 => 3
    trace.modify (·.push (Json.mkObj [("format", toJson format), ("branchId", toJson call.epoch.branch.toNat),
      ("request", encoded), ("replies", .arr rows)]))
    return .ok replies

private def stateJson (state : State) : Json := Json.mkObj [
  ("height", toJson state.height), ("tip", toJson state.tip.displayHex),
  ("profileSha256", toJson state.profile.profileSha256)]

private def noteTreesJson (state : State) : Json :=
  let fields (name : String) (pool : NotePoolState) : List (String × Json) :=
    if pool.active then [
      (name ++ "Root", toJson pool.current.root.displayHex),
      (name ++ "Frontier", toJson (encodeHex pool.current.frontier)),
      (name ++ "LeafCount", toJson pool.current.leafCount)] else []
  Json.mkObj (fields "orchard" state.orchard ++ fields "ironwood" state.ironwood)

/-- Keep the worker's framing and pagination, but report both halves of the
UTXO map relation in mixed observations. The worker ABI is unchanged. -/
private def snapshotJson (state : State) : IO Json := do
  let mut cursor := Protocol.snapshotCursor state
  let mut frames := #[]
  while true do
    let some (frame, next) := Protocol.nextSnapshotFrame cursor | break
    let frame ← match cursor.phase with
      | .starting => do
        let fields ← IO.ofExcept frame.getObj?
        pure (Json.obj (fields.insert "utxoKeyEncoding" (toJson "map-key-v1")))
      | .component .utxos offset _ => do
        let fields ← IO.ofExcept frame.getObj?
        let page ← IO.ofExcept (frame.getObjVal? "entries" >>= Json.getArr?)
        let mut entries := Array.emptyWithCapacity page.size
        for i in [:page.size] do
          let some (key, coin) := state.utxos.entryAtIdx? (offset + i) |
            throw (IO.userError "missing UTXO map entry in snapshot page")
          entries := entries.push (Json.mkObj [
            ("hash", toJson key.hash.displayHex), ("index", toJson key.index.toNat),
            ("pointHash", toJson coin.point.hash.displayHex), ("pointIndex", toJson coin.point.index.toNat),
            ("value", toJson coin.output.value), ("scriptPubKey", toJson (encodeHex coin.output.scriptPubKey)),
            ("originHeight", toJson coin.originHeight), ("coinbase", toJson coin.coinbase),
            ("originVersion", toJson coin.originVersion)])
        pure (Json.obj (fields.insert "entries" (.arr entries)))
      | _ => pure frame
    frames := frames.push frame
    cursor := next
  return .arr frames

private def formatName : Zcash.Transaction.Supported.View → String
  | .legacy (.v1 _) => "v1"
  | .legacy (.effectiveV2 _) => "effective-v2"
  | .v3 _ => "v3"
  | .v4 _ => "v4"
  | .v5 _ => "v5"
  | .v6 _ => "v6"

private def spanJson (span : Span) : Json := toJson #[span.start, span.stop]

private def projectionJson (projection : MixedBlockProjection.Projection) : Json :=
  let occurrences := (projection.view.transactions.zip projection.block.transactions).zipIdx.map
    fun ((view, tx), ordinal) => Json.mkObj [
      ("ordinal", toJson ordinal), ("span", spanJson view.span),
      ("format", toJson (formatName view)), ("txid", toJson tx.hash.displayHex)]
  Json.mkObj [("block", Protocol.encodeBlockProjection projection.block), ("occurrences", toJson occurrences)]

private def outputJson (output : Output) : Json := Json.mkObj [
  ("value", toJson output.value), ("scriptPubKey", toJson (encodeHex output.scriptPubKey))]

private def outputsJson (outputs : List Output) : Json := toJson (outputs.map outputJson)

private def member (row : Json) (name : String) : IO Json := IO.ofExcept (row.getObjVal? name)

private def controlPoint (row : Json) : Except String OutPoint := do
  let text ← (← row.getObjVal? "hash").getStr?
  let some hash := Hash32.ofDisplayHex text | throw "expected a lowercase display hash"
  let index ← (← row.getObjVal? "index").getNat?
  unless index < UInt32.size do throw "outpoint index exceeds UInt32"
  pure ⟨hash, UInt32.ofNat index⟩

/-- Fault injection at the observation boundary only. Fetch all values from
the installed map, then erase every source before inserting any destination
so that swaps cannot overwrite a value still needed by another move. -/
private def snapshotKeyControl (state : State) (row : Json) : IO Json := do
  let moves ← IO.ofExcept ((← member row "moves").getArr?.bind fun rows =>
    rows.mapM fun move => do
      let source ← controlPoint (← move.getObjVal? "from")
      let dest ← controlPoint (← move.getObjVal? "to")
      let some coin := state.utxos[source]? | throw "snapshot move source is absent"
      pure (source, dest, coin))
  let mut utxos := state.utxos
  for (source, _, _) in moves do
    unless utxos.contains source do throw (IO.userError "duplicate snapshot move source")
    utxos := utxos.erase source
  for (_, dest, coin) in moves do
    if utxos.contains dest then throw (IO.userError "occupied snapshot move destination")
    utxos := utxos.insert dest coin
  return Json.mkObj [("outcome", toJson "snapshot-key-control"),
    ("snapshot", ← snapshotJson { state with utxos }), ("state", stateJson state)]

private def protocolResult (result : Protocol.Decode α) : IO α :=
  IO.ofExcept (result.mapError fun (.malformed reason) => reason)

private def selected (value : Json) : Except String (Option Nat) :=
  if value == .null then pure none else some <$> value.getNat?

private def sizedBytes (width : Nat) (value : Json) : Except String { bytes : ByteArray // bytes.size = width } := do
  let bytes ← decodeHex value
  if h : bytes.size = width then return ⟨bytes, h⟩
  throw s!"expected {width} bytes in finite primitive table"

private def shaTable (entry : Json) : Except String (List (ByteArray × Zcash.Primitives.Sha256.Digest)) := do
  (← entry.getArr?).toList.mapM fun row => do
    let #[message, digest] ← row.getArr? | throw "expected [message,digest]"
    pure (← decodeHex message, ← sizedBytes 32 digest)

private def blakeTable (entry : Json) : Except String (List (ByteArray × ByteArray × BlakeDigest)) := do
  (← entry.getArr?).toList.mapM fun row => do
    let #[person, message, digest] ← row.getArr? | throw "expected [personalization,message,digest]"
    pure ((← sizedBytes 16 person).val, ← decodeHex message, ← sizedBytes 32 digest)

/-- The finite interpretations are only for the public pure signing endpoint.
The caller must enable fatal panics, so a table miss cannot emit an observation. -/
private def finiteSha (table : List (ByteArray × Zcash.Primitives.Sha256.Digest)) :
    Zcash.Primitives.Sha256.Interpretation := fun input =>
  match table.find? (fun row => row.1 == input) with
  | some (_, digest) => digest
  | none => panic! s!"missing signing SHA-256 message ({input.size} bytes)"

private def finiteBlake (table : List (ByteArray × ByteArray × BlakeDigest)) :
    Zcash.Primitives.Blake2b256.Interpretation := fun person input =>
  match table.find? (fun (p, msg, _) => p == person.val && msg == input) with
  | some (_, _, digest) => digest
  | none => panic! s!"missing signing BLAKE2b-256 message ({encodeHex person.val}, {input.size} bytes)"

private inductive SigningTarget where
  | transparent (index tag : Nat)
  | saplingBinding

private def signingTarget (name : String) (index tag : Option Nat) : Except String SigningTarget :=
  match name, index, tag with
  | "transparent", some index, some tag =>
      if tag < 256 then .ok (.transparent index tag) else .error "hashType exceeds one byte"
  | "saplingBinding", none, none => .ok .saplingBinding
  | _, _, _ => .error "invalid signing selector"

/-- Observe the public raw digest endpoint alongside its actual resolved vector. -/
private def signingV5 (sha : Zcash.Primitives.Sha256.Interpretation)
    (hash : Zcash.Primitives.Blake2b256.Interpretation) (scope : MixedBlockValidation.Prepared)
    (ordinal receivedAt : Nat) (target : SigningTarget) (expected : List Output) :
    Except String (BlakeDigest × Option Span) := do
  let raw := scope.commitments.projection.view.cursor.bytes
  let block := scope.prepared.block
  let state := scope.prepared.before
  let (view, _, outputs) ← V5SignatureDigest.preparedContextAtRaw sha hash raw state block receivedAt ordinal
    |>.mapError (fun _ => "V5 signing context failed")
  unless outputs = expected do throw "V5 signing vector disagrees with checked mixed preparation"
  match target with
  | .transparent index tag =>
    let byte := UInt8.ofNat tag
    let signature ← V5SignatureDigest.preparedTransparentAtRaw sha hash raw state block receivedAt ordinal
      ⟨index, ByteArray.empty, Int.ofNat tag, byte, ByteArray.empty.push byte⟩
      |>.mapError (fun _ => "V5 transparent digest failed")
    pure (signature.raw, none)
  | .saplingBinding =>
    let span ← V5SignatureDigest.shieldedUseAuthorization view .saplingBinding
      |>.mapError (fun _ => "missing V5 Sapling binding authorization")
    let signature ← V5SignatureDigest.preparedShieldedUseAtRaw sha hash raw state block receivedAt ordinal .saplingBinding
      |>.mapError (fun _ => "V5 shielded digest failed")
    pure (signature.raw, some span)

private def signingV6 (sha : Zcash.Primitives.Sha256.Interpretation)
    (hash : Zcash.Primitives.Blake2b256.Interpretation) (scope : MixedBlockValidation.Prepared)
    (ordinal receivedAt : Nat) (target : SigningTarget) (expected : List Output) :
    Except String (BlakeDigest × Option Span) := do
  let raw := scope.commitments.projection.view.cursor.bytes
  let block := scope.prepared.block
  let state := scope.prepared.before
  let (view, _, outputs) ← V6SignatureDigest.preparedContextAtRaw sha hash raw state block receivedAt ordinal
    |>.mapError (fun _ => "V6 signing context failed")
  unless outputs = expected do throw "V6 signing vector disagrees with checked mixed preparation"
  match target with
  | .transparent index tag =>
    let byte := UInt8.ofNat tag
    let signature ← V6SignatureDigest.preparedTransparentAtRaw sha hash raw state block receivedAt ordinal
      ⟨0, index, ByteArray.empty, Int.ofNat tag, byte, ByteArray.empty.push byte⟩
      |>.mapError (fun _ => "V6 transparent digest failed")
    pure (signature.raw, none)
  | .saplingBinding =>
    let span ← V6SignatureDigest.shieldedUseAuthorization view .saplingBinding
      |>.mapError (fun _ => "missing V6 Sapling binding authorization")
    let signature ← V6SignatureDigest.preparedShieldedUseAtRaw sha hash raw state block receivedAt ordinal .saplingBinding
      |>.mapError (fun _ => "V6 shielded digest failed")
    pure (signature.raw, some span)

private def signingRow (scope : MixedBlockValidation.Prepared) (receivedAt : Nat) (row : Json) : Except String Json := do
  let ordinal ← (← row.getObjVal? "ordinal").getNat?
  let name ← (← row.getObjVal? "target").getStr?
  let index ← selected (← row.getObjVal? "inputIndex")
  let tag ← selected (← row.getObjVal? "hashType")
  let target ← signingTarget name index tag
  let sha := finiteSha (← shaTable (← row.getObjVal? "sha"))
  let hash := finiteBlake (← blakeTable (← row.getObjVal? "blake"))
  let some outputs := scope.prepared.scriptContexts[ordinal]? | throw "missing prepared signing vector"
  let (digest, span) ← match scope.commitments.projection.view.transactions[ordinal]? with
    | some (.v5 _) => signingV5 sha hash scope ordinal receivedAt target outputs
    | some (.v6 _) => signingV6 sha hash scope ordinal receivedAt target outputs
    | _ => throw "signing selector requires a V5 or V6 occurrence"
  pure (Json.mkObj [("ordinal", toJson ordinal), ("target", toJson name), ("inputIndex", toJson index),
    ("hashType", toJson tag), ("previousOutputs", outputsJson outputs), ("digest", toJson (encodeHex digest.val)),
    ("authorizationSpan", (span.map spanJson).getD .null)])

private def protocolRejectCode (stage : Stage) (reason : RejectReason) : String :=
  match (Protocol.frameResponse (.cold, .rejected stage reason, none)).2 with
  | .single row => (row.getObjVal? "reasonCode" >>= Json.getStr?).toOption.getD "historical_rejection"
  | .snapshot _ => "historical_rejection"

private def validationCode : MixedBlockValidation.Error → String
  | .prepare (.rejected stage reason) => protocolRejectCode stage reason
  | .prepare (.unsupported _) => "unsupported_policy"
  | .prepare .localFuture => "local_future"
  | .completion reason => protocolRejectCode .finalize reason
  | .transactionRoot => "transaction_root"
  | .policy _ => "policy_selection"
  | .policyMismatch => "policy_mismatch"
  | .missingParentHistory => "missing_parent_history"
  | .historyAuthorization error => s!"history_authorization: {reprStr error}"
  | .headerCommitment => "header_commitment"
  | .combinedReceipt => "combined_receipt"
  | .sigopsProvider => "sigops_provider"
  | .scriptExecution error => s!"script_execution: {reprStr error}"
  | .history .receiptDisagreement => "receipt_disagreement"
  | .history .nativeHistoryShape => "native_history_shape"
  | .history (.history error) => s!"history: {reprStr error}"
  | .history .nativeHistoryFailure => "native_history_failure"
  | .history .constructedHistoryShape => "constructed_history_shape"
  | .history .policy => "history_policy"
  | .history .rawFraming => "history_raw_framing"
  | .history .rawMismatch => "history_raw_mismatch"
  | .history .combinedReceipt => "combined_receipt"
  | .history (.rejected reason) => protocolRejectCode .finalize reason
  | .historyTransport error => reprStr error
  | .noteTree error => s!"note_tree: {reprStr error}"
  | .noteTreeTransport error => s!"note_tree_transport: {reprStr error}"
  | .saplingTree error => s!"sapling_tree: {reprStr error}"
  | .saplingTreeTransport error => s!"sapling_tree_transport: {reprStr error}"
  | .sproutConstruction error => s!"sprout_construction: {reprStr error}"
  | .sproutNativeRefusal _ => "sprout_native_refusal"
  | .sproutCurrentComparison => "sprout_current_comparison"
  | .sproutTraceComparison => "sprout_trace_comparison"
  | .saplingInputs error => s!"sapling_inputs: {reprStr error}"
  | .saplingV4Inputs error => s!"sapling_v4_inputs: {reprStr error}"
  | .joinSplitInputs error => s!"joinsplit_inputs: {reprStr error}"
  | .ironwoodRecovery error => s!"ironwood_recovery: {reprStr error}"
  | .saplingRecovery error => s!"sapling_recovery: {reprStr error}"
  | .staged error => s!"staged_commitments: {reprStr error}"
  | .commitments error => s!"commitments: {reprStr error}"

private structure Observation where
  outcome : String
  after : Option State
  projection : Option MixedBlockProjection.Projection := none
  historyTrace : Array Json := #[]
  noteTreeTrace : Option (Array Json) := none
  signing : Array Json := #[]
  contexts : Option (List (List Output)) := none
  jobs : Json := .null
  reason : Json := .null

private def rejected (before : Option State) (stage code : String) : Observation :=
  { outcome := "rejected", after := before, reason := Json.mkObj [("stage", toJson stage), ("code", toJson code)] }

private def jobsJson (prepared : Prepared) : IO Json :=
  match (Protocol.frameResponse (.cold, .prepared prepared.jobs, none)).2 with
  | .single row => IO.ofExcept (row.getObjVal? "jobs")
  | .snapshot _ => throw (IO.userError "prepared response unexpectedly returned a snapshot")

private def initializeGenesis (frame : Json) (projection : MixedBlockProjection.Projection) : IO Observation := do
  let block ← protocolResult (Protocol.decodeBlockProjection (← member frame "block"))
  if block != projection.block then
    return { rejected none "initialize" "computed_projection_mismatch" with projection := some projection }
  let fields ← IO.ofExcept frame.getObj?
  let command := Json.mkObj (("block", Protocol.encodeBlockProjection projection.block) ::
    fields.toList.filter (fun (name, _) => name != "block"))
  match Protocol.processLine .cold command.compress with
  | (.ready state none, _) =>
    return { outcome := "initialized", after := some state, projection := some projection }
  | (_, .single response) =>
    let code := ((response.getObjVal? "reasonCode" <|> response.getObjVal? "reason") >>= Json.getStr?).toOption
    return { rejected none "initialize" (code.getD "expected_initialize_result") with projection := some projection }
  | (_, .snapshot _) => throw (IO.userError "initialize command unexpectedly returned a snapshot")

private abbrev TreeBackends := NoteTree.Backend × NoteTree.Backend

private def observe (provider : Provider) (notes : Option TreeBackends) (before : Option State)
    (job : Nat) (row : Json) : IO Observation := do
  let kind ← IO.ofExcept ((← member row "kind").getStr?)
  let raw ← IO.ofExcept (decodeHex (← member row "raw"))
  let cursor : Cursor := ⟨raw, 0, raw.size⟩
  let sha := shaExchange provider
  let blake := blakeExchange provider
  match kind with
  | "projection" | "genesis" =>
    if kind == "genesis" && before.isSome then throw (IO.userError "genesis requires a cold actor")
    match ← MixedBlockCommitments.Staged.decodeExactM sha blake job cursor with
    | .error error => return rejected before "projection" (validationCode (.staged error))
    | .ok computed =>
      if kind == "projection" then
        return { outcome := "projected", after := before, projection := some computed.projection }
      initializeGenesis (← member row "initialize") computed.projection
  | "block" | "prepare" =>
    let some state := before | throw (IO.userError s!"{kind} requires initialized actor state")
    let receivedAt ← IO.ofExcept ((← member row "receivedAt").getNat?)
    match ← MixedBlockValidation.prepareExactM sha blake job state cursor receivedAt with
    | .error error => return rejected before "prepare" (validationCode error)
    | .ok scope =>
      let receipts : List Receipt ← if kind == "block" then do
        let finalize ← member row "finalize"
        if finalize == .null then throw (IO.userError "prepare-only negative unexpectedly prepared")
        protocolResult (Protocol.decodeFinalizeFrame finalize.compress)
      else pure []
      let jobs ← jobsJson scope.prepared
      let signing ← IO.ofExcept ((← member row "signing").getArr?)
      unless signing.isEmpty do
        unless (← IO.getEnv "LEAN_ABORT_ON_PANIC") = some "1" do
          throw (IO.userError "configure LEAN_ABORT_ON_PANIC=1 for finite signing interpretations")
      let signing ← IO.ofExcept (signing.mapM (signingRow scope receivedAt))
      -- A structural witness only: no finishM, receipt, or native acceptance.
      if kind == "prepare" then
        return {
          outcome := "prepared", after := before, projection := some scope.commitments.projection,
          signing, contexts := some scope.prepared.scriptContexts, jobs }
      let some (notes, sapling) := notes | throw (IO.userError "block finalization requires --note-tree NATIVE")
      let trace ← IO.mkRef #[]
      let noteTrace ← IO.mkRef #[]
      let noteCall := notes.exchange (some noteTrace)
      let verdict : Except MixedBlockValidation.Error MixedBlockValidation.Accepted ← match ← notes.allocateJob with
        | .error error => pure (.error (.noteTreeTransport error))
        | .ok noteJob => do
          let .ok saplingJob ← sapling.allocateJob | throw (IO.userError "Sapling job limit")
          unless saplingJob = noteJob do throw (IO.userError "inconsistent tree job")
          let run ← ScriptTrace.capture notes.path job scope.commitments.projection scope.prepared receipts
          let result ← MixedBlockValidation.finishM (run.exchange blake) (historyExchange provider trace)
            noteCall (SaplingTree.exchange sapling none) job noteJob scope run.receipts
          match result with
          | .ok _ | .error (.scriptExecution (.script ..)) =>
            unless ← run.exhausted do throw (IO.userError "unconsumed Script signing exchanges")
          | _ => pure ()
          pure result
      let historyTrace ← trace.get
      let noteTreeTrace := some (← noteTrace.get)
      let installed := some (MixedBlockValidation.publishState state verdict)
      match verdict with
      | .error error =>
        return { rejected installed "finalize" (validationCode error) with
          historyTrace := historyTrace
          noteTreeTrace := noteTreeTrace
          jobs := jobs
          projection := some scope.commitments.projection
          contexts := some scope.prepared.scriptContexts }
      | .ok accepted => return {
          outcome := "accepted", after := installed, projection := some accepted.commitments.projection,
          historyTrace, noteTreeTrace, signing, contexts := some accepted.prepared.scriptContexts, jobs }
  | _ => throw (IO.userError s!"unknown observation kind: {kind}")

private def response (before : Option State) (snapshot : Bool) (observation : Observation) : IO Json := do
  let snapshot ← match snapshot, observation.after with
    | true, some state => snapshotJson state
    | _, _ => pure .null
  return Json.mkObj <| [
  ("outcome", toJson observation.outcome), ("before", (before.map stateJson).getD .null),
  ("after", (observation.after.map stateJson).getD .null),
  ("projection", (observation.projection.map projectionJson).getD .null),
  ("snapshot", snapshot),
  ("historyTrace", .arr observation.historyTrace), ("signing", .arr observation.signing),
  ("contexts", (observation.contexts.map (toJson ∘ List.map outputsJson)).getD .null),
  ("jobs", observation.jobs),
  ("reason", observation.reason)]
    ++ (observation.noteTreeTrace.map (fun rounds => [
      ("noteTreeTrace", .arr rounds), ("noteTreesBefore", (before.map noteTreesJson).getD .null),
      ("noteTreesAfter", (observation.after.map noteTreesJson).getD .null)])).getD []

private def serve (provider : Provider) (notes : Option TreeBackends) : IO Unit := do
  let input ← Frames.Reader.ofStream (← IO.getStdin) Protocol.maxFrameBytes
  let out ← IO.getStdout
  let mut state : Option State := none
  let mut job := 1
  while true do
    let some line ← IO.ofExcept (← input.readFrame) | break
    let row ← IO.ofExcept (Json.parse line)
    if (row.getObjVal? "kind").toOption == some (toJson "snapshot-key-control") then
      let some installed := state | throw (IO.userError "snapshot-key-control requires initialized actor state")
      let result ← snapshotKeyControl installed row
      out.putStrLn result.compress
      out.flush
      continue
    let snapshot ← match row.getObjVal? "snapshot" with
      | .ok value => IO.ofExcept value.getBool?
      | .error _ => pure false
    let result ← observe provider notes state job row
    out.putStrLn (← response state snapshot result).compress
    out.flush
    state := result.after
    job := job + 1

end Tests.UtxoMixedExecution

open Tests.UtxoMixedExecution Zcash.Runtime.Historical in
public def main (args : List String) : IO UInt32 := do
  let serveWith (python script : String) (notes : Option TreeBackends) : IO UInt32 := do
    let child ← IO.Process.spawn { toStdioConfig := childConfig, cmd := python, args := #[script] }
    try
      let reader ← Frames.Reader.ofStream (IO.FS.Stream.ofHandle child.stdout) Protocol.maxFrameBytes
      serve ⟨child, reader⟩ notes
      return 0
    finally
      if (← child.tryWait).isNone then child.kill
      let _ ← child.wait
  match args with
  | [python, script] => serveWith python script none
  | [python, script, "--note-tree", path] =>
    let notes ← NoteTree.Backend.create path
    let sapling ← NoteTree.Backend.createSapling path
    try serveWith python script (some (notes, sapling))
    finally
      sapling.stop
      notes.stop
  | _ =>
    IO.eprintln "usage: historical_utxo_mixed_probe PYTHON PROVIDER [--note-tree NATIVE]"
    return 2
