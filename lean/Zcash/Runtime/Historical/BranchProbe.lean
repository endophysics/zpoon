module

public import Zcash.Runtime.Historical.WorkerPublication
public import Zcash.Runtime.Historical.WorkerStage
public import Zcash.Runtime.Historical.LocalStartup
import Zcash.Runtime.Historical.BranchDiagnostics
public import Zcash.Runtime.Historical.AuthorizationMode
public import Zcash.Validation.Historical.LocalHeader
import Zcash.Validation.Historical.ScriptLocal
import Zcash.Runtime.Historical.BranchReplay
public import Zcash.Runtime.Historical.SelectionProbe
public import Zcash.Runtime.Historical.WitnessProbe
import all Zcash.Runtime.Historical.RedJubjub.Gate

namespace Zcash.Runtime.Historical.BranchProbe
open Lean Zcash.Types Zcash.Validation.Historical Zcash.Chain.Historical.Branch
open Zcash.Primitives Zcash.Primitives.Historical

open Zcash.Chain.Historical
open Zcash.Runtime
open Zcash.Runtime.Report (Document array object value text json hex)
open WorkerStage (commitStaged)
open WorkerPublication (AttemptContext persistAttempt persistPublication identity chooseRetained sealSelected rollback
  installAndReport)

private def null : Document := text "null"

private def fields (rows : List (String × Json)) : List (String × Document) :=
  rows.map fun (name, row) => (name, json row)

private def uniqueFields : List (String × Document) → List (String × Document)
  | [] => []
  | field :: rest =>
    if rest.any (·.1 == field.1) then uniqueFields rest else field :: uniqueFields rest

private def hash (h : Hash32) : Document := value h.displayHex

/-- Qualification holds at most the last private preparation. It never
promotes it to the live slot, even if the consensus state is identical. -/
private structure Capture where
  issued : Array Nat := #[]
  plan : Option Pending := none

/-- Bounded instrumentation of the actual checker. At the final call it
persists a genuine preflight, then runs the full check with the supplied
receipts, an exhausted budget, or a failing SHA exchange. The explicit test
fault never changes the selected native/local backend on the live path. -/
private def recording (p : Providers) (capture : IO.Ref Capture) (last : Nat) (kind : String)
    (realize : Backend Transport → Backend Transport) :
    Checker IO := fun work x => do
  capture.modify fun log => { log with issued := log.issued.push work.generation }
  if work.generation != last then return ← attemptWith p last realize work x
  match ← prepare p work x.source with
  | .error e => return .error e
  | .ok plan =>
    capture.modify fun log => { log with plan := some plan }
    let provider := if kind == "wrong-result" then {p with scriptChallenge := some kind} else p
    let realize := if kind == "provider" then fun backend =>
      {realize backend with sha := fun _ => throw Failure.provider}
      else realize
    return ← attemptWith provider (if kind == "resource" then last else last + 1) realize work x

private def pendingSeries (p : Providers) (saved : Pending) : List (String × Report.Series) :=
  [("owner", Report.Series.value saved.generation), ("sourceHex", Report.Series.hex saved.source.raw),
    ("receivedAt", Report.Series.value saved.source.receivedAt), ("jobs", Report.Series.arrayList (p.wireJobs saved.jobs) Protocol.jobSeries)]

private def signatureObservations (mode : JoinSplitPlan.LocalSignatureMode) (accepted : MixedBlockValidation.Accepted) :
    Document := array fun emit => do
  let adapter := (mode.deployment.adapter accepted.prepared.era).label
  for r in accepted.receipts do
    if let some obs := r.sproutSignature then
      emit <| object [("format", value obs.format), ("branchId", value obs.branchId),
        ("txIndex", value r.job.txIndex), ("adapter", value adapter), ("revision", value obs.revision),
        ("publicKey", hex obs.publicKey), ("signature", hex obs.signature), ("sighash", hex obs.sighash)]

private def stageDocument (stage : Option WorkerStage.Stage) : Document :=
  (stage.map fun s => object [("owner", value s.owner.wire), ("next", value s.next),
    ("blockCount", value s.blockCount), ("undoCount", value s.undoCount)]).getD null

private def observation (p : Providers) (snapshot : State → IO Document) (result : Outcome) (full : Bool)
    (plan : Option Pending) (stage : Option WorkerStage.Stage) (status : String) (spoolFailed : Bool) (log : Capture := {}) :
    IO (List (String × Document)) := do
  let c := result.published
  let s := c.active.state
  let state ← if full then snapshot s else pure null
  let occurrence := match full, c.active.records with
    | true, edge :: _ => object [("issued", value edge.issued),
        ("sourceHex", hex edge.source.raw), ("receivedAt", value edge.source.receivedAt)]
    | _, _ => null
  let captured ← match log.plan with
    | none => pure null
    | some saved => do
      let parent ← snapshot saved.parent
      pure <| object ((pendingSeries p saved).map (fun r => (r.1, r.2.document)) ++
        [("current", value (current c saved saved.generation saved.source)), ("parent", parent)])
  let signatureFields := match p.joinSplitSignatures with
    | none => []
    | some mode =>
      let detail := match result.failure with
        | some .signatureDeployment =>
          [("kind", .str "capability"), ("detail", .str ExecutionConfig.Error.signatureEra.message)]
        | some (.finish (.joinSplitInputs (.localSignatureDisagreement tx adapter input))) =>
          [("kind", toJson "provider"), ("ordinal", toJson tx),
            ("detail", JoinSplitSignatures.signatureDetail tx adapter input)]
        | some (.finish (.joinSplitInputs (.localSignatureInvalid tx adapter input))) =>
          [("kind", toJson "complete"), ("ordinal", toJson tx),
            ("detail", JoinSplitSignatures.signatureDetail tx adapter input)]
        | _ => []
      [("joinSplitSignatureMode", value (JoinSplitSignatures.name mode))] ++ fields detail ++
        if result.failure.isSome || result.progress == 0 then []
        else c.active.records.head?.toList.map (fun edge =>
          ("joinSplitSignatures", signatureObservations mode edge.result))
  let sproutProofFields := JoinSplitProofs.fields p.sproutGroth16.mode ++
    JoinSplitProofs.phgrFields p.sproutPhgr.mode ++
    match result.failure with
    | some (.finish (.joinSplitInputs (.localGroth16Invalid tx js reason))) =>
      [("kind", toJson "complete"), ("detail", Json.mkObj
        [("txIndex", toJson tx), ("joinSplitIndex", toJson js), ("checkError", toJson (reprStr reason))])]
    | some (.finish (.joinSplitInputs (.localGroth16Disagreement tx js)))
    | some (.finish (.joinSplitInputs (.localPhgrDisagreement tx js))) =>
      [("kind", toJson "provider"), ("detail", Json.mkObj [("txIndex", toJson tx), ("joinSplitIndex", toJson js)])]
    | some (.finish (.joinSplitInputs (.localPhgrInvalid tx js reason))) =>
      [("kind", toJson "complete"), ("detail", Json.mkObj
        [("txIndex", toJson tx), ("joinSplitIndex", toJson js), ("checkError", toJson (reprStr reason))])]
    | _ => []
  let phgrObservations := if p.sproutPhgr.mode != .native && result.failure.isNone && result.progress != 0 then
    c.active.records.head?.toList.map fun edge =>
      ("sproutPhgrProofs", (AuthorizationReport.sproutProofs .phgr edge.result.receipts).document)
    else []
  let saplingFields := if p.localSapling.isSome then ("saplingProofMode", toJson "local-sapling") ::
    (match result.failure with
     | some (.localSapling job error) => [("detail", localSaplingDetail job error)]
     | _ => [])
    else []
  let actionFields := if p.actionMode == .native then [] else ("ironwoodProofMode", value p.actionMode.name) ::
    (match result.failure with
     | some (.localAction error) => [("detail", json (Zcash.Runtime.Historical.Ironwood.detail error))]
     | some (.nativeActionSignature job) => [("detail", BranchDiagnostics.nativeActionSignature job)]
     | _ => [])
  let recoveryFields := match result.failure with
    | some (.localRecovery stop) =>
      [("kind", .str (if stop.contractFailure then "operational" else "complete")),
       ("ordinal", toJson (BranchDiagnostics.recoveryOrdinal stop)),
       ("detail", Json.mkObj (BranchDiagnostics.recoveryFields stop))]
    | _ => []
  -- Several mode diagnostics have a `detail`; keep the last selected detail,
  -- just as the old object insertion did.
  return uniqueFields (fields (p.configurationFields ++ stateFields p.state) ++ signatureFields ++
    fields (sproutProofFields ++ saplingFields) ++ phgrObservations ++ actionFields ++ fields recoveryFields) ++ [
    ("status", value status), ("generation", value c.generation), ("height", value s.height),
    ("tip", hash s.tip), ("progress", value result.progress), ("head", value (c.active.records.head?.map Edge.issued)),
    ("code", value (if spoolFailed then "report" else (result.failure.map code).getD "ok")), ("state", state),
    ("occurrence", occurrence), ("issued", array (fun emit => do for id in log.issued do emit (value id))),
    ("captured", captured), ("pending", value (plan.map Pending.generation)), ("stage", stageDocument stage),
    ("jobs", (plan.map fun saved => Protocol.encodeJobsDocument (p.wireJobs saved.jobs)).getD null)]

/-- Default allowance grants one validation per entered candidate. Zero
allows only commands that need no provider work. -/
public def switchAllowance (blocks : List Candidate) (budget : Option Nat) : Nat :=
  match budget with
  | none => blocks.length
  | some amount => amount

private def operate (p : Providers) (c : Controller) (plan : Option Pending) (capture : IO.Ref Capture)
    (realize : Backend Transport → Backend Transport)
    (check : Nat → Checker IO) (wrap : Checker IO → Checker IO)
    (recordSubmission : Option Nat → Candidate → IO Bool) (frame : Json) :
    IO (Outcome × Option Pending) := do
  let refuse : Failure → Outcome × Option Pending := fun e => (⟨retire c, some e, 0⟩, none)
  let some op := (frame.getObjValAs? String "op").toOption | return refuse .record
  let some obj := frame.getObj?.toOption | return refuse .record
  -- No snapshot or journal import. Each write compares the session's current generation.
  unless (frame.getObjValAs? Nat "generation").toOption == some c.generation do return refuse .stale
  unless (frame.getObjValAs? Bool "observe").isOk do return refuse .record
  let some rows := (frame.getObjValAs? (List Json) "blocks").toOption | return refuse .record
  let readCandidate := candidateWith p.joinSplitSignatures
  let .ok blocks := rows.mapM readCandidate | return refuse .record
  let single := check (c.generation + 1)
  match op, blocks with
  | "prepare", [block] =>
    unless obj.size == 4 && plan.isNone do return refuse .stale
    unless ← recordSubmission none block do return refuse .resource
    match ← prepare p c block.source with
    | .error e => return refuse e
    | .ok prepared => return (⟨c, none, 0⟩, some prepared)
  | "resume", [] | "deliver", [] =>
    let .ok envelope := frame.getObjVal? "completion" | return refuse .record
    let .ok fields := envelope.getObj? | return refuse .record
    unless obj.size == 5 && fields.size == 2 do return refuse .record
    let .ok owner := envelope.getObjValAs? Nat "owner" | return refuse .stale
    let .ok block := (envelope.getObjVal? "response").bind readCandidate | return refuse .record
    let selected ← if op == "deliver" then do pure (← capture.get).plan else pure plan
    let some active := selected | return refuse .stale
    unless ← recordSubmission (some owner) block do return refuse .resource
    let result ← resumeM single c active ⟨owner, block⟩ p.receiptMode p.wireJobs
    return (result, if result.published.generation == c.generation then plan else none)
  | "advance", [_] =>
    unless obj.size == 4 do return refuse .record
    return (← switchM single c [] blocks, none)
  | "switch", _ | "trial", _ | "detach", [] =>
    let some ids := (frame.getObjValAs? (List Nat) "undo").toOption | return refuse .record
    let keys ← match selectHandles c.generation c.active.records ids with
      | .ok keys => pure keys
      | .error e => return refuse e
    if op == "detach" && obj.size == 5 then return (detach c keys, none)
    if op == "trial" then
      let .ok kind := frame.getObjValAs? String "failure" | return refuse .record
      unless obj.size == 6 && !blocks.isEmpty && (["receipt", "resource", "provider"].contains kind ||
          (kind == "wrong-result" && p.script.verify.isSome && !p.state.verdicts)) do
        return refuse .record
      capture.set {}
      let result ← switchM (wrap (recording p capture (c.generation + blocks.length - 1) kind realize)) c keys blocks
      if result.failure.isNone then capture.set {}
      return (result, none)
    let budget := (frame.getObjValAs? Nat "budget").toOption
    unless op == "switch" && obj.size == (if budget.isSome then 6 else 5) do return refuse .record
    return (← switchM (check (c.generation + switchAllowance blocks budget)) c keys blocks, none)
  | _, _ => return refuse .record

private def auditEntry (edge : Edge) : Document :=
  let e := Seed.entry edge
  let h := e.before.height + 1
  let fees := e.prepared.feeTotal
  object [("height", value h), ("issued", value edge.issued), ("parent", hash e.before.tip),
    ("tip", hash e.after.tip), ("sourceHex", hex e.raw), ("receivedAt", value e.receivedAt),
    ("totalSubsidy", value e.prepared.totalSubsidy), ("fees", value fees),
    ("minerFees", value (sourceMinerFees e.before.profile.consensus h fees)), ("claim", value e.claim),
    ("deferred", value e.prepared.deferredNetChange), ("loss", value e.loss)]

private def auditFields (c : Controller) (k : Nat) (r : Seed.Report) : List (String × Document) :=
  let s := c.active.state
  [("height", value s.height), ("tip", hash s.tip),
    ("profileId", value s.profile.profileId), ("profileSha256", value s.profile.profileSha256),
    ("activation", value (Seed.activation s.profile.consensus)), ("seed", value (Seed.seed s.profile.consensus)),
    ("checkpoint", value k), ("checkpointTip", hash r.checkpointTip), ("checkpointLoss", value r.checkpointLoss),
    ("lossTotal", value r.lossTotal), ("scheduled", value r.scheduled), ("issued", value r.issued),
    ("stored", value r.stored), ("logical", value r.logical), ("credit", value r.credit),
    ("backed", value r.backed), ("exact", value r.exact), ("storedBound", value r.storedBound),
    ("logicalBound", value r.logicalBound),
    ("entries", array (fun emit => Report.chronological c.active.records (emit ∘ auditEntry)))]

private def readRawGenesis (path : System.FilePath) : IO ByteArray := do
  let raw ← IO.FS.withFile path .read (fun file => file.read 2100001)
  if raw.size > 2100000 then throw (IO.userError "resource: equihash-genesis-size")
  return raw

private def genesis (line : String) (original : Option System.FilePath) (localHeader : Bool) : IO State := do
  match original with
  | none =>
    if localHeader then throw (IO.userError "initialize: original genesis required")
    let (.ready initial none, .single output) := Protocol.processLine .cold line
      | throw (IO.userError "expected valid checked genesis")
    unless (output.getObjValAs? String "outcome").toOption == some "initialized" do
      throw (IO.userError "genesis refused")
    return initial
  | some path =>
    let raw ← readRawGenesis path
    if localHeader then
      let profile ← match Protocol.decodeProfileLine line with
        | .ok row => pure row
        | .error (.malformed detail) => throw (IO.userError detail)
      match LocalHeader.initializeGenesis profile raw with
      | .ok state => return state
      | .error error => throw (IO.userError s!"local genesis: {code (.finish error.toHistorical)}")
    let (profile, block, receipt) ← match Protocol.decodeGenesisLine line with
      | .ok row => pure row
      | .error (.malformed detail) => throw (IO.userError detail)
    match ConcreteEquihash.initializeRaw profile raw block receipt with
    | .ok state => return state
    | .error error => throw (IO.userError s!"equihash genesis: {code (equihashFailure error)}")

private def stageCommand (p : Providers) (check : Nat → Checker IO) (c : Controller) (invocation : Nat)
    (plan : Option Pending) (active : Option WorkerStage.Stage) (op : String) (frame : Json) :
    IO (Outcome × Option WorkerStage.Stage) := do
  let refuse := fun reason stage => (⟨c, some reason, 0⟩, stage)
  let .ok obj := frame.getObj? | return refuse .record none
  let generation := (frame.getObjValAs? Nat "generation").toOption
  let observe := (frame.getObjValAs? Bool "observe").isOk
  if op == "switchBegin" then
    unless generation == some c.generation && active.isNone && plan.isNone do return refuse .stale active
    let .ok undo := frame.getObjValAs? Nat "undoCount" | return refuse .record none
    let .ok blocks := frame.getObjValAs? Nat "blockCount" | return refuse .record none
    let budget := (frame.getObjValAs? Nat "budget").toOption
    unless observe && obj.size == (if budget.isSome then 6 else 5) do return refuse .record none
    return (⟨c, none, 0⟩, some (WorkerStage.Stage.begin ⟨c.generation, invocation⟩ undo blocks budget))
  let some stage := active | return refuse .stale none
  let .ok owner := frame.getObjValAs? (List Nat) "owner" | return refuse .stale active
  unless generation == some c.generation && stage.bound c.generation owner do return refuse .stale active
  unless observe do return refuse .record none
  if op == "switchAppend" && obj.size == 6 then
    let .ok ordinal := frame.getObjValAs? Nat "ordinal" | return refuse .record none
    let result : Except Failure WorkerStage.Stage := if let .ok id := frame.getObjValAs? Nat "undo" then
        stage.appendUndo c.generation owner ordinal id
      else do
        let .ok block := (frame.getObjVal? "block").bind (candidateWith p.joinSplitSignatures) | throw Failure.record
        stage.appendBlock c.generation owner ordinal block
    return match result with
      | .ok next => (⟨c, none, 0⟩, some next)
      | .error reason => refuse reason none
  if op == "switchCommit" && obj.size == 4 then
    return (← commitStaged check c owner stage, none)
  if op == "switchAbort" && obj.size == 4 then return (⟨c, none, 0⟩, none)
  return refuse .record none

private def stageOperation (op : String) : Bool :=
  ["switchBegin", "switchAppend", "switchCommit", "switchAbort"].contains op

/-- Only defined operation names get echoed into bounded physical envelopes. -/
private def protocolOperation (op : String) : Bool :=
  stageOperation op || ["snapshot", "prepare", "resume", "deliver", "advance", "switch", "trial", "detach",
    "witness", "witnessSource", "seedAudit", "reportStatus", "workOpen", "workAnnounce", "workPolicy",
    "workReceive", "workRewind", "workPlan", "workCheck", "workPublish"].contains op

@[no_expose] public def historicalOutcome (invocation : Nat) (owner : List Nat) (op : Option String)
    (status : String) (progress : Nat) (committed : Bool) : Report.Outcome :=
  { invocation, owner, status, progress, committed, operation := op.filter protocolOperation,
    protocol := "historical-report-v1" }

private def outcomeFields (o : Report.Outcome) : List (String × Json) :=
  [("invocation", toJson o.invocation), ("owner", toJson o.owner), ("status", toJson o.status),
    ("progress", toJson o.progress), ("committed", toJson o.committed)] ++
    o.operation.toList.map (fun op => ("operation", toJson op))

public structure Delivery where
  outcome : Report.Outcome
  complete : Bool
  generation : Nat
  publication : Document

private def deliveryDocument (delivery : Option Delivery) : Document :=
  (delivery.map fun d => object (fields (outcomeFields d.outcome) ++ [
    ("complete", value d.complete), ("generation", value d.generation), ("publication", d.publication)])).getD null

public structure Actor where
  controller : Controller
  pending : Option Pending := none
  stage : Option WorkerStage.Stage := none
  selection : Option SelectionProbe.Session := none
  witness : Option WitnessProbe.Publication := none
  latestPublication : Document := text "null"
  last : Option Delivery := none
  incomplete : Option Delivery := none

private def frameError (o : Report.Outcome) : String :=
  (Json.mkObj ([("protocol", toJson o.protocol), ("event", toJson "error"),
    ("message", toJson "historical report incomplete; observe reportStatus before retrying")] ++
    outcomeFields o)).compress ++ "\n"

private structure Service where
  provider : Providers
  snapshot : State → IO Document
  realize : Backend Transport → Backend Transport
  capture : IO.Ref Capture
  sink : String → IO Unit

/-- The selected body's common wire fields come from the installed
controller and outcome, not from operation-specific observations. -/
@[no_expose] public def reportDocument (o : Report.Outcome) (generation : Nat)
    (publication attempts diagnostics : Document) (body : IO (List (String × Document))) : Document :=
  fun write => do
    let extra ← body
    object (uniqueFields (extra ++ [
      ("status", (Report.Series.value o.status).document), ("progress", (Report.Series.value o.progress).document),
      ("generation", (Report.Series.value generation).document),
      ("causeSchema", (Report.Series.value (1 : Nat)).document),
      ("publication", publication), ("attempts", attempts), ("diagnostics", diagnostics)])) write

/-- The state cells and publication document prepared for the *same* actor
that will be passed to the report callback. -/
@[expose] public def Actor.publication (actor : Actor) (o : Report.Outcome) : Document :=
  if o.committed then identity o.invocation actor.controller else text "null"

@[expose] public def Actor.installed (actor : Actor) (o : Report.Outcome) : Actor :=
  if o.committed then { actor with latestPublication := actor.publication o } else actor

@[expose] public def Actor.delivered (actor : Actor) (o : Report.Outcome) (complete : Bool) : Actor :=
  let installed := actor.installed o
  let delivery := some ⟨o, complete, installed.controller.generation, actor.publication o⟩
  { installed with last := delivery, incomplete := if complete then installed.incomplete else delivery }

/-- Store the immutable command result before attempting output. An output
failure leaves an observable result; it is not a checker or publication failure.
The latest undelivered outcome is retained independently of subsequent reports. -/
@[no_expose] public def present (sink : String → IO Unit) (ref : IO.Ref Actor) (actor : Actor)
    (o : Report.Outcome) (width : Nat) (attempts : Document := Report.emptyAttempts)
    (diagnostics : Document := Report.emptyDiagnostics)
    (body : IO (List (String × Document))) : IO Unit := do
  let complete ← installAndReport ref (actor.installed o) fun chosen => do
    try
      discard <| Report.emit sink o width
        (reportDocument o chosen.controller.generation (actor.publication o) attempts diagnostics body)
      pure true
    catch _ =>
      -- Do not manufacture a completion after a torn frame or rerun the state operation.
      try sink (frameError o) catch _ => pure ()
      pure false
  ref.set (actor.delivered o complete)

private def seriesFields (rows : List (String × Json)) : List (String × Report.Series) :=
  rows.map fun (name, row) => (name, Report.Series.json row)

public def modeSeries (p : Providers) : Report.Series :=
  Report.Series.object (seriesFields (p.configurationFields ++ stateFields p.state ++
    JoinSplitProofs.fields p.sproutGroth16.mode ++ JoinSplitProofs.phgrFields p.sproutPhgr.mode) ++ [
    ("hash", Report.Series.value (if p.localHash then "local" else "native")),
    ("script", Report.Series.value p.script.name), ("action", Report.Series.value p.actionMode.name),
    ("localSapling", Report.Series.value p.localSapling.isSome), ("localSprout", Report.Series.value p.localSprout),
    ("joinSplitSignatures", Report.Series.value (p.joinSplitSignatures.map JoinSplitSignatures.name))])

private def decisionEvidence (o : Report.Outcome) (c : Controller) (reason : String)
    (extra : List (String × Report.Series) := []) : Document :=
  (Report.Series.object (seriesFields (outcomeFields o) ++ [("kind", Report.Series.value "decision"), ("reason", Report.Series.value reason),
    ("selected", WorkerPublication.identitySeries o.invocation c)] ++ extra)).document

/-- Decide whether this exact private selection result needs a mandatory
decision row before the actor can retain the updated book. -/
@[no_expose] public def selectionEvidence (before : Controller) (selection : Option SelectionProbe.Session)
    (op : Option String) (outcome : String → Nat → Bool → Report.Outcome)
    (step : SelectionProbe.Transition) : Option Document :=
  let proposed := (step.next.map (·.book.current)).getD before
  let revision := (step.next.map (·.book.revision)).getD 0
  let status := SelectionProbe.label step.status
  let changed := proposed.generation != before.generation || (op == some "workOpen" && step.next.isSome) ||
    revision != (selection.map (·.book.revision)).getD 0 || op == some "workPlan"
  let result := outcome status step.progress step.committed
  let reason := if result.operation == some "workPublish" then status else (step.failure.map code).getD status
  if changed then some (decisionEvidence result proposed reason [("revision", Report.Series.value revision), ("rank", Report.Series.value step.rank)]) else none

public structure SelectedInstall where
  controller : Controller
  selection : Option SelectionProbe.Session
  status : String
  committed : Bool

/-- An acknowledged decision installs the exact selected book. If the
mandatory spool fails, retain the previous book's paths and retire the
attempted generations and the saved ticket. -/
@[expose] public def selectedInstall (before : Controller) (selection : Option SelectionProbe.Session)
    (step : SelectionProbe.Transition) (saved : Bool) : SelectedInstall :=
  let proposed := (step.next.map (·.book.current)).getD before
  let next := if saved then step.next else
    selection.map (fun run => ⟨{run.book with current := rollback before proposed}, none⟩)
  ⟨(next.map (·.book.current)).getD before, next,
    if saved then SelectionProbe.label step.status else "report", saved && step.committed⟩

/-- The selected outcome, observation and store all use one projection of
one sealed step. The actor keeps the witness only for that published state. -/
@[expose] public def Actor.afterSelection (actor : Actor) (step : SelectionProbe.Transition)
    (installed : SelectedInstall) : Actor :=
  let c := installed.controller
  let witness := if installed.committed then some ⟨actor.controller, ⟨c, none, step.progress⟩⟩
    else if c.generation != actor.controller.generation then none else actor.witness
  {actor with controller := c, selection := installed.selection, witness}

@[expose] public def selectionOutcome (context : AttemptContext)
    (step : SelectionProbe.Transition) (installed : SelectedInstall) : Report.Outcome :=
  historicalOutcome context.invocation context.owner context.operation installed.status step.progress installed.committed

@[no_expose] public def selectedBody (snapshot : State → IO Document) (actor : Actor)
    (context : AttemptContext) (full : Bool) (step : SelectionProbe.Transition) (saved : Bool) :
    IO (List (String × Document)) := do
  let book := (actor.selection.map (·.book)).getD (Selection.start actor.controller ⟨.missing, 0, none⟩)
  let fields ← SelectionProbe.observation snapshot book step full (!saved)
  return fields ++ (← context.failedAttempt.get).toList.map ("spoolFailure", ·)

/-- The worker's selected command continuation. The spool is frozen only
after the mandatory decision; both the body and store use its chosen actor. -/
@[no_expose] public def presentSelected (sink : String → IO Unit) (snapshot : State → IO Document)
    (ref : IO.Ref Actor) (actor : Actor) (context : AttemptContext) (spool : Report.Attempts)
    (width : Nat) (full : Bool) (sealed : SelectionProbe.Transition × Bool) : IO Unit := do
  let (step,saved) := sealed
  let installed := selectedInstall actor.controller actor.selection step saved
  let updated := actor.afterSelection step installed
  let (attempts,diagnostics) ← spool.snapshot
  present sink ref updated (selectionOutcome context step installed) width attempts diagnostics
    (selectedBody snapshot updated context full step saved)

/-- Run once. A missing final acknowledgement installs the rollback, never
an unchecked prefix. The observer cannot supply a different chosen book. -/
@[no_expose] public def selectedCommand (sink : String → IO Unit) (snapshot : State → IO Document)
    (ref : IO.Ref Actor) (actor : Actor) (context : AttemptContext) (spool : Report.Attempts)
    (failed : IO.Ref Bool) (width : Nat) (full : Bool) (select : IO SelectionProbe.Transition) : IO Unit :=
  sealSelected spool failed select (selectionEvidence actor.controller actor.selection context.operation
    (historicalOutcome context.invocation context.owner context.operation)) >>=
    presentSelected sink snapshot ref actor context spool width full

/-- The non-selection branch's final gate, after all private checker rows.
If the decision cannot be flushed, retire every attempted generation and
keep the old path. An observer can never install the unpublished result. -/
@[expose] public def afterDecision (before : Controller) (result : Outcome) (saved : Bool) : Outcome :=
  if saved then result else {result with published := rollback before result.published, failure := some .resource}

@[no_expose] public def sealDecision (persist : Document → IO Bool) (before : Controller)
    (result : Outcome) (changed : Bool) (evidence : Unit → Document) : IO (Outcome × Bool) := do
  let saved ← if changed then persist (evidence ()) else pure true
  return (afterDecision before result saved, saved)

private def saveSubmission (persist : Document → IO Bool) (context : AttemptContext) (c : Controller)
    (owner : Option Nat) (input : Candidate) : IO Bool := do
  let identity := [("kind", value "submission"), ("invocation", value context.invocation),
    ("operation", value context.operation), ("owner", value context.owner), ("pendingOwner", value owner),
    ("mode", context.mode.document), ("parent", hash c.active.state.tip), ("receivedAt", value input.source.receivedAt)]
  let saved ← persist (object (identity ++ [("sourceHex", hex input.source.raw),
    ("supplied", Protocol.encodeReceiptsDocument input.receipts)]))
  unless saved do
    context.failedAttempt.set (some (object (identity ++
      [("incomplete", value "spool"), ("sourceBytes", value input.source.raw.size)])))
  return saved

private def runCommand (svc : Service) (ref : IO.Ref Actor) (invocation width : Nat)
    (incoming : Except Failure Json) : IO Unit := do
  let actor ← ref.get
  let c := actor.controller
  let frame := incoming.toOption.getD .null
  let op := (frame.getObjValAs? String "op").toOption
  let full := (frame.getObjValAs? Bool "observe").toOption.getD false
  let staging := op.any stageOperation
  let selecting := actor.selection.isSome || (actor.pending.isNone && actor.stage.isNone &&
    op.any (·.startsWith "work"))
  let owner := if selecting then [c.generation, (actor.selection.map (·.book.revision)).getD 0]
    else if op == some "switchBegin" then [c.generation, invocation]
    else if staging then (actor.stage.map (·.owner.wire)).getD [c.generation]
    else [c.generation]
  let outcome := historicalOutcome invocation owner op
  if op == some "reportStatus" then
    let status := if frame.getObj?.toOption.any (·.size == 1) then "ok" else "refused"
    return ← present svc.sink ref actor (outcome status 0 false) width (body := pure [
      ("outcome", deliveryDocument actor.last), ("incomplete", deliveryDocument actor.incomplete),
      ("latestPublication", actor.latestPublication), ("height", value c.active.state.height),
      ("revision", value (actor.selection.map (·.book.revision))), ("tip", hash c.active.state.tip),
      ("pending", value (actor.pending.map Pending.generation)), ("stage", stageDocument actor.stage)])
  if op == some "witnessSource" || op == some "witness" then
    return ← WitnessProbe.withObservation svc.provider.note.path c actor.witness frame fun status body =>
      present svc.sink ref actor (outcome status 0 false) width (body := pure body)
  if op == some "seedAudit" then
    if let .ok k := frame.getObjValAs? Nat "checkpoint" then
      if k ≤ c.active.state.height && frame.getObj?.toOption.any (·.size == 2) then
        return ← present svc.sink ref actor (outcome "ok" 0 false) width (body := pure (auditFields c k (Seed.audit c k).2))
    return ← present svc.sink ref actor (outcome "refused" 0 false) width (body := pure [("error", value "invalid checkpoint")])
  let p := svc.provider
  let unchanged : Outcome := ⟨c, none, 0⟩
  if !selecting && op == some "snapshot" && frame.getObj?.toOption.any (·.size == 2) &&
      (frame.getObjValAs? Bool "observe").isOk then
    return ← present svc.sink ref actor (outcome "ok" 0 false) width
      (body := observation p svc.snapshot unchanged full actor.pending actor.stage "ok" false)
  Report.withAttempts (optionalBytes := 0) fun spool => do
    let failed ← IO.mkRef false
    let failedAttempt ← IO.mkRef none
    let context : AttemptContext := ⟨invocation, owner, op, modeSeries p, failedAttempt⟩
    let observeFailure : IO (List (String × Document)) := do
      return (← failedAttempt.get).toList.map ("spoolFailure", ·)
    let wrap := persistAttempt context spool failed
    let check := fun limit => wrap (attemptWith p limit svc.realize)
    let persist := persistPublication spool failed
    if selecting then
      let select := match incoming with
        | .error e => pure (SelectionProbe.Transition.mk actor.selection .blocked none 0 false (some e))
        | .ok _ => SelectionProbe.operate (candidateWith p.joinSplitSignatures) check
          (chooseRetained p svc.realize wrap) c actor.selection frame
      return ← selectedCommand svc.sink svc.snapshot ref actor context spool failed width full select
    let trial := op == some "trial" && actor.stage.isNone
    if trial then svc.capture.set {}
    let (result, pending, stage) ← match incoming with
      | .error reason =>
        if actor.stage.isSome then pure (⟨c, some reason, 0⟩, actor.pending, none)
        else pure (⟨retire c, some reason, 0⟩, none, none)
      | .ok _ =>
        if staging then do
          let (result, next) ← stageCommand p check c invocation actor.pending actor.stage (op.getD "") frame
          pure (result, actor.pending, next)
        else if actor.stage.isSome then pure (⟨c, some .stale, 0⟩, actor.pending, actor.stage)
        else do
          let (result, pending) ← operate p c actor.pending svc.capture svc.realize check wrap
            (saveSubmission persist context c) frame
          pure (result, pending, none)
    let log ← if trial then svc.capture.get else pure {}
    let committed := result.failure.isNone && (result.progress != 0 ||
      result.published.active.state.height < c.active.state.height)
    let status := if result.failure.isNone then "ok" else "refused"
    let changed := result.published.generation != c.generation ||
      op == some "prepare" || op == some "resume" || op == some "deliver"
    let (result, saved) ← sealDecision persist c result changed fun _ =>
      let preparation := (pending.map fun item => Report.Series.object (pendingSeries p item)).getD (Report.Series.text "null")
      let captured := (log.plan.map fun item => Report.Series.object (pendingSeries p item)).getD (Report.Series.text "null")
      decisionEvidence (outcome status result.progress committed) result.published
        ((result.failure.map code).getD "ok") [("pending", preparation), ("captured", captured)]
    let (pending, status, log) ← if saved then pure (pending, status, log)
      else do
        svc.capture.set {}
        pure (none, "report", {})
    let committed := saved && committed
    let witness := if changed then some ⟨c, result⟩ else actor.witness
    let updated := {actor with controller := result.published, pending, stage, witness}
    let (attempts, diagnostics) ← spool.snapshot
    present svc.sink ref updated (outcome status result.progress committed) width attempts diagnostics
      (do return (← observation p svc.snapshot result full pending stage status (!saved) log) ++ (← observeFailure))

private def serveInitialized (p : Providers) (c : Controller) (consensus : Json)
    (realize : Backend Transport → Backend Transport) (frameBytes : Nat) : IO Unit := do
  let initial := c.active.state
  let actor : Actor := {controller := c}
  let ref ← IO.mkRef actor
  let out ← IO.getStdout
  let svc : Service := ⟨p, observeDocument initial consensus, realize, ← IO.mkRef {},
    fun line => do out.putStr line; out.flush⟩
  present svc.sink ref actor (historicalOutcome 0 [0] none "initialized" 0 false) 0
    (body := observation p svc.snapshot ⟨c, none, 0⟩ true none none "initialized" false)
  let reader ← Frames.Reader.ofStream (← IO.getStdin) frameBytes
  let mut invocation := 1
  while true do
    match ← reader.readMeasured with
    | .eof => return
    | .line line bytes => runCommand svc ref invocation bytes ((Json.parse line).mapError fun _ => .record)
    | .malformed _ bytes => runCommand svc ref invocation bytes (.error .record)
    | .oversize bytes => runCommand svc ref invocation bytes (.error .resource)
    invocation := invocation + 1

private def serve (p : Providers) (path : System.FilePath) (original : Option System.FilePath)
    (extend : Backend Transport → Backend Transport)
    (checkProfile : Option (Zcash.Network.Historical.Profile → Bool))
    (afterState : MixedBlockValidation.ReceiptMode → Backend Transport → Backend Transport)
    (frameBytes : Nat) : IO Unit := do
  let line ← IO.FS.readFile path
  let initial ← genesis line original p.state.verdicts
  if p.localSprout && !ConcreteSprout.checkProfile initial.profile then
    throw (IO.userError "initialize: sprout-empty-tree")
  if checkProfile.any (fun check => !check initial.profile) ||
      (p.state.trees && !ConcretePedersen.checkProfile initial.profile) then
    throw (IO.userError "initialize: sapling-empty-tree")
  let extended := if original.isSome && !p.state.verdicts then withEquihash ∘ extend else extend
  let realize := afterState p.receiptMode ∘ withSelectedState p ∘ extended
  let consensus ← IO.ofExcept ((Json.parse line).bind (·.getObjVal? "consensus"))
  serveInitialized p ⟨⟨initial, []⟩, 0⟩ consensus realize frameBytes

private def runSelected
    (check : Zcash.Primitives.Ironwood.Input → Zcash.Validation.Historical.Ironwood.LocalAuthorization.Verdict)
    (startup : ExecutionConfig.Startup) (frameBytes : Nat) : IO Unit := do
  let line ← IO.FS.readFile startup.profile
  let profile ← match Protocol.decodeProfileLine line with
    | .ok profile => pure profile
    | .error (.malformed message) => throw (IO.userError message)
  let consensus ← IO.ofExcept ((Json.parse line).bind (·.getObjVal? "consensus"))
  let raw ← readRawGenesis startup.raw
  let (p, initial) ← match ← startLocal check startup.config profile raw with
    | .error error => throw (IO.userError error.message)
    | .ok started => pure started
  serveInitialized p initial consensus (withSelectedState p) frameBytes

/-- A physical payload quota, excluding LF. Zero is not a default selector;
omit the option for the shared default. The other route flags keep their
existing relative order. -/
public def inputFrameOptions (args : List String) : Except String (Nat × List String) := do
  let (before, rest) := args.span (· != "--frame-bytes")
  if rest.isEmpty then Report.frameOptions args else do
    let (size, remaining) ← Report.frameOptions rest
    if remaining.contains "--frame-bytes" then throw "duplicate frame byte limit"
    return (size, before ++ remaining)

/-- The unified selector is deliberately disjoint from the independently
composable proof-only, comparison and primitive flags. Only an explicit
standalone signature deployment may refine its residual schedule. -/
public def route (mode : String) (options : List String) :
    Option (AuthorizationMode × Option JoinSplitPlan.LocalSignatureMode × Option System.FilePath) := do
  guard (mode == "local" || mode == "native")
  let (proofFlags, extra) := options.partition fun flag =>
    JoinSplitPlan.Groth16Mode.isFlag flag || JoinSplitPlan.PhgrMode.isFlag flag
  let (extra, signatures) ← JoinSplitSignatures.options extra
  match extra with
  | ["--local-validator", path] =>
    guard (mode == "local" && proofFlags.isEmpty && !path.isEmpty && !path.startsWith "--")
    if let some (.compare _) := signatures then failure
    return (.covered, signatures, some (.mk path))
  | _ =>
    let (flags, extra) := extra.partition AuthorizationMode.isFlag
    let auth ← AuthorizationMode.retained (proofFlags ++ flags)
    match extra with
    | [] => return (auth, signatures, none)
    | ["--local-equihash", path] => return (auth, signatures, some (.mk path))
    | _ => failure

private def runLegacy (check : Zcash.Primitives.Ironwood.Input →
      Zcash.Validation.Historical.Ironwood.LocalAuthorization.Verdict)
    (extend : MixedBlockValidation.ReceiptMode → Backend Transport → Backend Transport)
    (checkProfile : Option (Zcash.Network.Historical.Profile → Bool)) (args : List String) (frameBytes : Nat)
    (profile : ScriptLocal.Profile) (localSprout : Bool)
    (afterState : MixedBlockValidation.ReceiptMode → Backend Transport → Backend Transport) :
    IO UInt32 := do
  let sha :: blake :: native :: init :: mode :: extra := args | return 2
  let some (auth, joinSplitSignatures, original) := route mode extra | return 2
  if auth.state.verdicts && (checkProfile.isSome || localSprout || profile.enabled) then return 2
  let profile := if auth.state.verdicts then ScriptLocal.combined else profile
  let keys ← if auth.sapling == .fullLocal then some <$> RedJubjub.selectedKeys else pure none
  let sproutGroth16 ← JoinSplitProofs.initializeRoute auth.sproutGroth16
  let sproutPhgr ← JoinSplitProofs.initializePhgrRoute auth.sproutPhgr
  let p : Providers := ⟨sha, blake, ← History.Backend.create blake, ← NoteTree.Backend.create native,
    ← NoteTree.Backend.createSapling native, mode == "local", ← IO.mkRef 0, profile, none, auth.state,
    localSprout || auth.state.trees,
    joinSplitSignatures, keys, auth.action, check, sproutGroth16, sproutPhgr, none⟩
  try
    serve p init original (extend p.receiptMode) checkProfile afterState frameBytes
    return 0
  finally
    p.note.stop
    p.sapling.stop
    p.history.stop

public def runWith (check : Zcash.Primitives.Ironwood.Input →
      Zcash.Validation.Historical.Ironwood.LocalAuthorization.Verdict)
    (extend : MixedBlockValidation.ReceiptMode → Backend Transport → Backend Transport)
    (checkProfile : Option (Zcash.Network.Historical.Profile → Bool)) (args : List String)
    (profile : ScriptLocal.Profile := {}) (localSprout : Bool := false)
    (afterState : MixedBlockValidation.ReceiptMode → Backend Transport → Backend Transport := fun _ => id) :
    IO UInt32 := do
  let .ok (frameBytes, args) := inputFrameOptions args | return 2
  runLegacy check extend checkProfile args frameBytes profile localSprout afterState

public def run (check : Zcash.Primitives.Ironwood.Input →
    Zcash.Validation.Historical.Ironwood.LocalAuthorization.Verdict) (args : List String) : IO UInt32 := do
  let .ok (frameBytes, args) := inputFrameOptions args | return 2
  if args.head?.any ExecutionConfig.isFlag then
    match ExecutionConfig.parse args with
    | .error error =>
      IO.eprintln ("configuration: " ++ error.message)
      return 2
    | .ok startup =>
      runSelected check startup frameBytes
      return 0
  else runLegacy check (fun _ => id) none args frameBytes {} false (fun _ => id)

end Zcash.Runtime.Historical.BranchProbe
