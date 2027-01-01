module

public import Zcash.Experimental.NU8.Acceptance.Retained
public import Zcash.Experimental.NU8.Acceptance.ProtocolEquihash
public import Zcash.Runtime.NU8Prefix
import Zcash.Runtime.NU8MonetaryReadback
public import Zcash.Runtime.NU8Recovery
public import Zcash.Runtime.NU8MixedShieldedWire
public import Zcash.Runtime.NU8Transparent
public import Zcash.Runtime.NU8ParallelVM
public import Zcash.Runtime.NU8ParallelWire
public import Zcash.Runtime.TypedCoinReport
public import Zcash.Runtime.NU8BatchOwner
import Zcash.Runtime.Historical.Frames
public import Zcash.Runtime.Historical.AttemptCause
public import Zcash.Runtime.Historical.AuthorizationMode
public import Zcash.Experimental.NU8.Acceptance.LocalActionCheck
import Zcash.Experimental.NU8.Acceptance.ActionLocalSelection
import Zcash.Runtime.NU8RedPallas
import Zcash.Runtime.NU8RedJubjub
import Zcash.Runtime.NU8LocalSapling
import Zcash.Runtime.NU8LocalAction
import all Zcash.Runtime.Historical.RedJubjub.Gate
import Zcash.Runtime.NU8BatchWire
import Zcash.Runtime.NU8ProtocolPedersen
import Zcash.Runtime.FeesProfile

public section
namespace Zcash.Runtime.NU8Acceptance
open Lean Zcash.Types Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Runtime.Historical Zcash.Runtime.WireV7.Transport

abbrev Fields := List (String × Json)

structure Log where private mk ::
  fields : IO.Ref Fields
  private documents : IO.Ref (List (String × Report.Document))

def Log.create (fields : Fields := []) : IO Log := do
  return ⟨← IO.mkRef fields, ← IO.mkRef []⟩

def Log.modify (log : Log) (f : Fields → Fields) : IO Unit := log.fields.modify f

def Log.get (log : Log) : IO Fields := log.fields.get

def Log.document (log : Log) (name : String) (body : Report.Document) : IO Unit :=
  log.documents.modify ((name,body) :: ·)

/-- Fixed by the worker executable, never supplied on the provider wire. -/
abbrev LocalCheck := IO.Ref Json → Backend IO → Backend IO

abbrev ActionCheck := LocalActionCheck.Checker

structure AuthorizationOptions where
  redpallas : Option LocalCheck
  action : Option ActionCheck
  sapling : SaplingMode
  sproutGroth16 : Zcash.Validation.Historical.JoinSplitPlan.Groth16Mode := .native

/-- Consume Action, Sapling and historical Sprout slots in order. A selector
after another option or positional must not change the earlier policy. -/
def authorizationOptions (args : List String) (compare : Option LocalCheck)
    (actionCheck : Option ActionCheck) : Except String (AuthorizationOptions × List String) := do
  let (comparison,actions,args) := match args with
    | "--local-redpallas" :: rest => (true, [], rest)
    | flag :: rest =>
      if Zcash.Validation.Historical.Ironwood.ProofMode.isFlag flag then (false, [flag], rest)
      else (false, [], args)
    | [] => (false, [], [])
  let (flags,args) := match args with
    | flag :: rest =>
      if flag == "--local-sapling" || flag == "--local-redjubjub" || flag == "--local-groth16" then
        (flag :: actions, rest)
      else (actions, args)
    | [] => (actions, [])
  let (flags,args) := match args with
    | flag :: rest =>
      if Zcash.Validation.Historical.JoinSplitPlan.Groth16Mode.isFlag flag then (flag :: flags, rest)
      else (flags, args)
    | [] => (flags, [])
  if args.any (fun arg => arg == "--local-redpallas" || AuthorizationMode.isFlag arg) then
    throw "conflicting or misplaced shielded authorization mode"
  let some selected := AuthorizationMode.select flags | throw "conflicting shielded authorization modes"
  unless selected.sapling != .compareProofs do throw "unsupported Sapling authorization mode"
  let action ← match selected.action with
    | .native => pure none
    | .fullLocal =>
      let some verify := actionCheck | throw "unsupported: local Action authorization unavailable"
      pure (some verify)
    | _ => throw "unsupported Action proof mode for NU8"
  let redpallas ← if comparison then do
    let some check := compare | throw "unsupported: RedPallas comparison unavailable"
    pure (some check)
  else pure none
  return (⟨redpallas,action,selected.sapling,selected.sproutGroth16⟩,args)

def AuthorizationOptions.saplingKeys (options : AuthorizationOptions) :
    IO (Option Zcash.Validation.Historical.SaplingGroth16.Keys) :=
  if options.sapling == .fullLocal then some <$> Zcash.Runtime.Historical.RedJubjub.selectedKeys
  else pure none

def historicalAction (check : ActionCheck) : BranchProbe.ActionPolicy :=
  ⟨.fullLocal,check⟩

def sinsemillaOption : List String → Bool × List String
  | "--local-sinsemilla" :: rest => (true,rest)
  | args => (false,args)

def pedersenOption : List String → Bool × List String
  | "--local-pedersen" :: rest => (true,rest)
  | args => (false,args)

inductive HeaderMode where
  | native | lean | comparison
  deriving DecidableEq

def equihashOption : List String → HeaderMode × List String
  | "--local-equihash" :: rest => (.lean,rest)
  | "--compare-equihash" :: rest => (.comparison,rest)
  | args => (.native,args)

structure Providers where
  scripts : NU8PolicyProviders.Backends
  sapling : NoteTree.Backend
  action : NoteTree.Backend
  shielded : String
  headerCommand : Array String
  headerDeadline : IO.Ref Nat
  shieldedLimits : IO.Ref NU8MixedShieldedWire.Limits
  oldTranscriptLimit : IO.Ref Nat
  workers : Option Nat := none
  redpallas : Option LocalCheck := none
  localSinsemilla : Bool := false
  localRedJubjub : Bool := false
  localPedersen : Bool := false
  headerMode : HeaderMode := .native
  recoveryMode : NU8Recovery.Selection := {}
  batch : Option NU8BatchOwner.Handle := none
  localSapling : Option Zcash.Validation.Historical.SaplingGroth16.Keys := none

/-- Fixed operational choices and one immutable execution authority. The
older granular modes have a separate positional layout and never inherit
missing flags from the local profile. -/
structure WorkerOptions where private mk ::
  startup : Option ExecutionConfig.Startup
  signatures : Option Zcash.Validation.Historical.JoinSplitPlan.LocalSignatureMode := none
  script : Zcash.Validation.Historical.ScriptLocal.Profile := {}
  workers : Option Nat := none
  frameBytes : Nat
  spendBatch : Option NU8BatchOwner.Options := none
  localSinsemilla : Bool := false
  authorization : AuthorizationOptions
  localPedersen : Bool := false
  header : HeaderMode := .native
  recovery : NU8Recovery.Selection := {}
  localBonsai : Bool := false
  legacyH600 : Bool := false

/-- Both typed and positional callers select one complete local profile. -/
def localWorkerOptions (startup : ExecutionConfig.Startup) (action : ActionCheck)
    (workers : Option Nat) (frameBytes : Nat) (spendBatch : Option NU8BatchOwner.Options)
    (legacyH600 : Bool) : WorkerOptions :=
  {
    startup := some startup, script := Zcash.Validation.Historical.ScriptLocal.combined,
    workers, frameBytes, spendBatch,
    authorization := ⟨none,some action,startup.config.authorization.sapling,
      startup.config.authorization.sproutGroth16⟩,
    localSinsemilla := true, localPedersen := true, header := .lean,
    recovery := ⟨.lean,none⟩, legacyH600 }

private def operationalOptions (args : List String) : Except String
    (Option Nat × Nat × Option NU8BatchOwner.Options × List String) := do
  let (workers,args) ← NU8ParallelPool.options args
  let (limit,args) ← Report.frameOptions args
  let (batch,args) ← NU8BatchOwner.options args
  return (workers,limit,batch,args)

private def legacyOption : List String → Bool × List String
  | "--legacy-h600" :: rest => (true,rest)
  | args => (false,args)

def workerOptions (args : List String) (compare : Option LocalCheck)
    (actionCheck : Option ActionCheck) : Except String (WorkerOptions × List String) := do
  if let flag :: raw :: profile :: signatureFlag :: sdk :: rest := args then
    if ExecutionConfig.isFlag flag then
      let startup ← (ExecutionConfig.parse [flag,raw,profile,signatureFlag,sdk]).mapError (·.message)
      let some action := actionCheck | throw "unsupported: local Action authorization unavailable"
      let (workers,frameBytes,spendBatch,rest) ← operationalOptions rest
      let (legacyH600,rest) := legacyOption rest
      unless rest.all (fun arg => !arg.isEmpty && !arg.startsWith "--") do
        throw "unexpected local worker option"
      return (localWorkerOptions startup action workers frameBytes spendBatch legacyH600, rest)
  let some (args, signatures) := JoinSplitSignatures.options args
    | throw "expected JoinSplit signature deployment: legacy or modern"
  let (script,args) ← NU8ScriptBackend.options args
  let (workers,frameBytes,spendBatch,args) ← operationalOptions args
  let (localSinsemilla,args) := sinsemillaOption args
  let (authorization,args) ← authorizationOptions args compare actionCheck
  let (localPedersen,args) := pedersenOption args
  let (header,args) := equihashOption args
  let (recovery,args) := NU8Recovery.options args
  let (localBonsai,args) := match args with | "--local-bonsai" :: rest => (true,rest) | _ => (false,args)
  let (legacyH600,args) := legacyOption args
  if args.any ExecutionConfig.isFlag then throw ExecutionConfig.Error.arguments.message
  return ({
    startup := none, signatures, script, workers, frameBytes, spendBatch, localSinsemilla,
    authorization, localPedersen, header, recovery, localBonsai, legacyH600 }, args)

structure WorkerPaths where private mk ::
  historical : NU8Prefix.Inputs
  pq : String := ""
  binarySha : String := ""
  lockSha : String := ""
  shielded : String := ""

def localWorkerPaths (startup : ExecutionConfig.Startup) (advance : System.FilePath) : WorkerPaths :=
  ⟨⟨startup.profile,startup.raw,advance,"","",""⟩,"","","",""⟩

def workerPaths (options : WorkerOptions) (args : List String) : Except String WorkerPaths := do
  match options.startup with
  | some startup =>
    let [advance] := args | throw "expected advances after local worker options"
    return localWorkerPaths startup advance
  | none =>
    let [profile,initPath,advance,sha,blake,native,pq,binarySha,lockSha,shielded] := args
      | throw "expected profile initialize advances sha blake historical-native bonsai binary-sha lock-sha shielded-native"
    return ⟨⟨profile,initPath,advance,sha,blake,native⟩,pq,binarySha,lockSha,shielded⟩

def prepareSelectedReplay {execution : ExecutionConfig} (authorization : AuthorizationOptions)
    (opening : NU8Prefix.LocalReplayOpening execution)
    (supervision : Option NoteTree.Supervision) : IO NU8Prefix.ReplaySetup := do
  let sprout ← JoinSplitProofs.initializeRoute authorization.sproutGroth16
  let some keys ← authorization.saplingKeys | throw (IO.userError "local Sapling authorization unavailable")
  let phgr ← JoinSplitProofs.initializePhgrRoute execution.authorization.sproutPhgr
  NU8Prefix.prepareLocalReplay opening supervision keys sprout phgr

def prepareWorkerReplay (options : WorkerOptions) (paths : WorkerPaths) (cut : Option Nat)
    (supervision : Option NoteTree.Supervision) : IO NU8Prefix.ReplaySetup := do
  match options.startup with
  | some startup =>
    let opening ← NU8Prefix.openLocalReplay startup.profile startup.raw options.legacyH600 cut startup.config
    prepareSelectedReplay options.authorization opening supervision
  | none =>
    let sprout ← JoinSplitProofs.initializeRoute options.authorization.sproutGroth16
    let sapling ← options.authorization.saplingKeys
    NU8Prefix.prepareReplay paths.historical options.legacyH600 cut supervision options.localPedersen
      options.script sapling sprout options.signatures

def replayPrepared (options : WorkerOptions) (paths : WorkerPaths) (setup : NU8Prefix.ReplaySetup) :
    IO NU8Prefix.Replay := do
  let file ← IO.FS.Handle.mk paths.historical.advance .read
  let use ← if options.startup.isSome then pure id
    else NU8Prefix.historicalUse options.localSinsemilla options.localPedersen
  NU8Prefix.replayFile setup file use (options.authorization.action.map historicalAction)

def setupProviders (options : WorkerOptions) (paths : WorkerPaths)
    (localSapling : Option Zcash.Validation.Historical.SaplingGroth16.Keys)
    (supervision : Option NoteTree.Supervision) (batch : Option NU8BatchOwner.Handle)
    (headerCommand : Array String) (deadlineMs : Nat) (limits : NU8MixedShieldedWire.Limits)
    (oldLimit : Nat) : IO Providers := do
  let localMode := options.startup.isSome
  let native := paths.historical.native
  let scripts ← if localMode then NU8PolicyProviders.setupLocal else
    NU8PolicyProviders.setup native paths.pq paths.binarySha paths.lockSha "crates/bonsai-native/Cargo.lock"
      true options.localBonsai options.script
  let trees := fun (b : NoteTree.Backend) => (supervision.map b.supervise).getD b.strict
  let sapling ← if localMode then NoteTree.Backend.createLocal else trees <$> NoteTree.Backend.createSapling native
  let action ← if localMode then NoteTree.Backend.createLocal else trees <$> NoteTree.Backend.create native
  return {
    scripts, sapling, action
    shielded := if localMode then "" else paths.shielded
    headerCommand := if localMode then #[] else headerCommand
    headerDeadline := ← IO.mkRef deadlineMs, shieldedLimits := ← IO.mkRef limits
    oldTranscriptLimit := ← IO.mkRef oldLimit, workers := options.workers, batch, localSapling
    redpallas := options.authorization.redpallas, localSinsemilla := options.localSinsemilla
    localRedJubjub := options.authorization.sapling == .compareSignatures, localPedersen := options.localPedersen
    headerMode := options.header, recoveryMode := options.recovery }

/-- Operations for which a provider can be reached by this selection.
An empty list requires both the complete Action/Sapling strategy and the
local realizations of the other validation operations. -/
def externalOperations (p : Providers) (action : Option ActionCheck) : List String :=
  (if p.headerMode != .lean then ["equihash"] else []) ++
  (if p.scripts.legacy.script.hash.isNone then ["script-hash"] else []) ++
  (if p.scripts.legacy.script.verify.isNone then ["script-signature"] else []) ++
  (if !p.scripts.pq.mode.localHash then ["pq-hash"] else []) ++
  (match p.scripts.pq.mode with | .native => ["pq-signature"] | _ => []) ++
  (if p.localSapling.isNone then ["sapling-authorization"] else []) ++
  (if action.isNone then ["action-authorization"] else []) ++
  (if !p.localPedersen then ["sapling-tree"] else []) ++
  (if !p.localSinsemilla then ["action-tree"] else []) ++
  (if p.recoveryMode.mode != .lean then ["ironwood-recovery"] else [])

def releaseOperations (p : Providers) (action : Option ActionCheck) (fields : Fields) : Fields :=
  if p.scripts.pq.mode.localHash then ("externalOperations",toJson (externalOperations p action)) :: fields
  else fields

/-- Stable, machine-readable projection of the reached domain error. -/
def modernCause (e : Failure) : Json :=
  match e with
  | .rejected (.inventory reason) =>
    let pool := match reason with | .anchor p | .duplicate p => p
    let name := match pool with | .sapling => "sapling" | .orchard => "orchard" | .ironwood => "ironwood"
    (causeJson e.category (Rule.inventory reason).code).setObjVal! "pool" (.str name)
  | .rejected r =>
    let pool := r.actionPool.map fun p => match p with | .orchard => "orchard" | .ironwood => "ironwood"
    causeJson e.category r.code r.occurrence r.site none pool
  | .malformed (.block (.transaction ordinal _)) | .malformed (.v7Payload ordinal _)
  | .malformed (.resolverFrame ordinal _) => causeJson e.category "wire" (some ordinal)
  | .malformed (.block _) => causeJson e.category "wire"
  | .timeDeferred => causeJson e.category "time"
  | .context k => causeJson e.category k.code
  | .quota q => causeJson e.category q.resource.code none none (some q)
  | .unsupported _ | .deployment _ => causeJson e.category "deployment"
  | .unsupportedCause k _ => causeJson e.category k.code
  | .provider _ => causeJson e.category "provider"
  | .operational _ => causeJson e.category "incomplete"
  | .operation k _ => causeJson e.category k.code
  | .stale _ => causeJson e.category "stale"

private def failure : Failure → String × String
  | .timeDeferred => ("timeDeferred","local-future")
  | .malformed (.block _) | .malformed (.resolverFrame ..) => ("rejected","wire")
  | .malformed (.v7Payload ..) => ("rejected","payload")
  | .rejected e => ("rejected",e.diagnostic)
  | .unsupported e | .unsupportedCause _ e => ("unsupported",e)
  | .deployment e => ("unsupported",e.code)
  | .context e => ("unsupported",e.code)
  | .quota q => ("operational",quotaDiagnostic q)
  | .operational e | .operation _ e => ("operational",e)
  | .provider e => ("provider",e)
  | .stale e => ("stale",e)

private def headerWire (r : Header.Request) : Json := Json.mkObj [
  ("job",toJson r.job),("raw",.str (encodeHex r.raw)),("n",toJson r.n),("k",toJson r.k)]

private def equihash (command : Array String) (deadline : IO.Ref Nat)
    (log : IO.Ref (List (String × Json))) (r : Header.Request) : IO Header.Reply := do
  let row := headerWire r
  let deadlineMs ← deadline.get
  deadline.set 60000
  try
    IO.FS.withTempFile fun file input => IO.FS.withTempFile fun _ output => do
      file.putStr (NU8Framing.line row)
      file.flush
      let bound := NU8Framing.extent row + 32
      let sent ← NU8Framing.supervise (#["-I","-S","-B","tools/nu8_transport_exchange.py","--json-spool",
        toString deadlineMs,toString bound,"1048576",input.toString,output.toString] ++ command)
      match sent with
      | .error "capability" => return .operational "Equihash capability"
      | .error "timeout" => return .operational "Equihash timeout"
      | .error "limit" => return .operational "Equihash limit"
      | .error "cancelled" => return .operational "Equihash cancelled"
      | .error "retirement" => return .operational "Equihash retirement"
      | .error _ => return .unavailable "Equihash process"
      | .ok () =>
        let .ok j := Json.parse (← IO.FS.readFile output) | return .unavailable "Equihash response"
        log.modify (("equihash",j) :: ·)
        let .ok echo := j.getObjVal? "request" | return .unavailable "Equihash owner"
        let .ok valid := j.getObjValAs? Bool "valid" | return .unavailable "Equihash capability"
        if echo != row || j.getObj?.toOption.map (·.size) != some 2 then return .unavailable "Equihash association"
        return .result r valid
  catch _ => return .operational "Equihash spool"

private def observedReply : Header.Reply → Json
  | .result r valid => .mkObj [("request",headerWire r),("valid",toJson valid)]
  | .unavailable e => .mkObj [("provider",.str e)]
  | .operational e => .mkObj [("operational",.str e)]

private def observeEquihash (session : Nat) (log : IO.Ref (List (String × Json))) :
    ProtocolEquihash.Observer IO := fun r e => do
  let w := e.work
  log.modify (("localEquihash",.mkObj [
    ("implementation",.str "lean-equihash-counted"),("session",toJson session),
    ("request",headerWire r),("profile",toJson (e.profile.map (fun p => [p.params.n,p.params.k]))),
    ("result",observedReply (e.reply r)),
    ("work",.mkObj [("decodedIndices",toJson w.decodedIndices),("decodedBits",toJson w.decodedBits),
      ("leafHashes",toJson w.leafHashes),("compressions",toJson w.compressions),
      ("xorBits",toJson w.xorBits),("duplicateComparisons",toJson w.duplicateComparisons),
      ("orderComparisons",toJson w.orderComparisons)])]) :: ·)

/-- Select before validation, once for every attempt regardless of the later
authorization strategy. The local-only branch never constructs a native call. -/
def headerExchange (mode : HeaderMode) (command : Array String) (deadline : IO.Ref Nat)
    (session : Nat) (log : IO.Ref (List (String × Json))) : Header.Request → IO Header.Reply :=
  match mode with
  | .native => equihash command deadline log
  | .lean => fun r => ProtocolEquihash.exchange (observeEquihash session log) r
  | .comparison => ProtocolEquihash.compare (observeEquihash session log) fun r => do
    let result ← equihash command deadline log r
    log.modify (("equihashComparison",.mkObj [("implementation",.str "native-equihash"),
      ("result",observedReply result)]) :: ·)
    return result

private def oldRecord (r : OldScript.Record) : Report.Document :=
  Report.object [("transaction",Report.value r.occurrence),("input",Report.value r.input),
    ("events",Report.array fun emit => do
      for event in r.events do emit (Report.json (ScriptBackend.eventJson event)))]

private def logTransparent (log : Log) (t : NU8Transparent.Collected) : IO Unit := do
  log.document "old" (Report.array fun emit => do
    for r in t.old.records do emit (oldRecord r))
  log.modify (("transparent",NU8PolicyProviders.report t.observations) :: ·)

private def gateBeforeRecovery (p : Providers) : Bool :=
  p.recoveryMode.mode != .native && !p.localRedJubjub && p.localSapling.isNone

private def pallasBeforeRecovery (p : Providers) : Bool :=
  gateBeforeRecovery p && (p.localSinsemilla || p.redpallas.isSome)

/-- Interpret reached shielded receipts in source order before allowing an
opt-in recovery result to determine the outcome. The RedJubjub collector
already does this in its per-job join. Native recovery retains its original
collection order and the ordinary authorization finisher. -/
private def shieldedCheck (p : Providers) (plan : MixedShielded.Plan)
    (es : List MixedShielded.Evidence) : RedPallas.Report :=
  if pallasBeforeRecovery p then RedPallas.inspect plan es
  else if gateBeforeRecovery p then ⟨(MixedShielded.finish plan es).mapError mixedError, []⟩
  else ⟨.ok (), []⟩

private def checkBeforeRecovery (p : Providers) (log : Log) (plan : MixedShielded.Plan)
    (es : List MixedShielded.Evidence) : IO (Except Failure Unit) := do
  let checked := shieldedCheck p plan es
  if pallasBeforeRecovery p then
    log.modify (("redpallas",.arr (checked.observations.toArray.map NU8RedPallas.render)) :: ·)
  return checked.result

/-- Scheduling may change how a family obtains its typed transcript, not the
barriers, one-shot debits, error precedence or the private issuance path. -/
private structure Engines where
  scripts : NU8PolicyProviders.Backends → String → Json → Policy.Prepared → Nat →
    IO (Except NU8Transparent.CollectFailure NU8Transparent.Collected)
  bundles : NU8MixedShieldedWire.Limits → String → MixedShielded.Plan → IO.Ref (List Json) →
    IO (Except Failure (List MixedShielded.Evidence × List Json))
  recovery : NU8Recovery.Selection → String → NU8ParallelWire.RecoveryCollector

private def logScope (log : Log) (original : Json) (c : Economics.Candidate)
    (coins : Report.Document) : IO Unit := do
  log.document "resolution" coins
  log.modify ([("scope",original),("deferred",toJson c.schedule.deferred),
    ("fdldf",toJson c.schedule.fdldf),("revision",.str c.schedule.revision)] ++ ·)

private def withTransparent (run : Engines) (p : Providers) (session : Nat) (log : Log)
    (c : Economics.Candidate) (next : NU8Transparent.Collected → IO (Except Failure α)) :
    IO (Except Failure α) := do
  let job := c.original.input.job
  let id := s!"{session}:{job}"
  let original := Json.mkObj [("session",toJson session),("generation",toJson job),
    ("block",.str c.prepared.block.headerId.displayHex),("fingerprint",.str c.prepared.block.fingerprint.displayHex)]
  let .ok coins := TypedCoinReport.reportDocument id c.prepared.request.parent c.prepared.proposal
    | return .error (.operational "coin observation")
  logScope log original c coins
  let oldLimit ← p.oldTranscriptLimit.get
  let collected ← run.scripts p.scripts id original c.prepared oldLimit
  match collected with
  | .error (.oldResource _) => p.oldTranscriptLimit.set NU8OldScript.maxTranscriptBytes
  | .ok t => unless t.old.records.isEmpty do p.oldTranscriptLimit.set NU8OldScript.maxTranscriptBytes
  | _ => pure ()
  let t ← match collected with
    | .error (.oldResource e) => return .error (.operational e)
    | .error (.operational e) => return .error (.operational e)
    | .error (.provider e) => return .error (.provider e)
    | .error (.oldPlan _) => return .error (.provider "old script collection")
    | .ok t => pure t
  logTransparent log t
  match (Transparent.checkLocal p.scripts.legacy.script c.prepared p.scripts.pq.identity t.answers t.old).mapError
      transparentError with
  | .error e => return .error e
  | .ok _ => next t

private def collectWithGate (run : Engines) (p : Providers) (session : Nat) (log : Log)
    (shieldedGate : MixedShielded.Plan → List MixedShielded.Evidence → IO (Except Failure Unit))
    (c : Economics.Candidate) (plan : MixedShielded.Plan) : IO (Except Failure Answers) :=
  withTransparent run p session log c fun t => do
    let shieldedTrace ← IO.mkRef []
    let limits ← p.shieldedLimits.get
    unless (MixedShielded.jobs plan).isEmpty do p.shieldedLimits.set NU8MixedShieldedWire.productionLimits
    let shieldedResult ← run.bundles limits p.shielded plan shieldedTrace
    let rows ← shieldedTrace.get
    unless rows.isEmpty do log.modify (("shielded",toJson rows) :: ·)
    let (shielded,rows) ← match shieldedResult with
      | .error e => return .error e
      | .ok pair => pure pair
    if rows.isEmpty then log.modify (("shielded",toJson rows) :: ·)
    match ← shieldedGate plan shielded with
    | .error e => return .error e
    | .ok _ => pure ()
    let trace ← IO.mkRef []
    let recovery ← run.recovery p.recoveryMode p.shielded c.job trace
    let exchanges ← trace.get
    log.modify (("recovery",toJson exchanges) :: ·)
    return recovery.map fun replies => ⟨t.answers,t.old,shielded,replies⟩

private def collectWith (run : Engines) (p : Providers) (session : Nat) (log : Log) :=
  collectWithGate run p session log (checkBeforeRecovery p log)

private def nativeBundles (collect : NU8MixedShieldedWire.Limits → String → MixedShielded.Plan →
    IO.Ref (List Json) → IO (Except String (List MixedShielded.Evidence × List Json))) :
    NU8MixedShieldedWire.Limits → String → MixedShielded.Plan → IO.Ref (List Json) →
    IO (Except Failure (List MixedShielded.Evidence × List Json)) :=
  fun limits native plan trace => do
    return (← collect limits native plan trace).mapError NU8LocalSapling.wireFailure

private def ordinaryEngines : Engines :=
  ⟨@NU8Transparent.collect,nativeBundles NU8MixedShieldedWire.runWithTrace,NU8Recovery.selected⟩

private def collect := collectWith ordinaryEngines

private def collectComparison (session : Nat) (observe : NU8RedJubjub.Observers) :=
  collectWith {ordinaryEngines with bundles := nativeBundles (NU8RedJubjub.run session none observe)}

private def realization (p : Providers) : Parallel.Realization :=
  let pq := p.scripts.pq
  let mode : Parallel.PQRealization := match pq.mode with
    | .native => .native
    | .localBonsai identity => .localBonsai identity
    | .local identity => .local identity
  ⟨p.scripts.legacy.path,pq.native,pq.lockFile,pq.build,mode,p.shielded,p.scripts.legacy.script.name⟩

private def planLimits (p : Providers) (workers : Nat) : IO Parallel.Limits := do
  let k ← p.shieldedLimits.get
  return {
    workers, oldTranscriptBytes := ← p.oldTranscriptLimit.get
    shielded := ⟨k.requestBytes,k.outputBytes,k.stderrBytes,k.deadlineMs,k.itemBound⟩ }

private def schedule (p : Providers) (session workers : Nat) (log : Log) (c : Economics.Candidate)
    (plan : MixedShielded.Plan) (comparison : Option NU8RedJubjub.Observers := none)
    (authorization : Option (Zcash.Validation.Historical.SaplingGroth16.Keys ×
      NU8RedJubjub.Observers × NU8LocalSapling.Trace) := none) :
    IO (Except Failure Answers) := do
  let impl := realization p
  let k ← p.shieldedLimits.get
  let limits : Parallel.Limits := {
    workers, oldTranscriptBytes := ← p.oldTranscriptLimit.get
    shielded := ⟨k.requestBytes,k.outputBytes,k.stderrBytes,k.deadlineMs,k.itemBound⟩ }
  let pool ← NU8ParallelPool.create (Parallel.Plan.ofPrepared session impl limits c plan)
  let bundles := match authorization with
    | some (keys,observe,trace) => NU8LocalSapling.run session (some pool) observe keys trace
    | none => nativeBundles (match comparison with
        | none => NU8ParallelWire.shielded pool
        | some observe => NU8RedJubjub.run session (some pool) observe)
  let run : Engines := ⟨NU8ParallelVM.collect pool,bundles,NU8ParallelWire.recoverySelected pool⟩
  try collectWith run p session log c plan
  finally
    let report ← pool.report
    log.modify (("parallel",report) :: ·)

private def actionObservationKey := "localAction:row"

private def actionObserver (log : Log) : NU8LocalAction.Observer := fun row =>
  log.modify ((actionObservationKey,row) :: ·)

private def collectLocalActions (p : Providers) (session : Nat) (log : Log)
    (observe : NU8RedJubjub.Observers) (localTrace : NU8LocalSapling.Trace)
    (check : ActionCheck) (c : Economics.Candidate) (plan : MixedShielded.Plan) :
    IO (Except Failure Answers) := do
  let bundles pool limits native plan trace :=
    let sapling := p.localSapling.map fun keys =>
      NU8LocalSapling.check keys session plan localTrace
    let actions := (LocalActionCheck.covers, NU8LocalAction.check check session plan (actionObserver log))
    NU8LocalSapling.runSelected session pool observe sapling (some actions)
      p.localRedJubjub limits native plan trace
  -- Bind the successful local result to the complete selected inventory and
  -- session. `bundles` has already checked each reached native or local row.
  let joined := fun plan rows => pure (ActionLocalSelection.check session plan rows)
  match p.workers with
  | none => collectWithGate {ordinaryEngines with bundles := bundles none} p session log joined c plan
  | some workers =>
    let limits ← planLimits p workers
    let pool ← NU8ParallelPool.create (Parallel.Plan.ofPrepared session (realization p) limits c plan)
    let engines : Engines :=
      ⟨NU8ParallelVM.collect pool,bundles (some pool),NU8ParallelWire.recoverySelected pool⟩
    try collectWithGate engines p session log joined c plan
    finally log.modify (("parallel",← pool.report) :: ·)

private def batchFullCheck (p : Providers) (observe : NU8RedJubjub.Observers) :
    NU8BatchWire.ExtraCheck := fun i j e => do
  if p.localRedJubjub && j.pool == .sapling then
    let report := RedJubjub.checkJob i j e
    observe.sapling report.observations
    return report.result
  else if j.pool != .sapling then
    if let some action := observe.action then
      let report := RedPallas.checkJob i j e
      action report.observations
      return report.result
    else return .ok ()
  else return .ok ()

private def batchResidualCheck (observe : NU8RedJubjub.Observers) : NU8BatchWire.ExtraCheck :=
  fun i j e => do
    let some record := observe.action | return .ok ()
    unless RedPallas.supported j do return .error (.unsupported "shielded signature variant")
    let .ok prepared := Pallas.prepareJob Zcash.Validation.Historical.Pallas.realization j
      | return .error (.provider "shielded concrete correspondence")
    let some expected := prepared.expected | return .error (.provider "shielded concrete correspondence")
    let calls := expected.calls.filter fun c => match c.role with
      | .aggregateProof | .binding => true
      | _ => false
    unless calls == e.receipts.map (·.call) do return .error (.provider "shielded concrete correspondence")
    let report := RedPallas.checkCalls i j calls e.receipts
    record report.observations
    return report.result

private structure BatchLifetime where
  claim : IO Bool
  retire : IO Unit

private def collectBatchWithAction (p : Providers) (h : NU8BatchOwner.Handle) (log : Log)
    (observe : NU8RedJubjub.Observers) (localTrace : NU8LocalSapling.Trace)
    (lifetime : IO.Ref (Option BatchLifetime))
    (localAction : Option (ActionCheck × Parallel.SpendBatch.Mode)) (plan : Parallel.Plan) :
    IO (Except Failure (Batch.Answers plan)) := do
  let c := plan.owner.candidate
  let use (engines : Engines) := withTransparent engines p plan.owner.session log c fun t => do
    let shieldedTrace ← IO.mkRef []
    let limits ← p.shieldedLimits.get
    unless plan.shielded.isEmpty do p.shieldedLimits.set NU8MixedShieldedWire.productionLimits
    let runLive (live : NU8BatchOwner.Token plan) : IO (Except Failure (Batch.Answers plan)) := do
      lifetime.set (some ⟨NU8BatchOwner.claim h live,NU8BatchOwner.retire h live⟩)
      let sapling := p.localSapling.map fun keys =>
        NU8LocalSapling.check keys plan.owner.session plan.mixed localTrace
      let result ← match localAction with
        | none =>
          NU8BatchWire.run h live limits p.shielded shieldedTrace (batchFullCheck p observe)
            (batchResidualCheck observe) sapling
        | some (check,mode) => do
          let collected ← NU8BatchWire.runLocalAction h live limits p.shielded shieldedTrace (batchFullCheck p observe)
            (batchResidualCheck observe) sapling check (actionObserver log)
          pure (collected.bind fun rows => (ActionLocalSelection.checkBatch mode plan rows).map fun _ => rows)
      let rows ← shieldedTrace.get
      let es ← match result with
        | .error e =>
          unless rows.isEmpty do log.modify (("shielded",toJson rows) :: ·)
          return .error e
        | .ok es =>
          log.modify (("shielded",toJson rows) :: ·)
          pure es
      let trace ← IO.mkRef []
      let recovery ← engines.recovery p.recoveryMode p.shielded c.job trace
      log.modify (("recovery",toJson (← trace.get)) :: ·)
      return recovery.map fun replies => ⟨t.answers,t.old,es,replies⟩
    match localAction with
    | none => runLive (← NU8BatchOwner.begin h plan)
    | some (_,mode) =>
      match ← NU8BatchOwner.beginSelected h plan mode with
      | .error f => return .error f
      | .ok live => runLive live
  match p.workers with
  | none => use ordinaryEngines
  | some _ =>
    let pool ← NU8ParallelPool.create plan
    try use ⟨NU8ParallelVM.collect pool,ordinaryEngines.bundles,NU8ParallelWire.recoverySelected pool⟩
    finally log.modify (("parallel",← pool.report) :: ·)

private def collectBatch (p : Providers) (h : NU8BatchOwner.Handle) (log : Log)
    (observe : NU8RedJubjub.Observers) (localTrace : NU8LocalSapling.Trace)
    (lifetime : IO.Ref (Option BatchLifetime)) (plan : Parallel.Plan) :
    IO (Except Failure (Batch.Answers plan)) :=
  collectBatchWithAction p h log observe localTrace lifetime none plan

private def charges (v : Policy.Charges) : Json := .mkObj [
  ("total",toJson v.total),("p2sh",toJson v.p2sh),("pq",toJson v.pq),
  ("dynamic",toJson v.dynamic),("covered",toJson v.covered)]

private def mmrWire (h : MMR) : Json := .mkObj [("branch",toJson h.branchId),
  ("root",.str h.root.displayHex),("leaves",toJson h.leafCount),("nodes",toJson h.nodeCount)]

private def close (p : Providers) : IO Unit := do
  try NU8PolicyProviders.stop p.scripts finally
    try p.sapling.stop finally p.action.stop

/-- The test runner can damage primitive observations, not the resolver,
state, validation algorithm or installation function. The production worker
exposes no such knob on its command line or transport. -/
abbrev ExchangeMap := Backend IO → Backend IO

private def attemptWithAction (p : Providers) (session : Nat) (traces : IO.Ref (Array Json))
    (exchange : ExchangeMap) (batch : Option NU8BatchOwner.Handle)
    (localAction : Option (ActionCheck × Option Parallel.SpendBatch.Mode)) (q : Scope)
    (record : Option (Report.AttemptRecord → IO Unit) := none) :
    IO (Except Failure (Ready q)) := do
  if p.localRedJubjub && p.localSapling.isSome then
    return .error (.unsupported "conflicting Sapling authorization modes")
  -- These allocations bind the tree round to the original attempt.
  -- Sapling authorization mode is independent of the tree exchange.
  let .ok job ← p.sapling.allocateJob | close p; return .error (.operational "Sapling round")
  let .ok paired ← p.action.allocateJob | close p; return .error (.operational "Action round")
  unless job == paired do
    close p
    return .error (.provider "tree sessions")
  let s ← IO.mkRef #[]
  let a ← IO.mkRef #[]
  let stages ← IO.mkRef (#[] : Array String)
  let log ← Log.create [("generation",toJson q.input.job),("treeJob",toJson job),
    ("profile",.str q.before.profile.profileSha256),("receivedAt",toJson q.receivedAt),
    ("height",toJson (q.before.height + 1)),("parent",.str q.before.tip.displayHex)]
  let checkPallas := localAction.isNone && (p.localSinsemilla || p.redpallas.isSome)
  let redjubjub ← IO.mkRef (#[] : Array Json)
  let checkedSapling ← IO.mkRef (#[] : Array Json)
  let redpallas ← IO.mkRef (#[] : Array Json)
  let observe : NU8RedJubjub.Observers := {
    sapling := fun rows => unless rows.isEmpty do redjubjub.modify (· ++ rows.toArray.map NU8RedJubjub.render),
    action := if checkPallas then some (fun rows =>
      unless rows.isEmpty do redpallas.modify (· ++ rows.toArray.map NU8RedPallas.render)) else none }
  let ordinary := match p.localSapling with
    | some keys => match p.workers with
      | none => collectWith {ordinaryEngines with
          bundles := NU8LocalSapling.run session none observe keys checkedSapling} p session log
      | some workers => fun c plan =>
          schedule p session workers log c plan none (some (keys,observe,checkedSapling))
    | none =>
      if p.localRedJubjub then
        match p.workers with
        | none => collectComparison session observe p session log
        | some workers => fun c plan => schedule p session workers log c plan (some observe)
      else
        match p.workers with
        | none => collect p session log
        | some workers => fun c plan => schedule p session workers log c plan
  let collect := match localAction with
    | none => ordinary
    | some (check,_) => collectLocalActions p session log observe checkedSapling check
  let backend : Backend IO := {
    send := Digest.send Digest.sha,
    header := headerExchange p.headerMode p.headerCommand p.headerDeadline session log.fields,
    build := p.scripts.pq.identity,
    collect,
    sapling := SaplingTree.exchange p.sapling (some s),
    action := p.action.exchange (some a), treeJob := job,
    milestone := fun step => stages.modify (·.push step),
    compare := fun h => do log.modify (("history",mmrWire h) :: ·); return .ok none }
  let selected := exchange (if p.localPedersen then
    ProtocolPedersen.withLocalTree backend (NU8ProtocolPedersen.observe s) else backend)
  let run (validate : IO (Except Failure (Ready q))) : IO (Except Failure (Ready q)) := do
    try
      if p.localPedersen then ProtocolPedersen.withProfile q validate else validate
    catch _ => pure (.error (.operational "native exchange"))
  let observed (validate : IO.Ref Json → IO (Except Failure (Ready q))) := do
    let observations ← IO.mkRef (Json.arr #[])
    let result ← run (validate observations)
    let rows ← observations.get
    log.modify (("redpallas", rows) :: ·)
    pure result
  let result ← if let some h := batch then do
    let selected := if p.localSinsemilla then ProtocolSinsemilla.withLocalTree selected
      (NU8ProtocolSinsemilla.observe a) else selected
    let limits ← planLimits p (p.workers.getD 1)
    let lifetime ← IO.mkRef none
    let checked ← do
      try
        let selectedAction := localAction.bind fun (check,mode) => mode.map (check, ·)
        let result ← run (validateBatchM
          ⟨selected,session,realization p,limits,
            collectBatchWithAction p h log observe checkedSapling lifetime selectedAction⟩ q)
        match result with
        | .error e => pure (.error e)
        | .ok ready =>
          let some issued ← lifetime.get | return .error (.stale "SpendAuth batch missing owner")
          if ← issued.claim then pure (.ok ready) else pure (.error (.stale "SpendAuth batch stale publication"))
      finally
        if let some issued ← lifetime.get then issued.retire
    log.document "batch" (← NU8BatchOwner.reportDocument h)
    log.modify ([("redpallas",.arr (← redpallas.get)),
      ("redjubjub",.arr (← redjubjub.get))] ++ ·)
    pure checked
  else if localAction.isSome || p.localRedJubjub || p.localSapling.isSome then do
    let selected := if p.localSinsemilla then ProtocolSinsemilla.withLocalTree selected
      (NU8ProtocolSinsemilla.observe a) else selected
    let result ← run (validateM selected q)
    if p.localRedJubjub then log.modify (("redjubjub",.arr (← redjubjub.get)) :: ·)
    if checkPallas then
      let actionRows ← redpallas.get
      log.modify (("redpallas",.arr actionRows) :: ·)
    pure result
  else if gateBeforeRecovery p then
    let selected := if p.localSinsemilla then ProtocolSinsemilla.withLocalTree selected
      (NU8ProtocolSinsemilla.observe a) else selected
    run (validateM selected q)
  else if p.localSinsemilla then
    observed (fun log => ProtocolSinsemilla.validateM selected q
      (NU8ProtocolSinsemilla.observe a) (NU8RedPallas.observe log))
  else
    match p.redpallas with
    | none => run (validateM selected q)
    | some check => observed (fun log => validateM (check log selected) q)
  let logged ← log.get
  let raw := NU8Prefix.sourceDigest q.input.cursor.bytes
  let origin : Fields := [("session",toJson session),("phase",.str "modern"),("raw",.str raw)] ++
    (if logged.any (fun field => field.1 == "scope") then [] else [("earlySource",.str raw)])
  let fields := [("sapling",.arr (← s.get)),("action",.arr (← a.get)),
    ("stages",toJson (← stages.get))] ++ origin ++ logged
  let fields ← if p.localSapling.isSome then do
      let localRows ← checkedSapling.get
      pure ([("saplingProofMode",Json.str "local-sapling"),("localSapling",Json.arr localRows)] ++ fields)
    else pure fields
  let fields := if localAction.isSome then
    let rows := logged.foldl (fun rows (key,row) => if key == actionObservationKey then row :: rows else rows) []
    [("actionAuthorizationMode",.str "local-action-authorization"),("localAction",toJson rows)] ++
      fields.filter (fun (key,_) => key != actionObservationKey)
    else fields
  let fields := if p.localSinsemilla then ("actionMode",.str "local-sinsemilla") :: fields else fields
  let fields := if p.localPedersen then ("saplingTreeMode",.str "local-pedersen") :: fields else fields
  let script := p.scripts.legacy.script
  let fields := if script.enabled then ("scriptMode",.str script.name) :: fields else fields
  let fields := releaseOperations p (localAction.map Prod.fst) fields
  let details ← match result with
    | .ok verified => pure [("status",.str "ok"),("block",.str (Ready.after verified).tip.displayHex),
        ("charges",charges verified.charges)]
    | .error e => do
      close p
      pure [("status",.str (failure e).1),("reason",.str (failure e).2),("cause",modernCause e)]
  let trace : Report.AttemptRecord := ⟨.mkObj (details ++ fields), ← log.documents.get⟩
  match record with
  | none =>
    let j ← Report.collect trace.document
    traces.modify (·.push j)
  | some emit => emit trace
  return result

private def attemptUsing (p : Providers) (session : Nat) (traces : IO.Ref (Array Json))
    (exchange : ExchangeMap) (batch : Option NU8BatchOwner.Handle) : Retained.Checker IO :=
  fun q => attemptWithAction p session traces exchange batch none q

private def attempt (p : Providers) (session : Nat) (traces : IO.Ref (Array Json))
    (exchange : ExchangeMap) : Retained.Checker IO := attemptUsing p session traces exchange none

private def attemptSelected (p : Providers) (session : Nat) (traces : IO.Ref (Array Json))
    (exchange : ExchangeMap) : Retained.Checker IO := fun q =>
  match p.batch with
  | none => attempt p session traces exchange q
  | some h => do
    let mode ← NU8BatchOwner.mode h
    attemptUsing p session traces exchange (if mode.isSome then some h else none) q

/-- The selected Action authority applies to this attempt only. Batch mode is
snapshotted at entry; the live owner refuses if it changes before issuance. -/
def attemptAuthorized (p : Providers) (action : Option ActionCheck) (session : Nat)
    (traces : IO.Ref (Array Json)) (exchange : ExchangeMap) : Retained.Checker IO := fun q =>
  match action with
  | none => attemptSelected p session traces exchange q
  | some check => do
    if p.redpallas.isSome then return .error (.unsupported "conflicting Action authorization modes")
    let mode ← match p.batch with
      | none => pure none
      | some h => NU8BatchOwner.mode h
    attemptWithAction p session traces exchange (if mode.isSome then p.batch else none) (some (check,mode)) q

private def attemptRecordAuthorized (p : Providers) (action : Option ActionCheck) (session : Nat)
    (traces : IO.Ref (Array Json)) (trace : Report.AttemptRecord → IO Unit) (exchange : ExchangeMap) :
    Retained.Checker IO := fun q => do
  if action.isSome && p.redpallas.isSome then
    return .error (.unsupported "conflicting Action authorization modes")
  let mode ← match p.batch with
    | none => pure none
    | some h => NU8BatchOwner.mode h
  let batch := if mode.isSome then p.batch else none
  attemptWithAction p session traces exchange batch (action.map (·,mode)) q (some trace)

private def exact (j : Json) (names : List String) : Except String Unit := do
  let obj ← j.getObj?
  unless obj.size == names.length && names.all (obj.contains ·) do throw "unexpected command fields"

private def input (j : Json) : Except String Retained.Input := do
  exact j ["sourceHex","receivedAt"]
  let receivedAt ← j.getObjValAs? Nat "receivedAt"
  if receivedAt ≥ 2^64 then throw "receivedAt out of range"
  return ⟨← decodeHex (← j.getObjVal? "sourceHex"),receivedAt⟩

private def batchMode (j : Json) : Except String (Option Parallel.SpendBatch.Mode) := do
  match ← j.getObjValAs? String "mode" with
  | "individual" => return none
  | "audit" => return some .strict
  | "conditional" => return some .conditional
  | _ => throw "unknown batch mode"

inductive SwitchPart where
  | begin
  | detach (handle : Nat)
  | block (input : Retained.Input)
  | finish
  | cancel

inductive Operation where
  | change (handles : List Nat) (blocks : List Retained.Input)
  | prepare (block : Retained.Input)
  | resume (block : Retained.Input)
  | batchMode (mode : Option Parallel.SpendBatch.Mode)
  | observe
  | cancel
  | cancelStaged
  | part (p : SwitchPart)

structure Command where
  session : Nat
  generation : Nat
  op : Operation

def decode (line : String) : Except String Command := do
  let j ← Json.parse line
  unless j.compress == line do throw "expected canonical JSONL"
  let session ← j.getObjValAs? Nat "session"
  let g ← j.getObjValAs? Nat "generation"
  let only := exact j ["op","session","generation"]
  let op ← match ← j.getObjValAs? String "op" with
    | "switch" => do
      exact j ["op","session","generation","detach","blocks"]
      let blocks ← j.getObjValAs? (List Json) "blocks"
      pure (.change (← j.getObjValAs? (List Nat) "detach") (← blocks.mapM input))
    | "switchBegin" => only *> pure (.part .begin)
    | "switchDetach" => do
      exact j ["op","session","generation","handle"]
      pure (.part (.detach (← j.getObjValAs? Nat "handle")))
    | "switchBlock" => do
      exact j ["op","session","generation","block"]
      pure (.part (.block (← input (← j.getObjVal? "block"))))
    | "switchEnd" => only *> pure (.part .finish)
    | "switchCancel" => only *> pure (.part .cancel)
    | "observe" => only *> pure .observe
    | "cancel" => only *> pure .cancel
    | "prepare" => do
      exact j ["op","session","generation","block"]
      pure (.prepare (← input (← j.getObjVal? "block")))
    | "resume" => do
      exact j ["op","session","generation","block"]
      pure (.resume (← input (← j.getObjVal? "block")))
    | "batchMode" => do
      exact j ["op","session","generation","mode"]
      pure (.batchMode (← batchMode j))
    | _ => throw "unknown command"
  return ⟨session,g,op⟩

def Command.matches (x : Command) (c : Retained.Controller) : Bool :=
  x.session == c.session && x.generation == c.generation

private structure Assembly where
  handles : List Nat := []
  blocks : List Retained.Input := []
  failure : Option Failure := none
  frameBytes : Nat := 0

private def Assembly.refuse (a : Assembly) (reason : Failure) : Assembly :=
  {frameBytes := a.frameBytes, failure := a.failure.or (some reason)}

private def readCommand (reader : Frames.Reader) : IO (Except String (Option Command) × Nat) := do
  match ← reader.readMeasured with
  | .eof => return (.ok none, 0)
  | .line line bytes => return ((decode line).map some, bytes)
  | .malformed reason bytes => return (.error reason, bytes)
  | .oversize bytes => return (.error "frame exceeds operational limit", bytes)

private def assemblyStep (c : Retained.Controller) (prev : Assembly) (next : Except String (Option Command))
    (width : Nat) : Sum Assembly (Except Failure Operation × Nat × Option (Command × Nat)) :=
  let current := {prev with frameBytes := max prev.frameBytes width}
  let stop := fun reason => .error (current.failure.getD (.operational reason))
  match next with
  | .error reason => .inl (current.refuse (.operational reason))
  | .ok none => .inr (stop "incomplete switch", current.frameBytes, none)
  | .ok (some x) =>
    match x.op with
    | .part .begin | .change .. | .prepare .. | .resume .. | .batchMode .. | .observe | .cancel | .cancelStaged =>
      .inr (.error (prev.failure.getD (.operational "interrupted switch")), prev.frameBytes, some (x,width))
    | .part part =>
      let a := if x.matches c then current else current.refuse (.stale "session/generation")
      match part with
      | .finish =>
        .inr (a.failure.elim (.ok (.change a.handles.reverse a.blocks.reverse)) .error, a.frameBytes, none)
      | .cancel => .inr (a.failure.elim (.ok .cancelStaged) .error, a.frameBytes, none)
      | .detach id =>
        .inl (if a.failure.isSome then a else if a.blocks.isEmpty then {a with handles := id :: a.handles}
          else a.refuse (.operational "detach after block"))
      | .block block => .inl (if a.failure.isSome then a else {a with blocks := block :: a.blocks})
      | .begin => .inr (stop "unexpected switch begin", current.frameBytes, none)

/-- Each open switch owns one invocation. A refused switch drains its
remaining parts, without retaining its rejected inputs or running a checker.
A following non-part command is returned to the worker rather than consumed. -/
private def assemble (reader : Frames.Reader) (c : Retained.Controller) (initial : Assembly) :
    IO (Except Failure Operation × Nat × Option (Command × Nat)) := do
  let mut prev := initial
  repeat
    let (next,width) ← readCommand reader
    match assemblyStep c prev next width with
    | .inl after => prev := after
    | .inr done => return done

structure Result where
  outcome : Retained.Outcome
  pending : Option Retained.Pending
  announced : Option Json := none
  committed : Bool := false
  status : String := "ok"

/-- The same pure admission used before creating a suspended attempt. No
provider or batch owner has run when this notice is returned. -/
def prepareNotice (c : Retained.Controller) (x : Retained.Input) : Except Failure Json := do
  let q := scope c.active.state.view c.generation x
  unless Supported q do throw (domainFailure q)
  let candidate ← Economics.staged (Digest.send Digest.sha) q
  let _ ← Header.prepare q candidate.prepared.block
  return headerWire (Header.request q candidate.prepared.block)

def operate (check : Retained.Checker IO) (c : Retained.Controller) (pending : Option Retained.Pending)
    (batch : Option NU8BatchOwner.Handle) (command : Except Failure Operation) : IO Result := do
  let refuse (e : Failure) : Result := ⟨⟨c,some e,0⟩,pending,none,false,"ok"⟩
  let op ← match command with
    | .ok op => pure op
    | .error e => return refuse e
  match op with
  | .observe => return {outcome := ⟨c,none,0⟩, pending}
  | .cancelStaged => return {outcome := ⟨c,none,0⟩, pending, status := "cancelled"}
  | .part _ => return refuse (.operational "unexpected switch part")
  | .cancel =>
    let some work := pending | return refuse (.stale "no outstanding job")
    unless work.generation == c.generation do return refuse (.stale "pending owner")
    return {outcome := ⟨RetainedCore.retire c,none,0⟩, pending := none, status := "cancelled"}
  | .batchMode mode =>
    let some h := batch | return refuse (.operational "batch unavailable")
    NU8BatchOwner.setMode h mode
    return {outcome := ⟨RetainedCore.retire c,none,0⟩, pending := none}
  | .change ids blocks =>
    match Retained.selectHandles c ids with
    | .error e => return refuse e
    | .ok keys =>
      let outcome ← Retained.switchM check c keys blocks
      return {outcome, pending, committed := outcome.failure.isNone && (!ids.isEmpty || !blocks.isEmpty)}
  | .prepare x =>
    if let some previous := pending then
      if previous.generation == c.generation then return refuse (.stale "already issued")
    match prepareNotice c x with
    | .error e => return refuse e
    | .ok job =>
      return {outcome := ⟨c,none,0⟩, pending := some (Retained.pending c x), announced := some job}
  | .resume x =>
    let some work := pending | return {(refuse (.stale "no outstanding job")) with pending := none}
    let outcome ← Retained.resumeM check c work c.session c.generation x
    return {outcome, pending := none, committed := outcome.failure.isNone}

/-- The nonzero-stream control has a different pre-H600 schedule. Its
supplied predecessor is never a certificate of that alternate ancestry. -/
inductive Basis where
  | historical | suppliedFunded

private def fundedProfile : String := include_str "../../../fixtures/nu8-economics/configured-regtest-nu8-funded.json"

private def startup (r : NU8Prefix.Replay) (basis : Basis) :
    IO (NU8Prefix.Replay × Zcash.Validation.Historical.State) := do
  let before := r.controller.active.state
  match basis with
  | .historical => return (r,before)
  | .suppliedFunded =>
    unless before.profile.profileSha256 == Zcash.Runtime.FeesProfile.baseSha256 &&
        before.profile.consensus.activations.nu8 == some 600 do
      throw (IO.userError "supplied control requires the expired-stream predecessor")
    let fingerprint := encodeHex (Digest.sha fundedProfile.toUTF8).val
    unless fingerprint == "e2f9817806dd36f96be3f99a92aa5f1f93095b1febe6c8124a92af78d3453421" do
      throw (IO.userError "funded profile digest mismatch")
    let j ← IO.ofExcept (Json.parse fundedProfile)
    let consensus ← IO.ofExcept (j.getObjVal? "consensus")
    let co ← IO.ofExcept (Protocol.decodeConsensus consensus)
    let profile : Zcash.Network.Historical.Profile := ⟨"configured-regtest-nu8-funded",fingerprint,co,false⟩
    -- Only the serializer's profile and the supplied predecessor change.
    -- The genuine historical branch records remain untouched.
    return ({ r with initial := { r.initial with profile }, consensus }, { before with profile })

open Report (Document array object value json)

private def describeAssurance (edge : RetainedCore.Edge) : Document :=
  let a := edge.checked.assurance
  let mode := if !a.batch.isEmpty then "conditional" else if a.audited then "audit" else "individual"
  let parent := match edge.before with | .historical s => s.tip | .modern s => s.tip
  object [("generation",value edge.issued),("parent",value parent.displayHex),("mode",value mode),
    ("tickets",array fun emit => do for ticket in a.tickets do emit (value ticket))]

private def assuranceFields (batch : Option NU8BatchOwner.Handle) (edges : List RetainedCore.Edge) :
    IO (List (String × Document)) :=
  match batch with
  | none => pure []
  | some h => do
    return [("batch",← NU8BatchOwner.reportDocument h),
      ("assurance",array fun emit => do for edge in edges do emit (describeAssurance edge))]

private def outcomeFrameData (invocation : Nat) (result : Result) : Report.Outcome :=
  let outcome := result.outcome
  let c := outcome.published
  let status := outcome.failure.elim result.status ((·.1) ∘ failure)
  ⟨invocation,[c.session,c.generation],status,outcome.progress,result.committed,none,Report.protocol⟩

private def replyFields (basis : String) (r : NU8Prefix.Replay) (past : Zcash.Chain.Historical.Branch.Path)
    (result : Result) (rows diagnostics : Document) : List (String × Document) :=
  let outcome := result.outcome
  let c := outcome.published
  let (mode,height,tip) := match c.active.state with
    | .historical s => ("historical",s.height,s.tip.displayHex)
    | .modern s => ("modern",s.height,s.tip.displayHex)
  let (kind,detail) := outcome.failure.elim (result.status,"") failure
  [("basis",value basis),("status",value kind),("reason",value detail),
    ("causeSchema",value (1 : Nat)),("cause",value (outcome.failure.map modernCause)),
    ("session",value c.session),("generation",value c.generation),("phase",value mode),("height",value height),
    ("tip",value tip),
    ("issued",array fun emit => do for edge in c.active.records do emit (value edge.issued)),
    ("progress",value outcome.progress),("observed",NU8Prefix.observe r c.active.state),
    ("attempts",rows),("diagnostics",diagnostics),("announced",value result.announced),
    ("monetary",NU8MonetaryReadback.report past past c.active.state c.active.records)]

private def acceptancePlan (c : Retained.Controller) (command : Except Failure Operation)
    (progress : Nat) : Option Document := do
  let .ok command := command | none
  let (op,base,blocks) ← match command with
    | .change ids blocks => do
      let keys ← (Retained.selectHandles c ids).toOption
      pure ("switch",(keys.getLast?.map (·.parent)).getD c.active.state,blocks)
    | .resume block => pure ("resume",c.active.state,[block])
    | _ => none
  let before := base.view
  return NU8Prefix.attemptPlan [c.session,c.generation] op before.height before.tip.displayHex
    blocks.length (array fun emit => do
      let mut remaining := progress + 1
      for block in blocks do
        if remaining == 0 then break
        emit (NU8Prefix.attemptInput block)
        remaining := remaining - 1)

private def replyDocument (basis : String) (r : NU8Prefix.Replay) (past : Zcash.Chain.Historical.Branch.Path)
    (result : Result) (batch : Option NU8BatchOwner.Handle)
    (attempts : Option Report.Attempts) (execution : Option ExecutionConfig := none)
    (plan : Option Document := none) : Document := fun write => do
  let assurance ← assuranceFields batch result.outcome.published.active.records
  let (rows, diagnostics) ← match attempts with
    | none => pure (Report.emptyAttempts, Report.emptyDiagnostics)
    | some a => a.snapshot
  object (replyFields basis r past result rows diagnostics ++ assurance ++
    plan.toList.map ("attemptPlan", ·) ++ NU8Prefix.executionFields r execution) write

private def reply (basis : String) (r : NU8Prefix.Replay) (past : Zcash.Chain.Historical.Branch.Path)
    (result : Result) (invocation frameBytes : Nat) (batch : Option NU8BatchOwner.Handle)
    (attempts : Option Report.Attempts := none) (execution : Option ExecutionConfig := none)
    (plan : Option Document := none) : IO Unit :=
  Report.deliver (outcomeFrameData invocation result) frameBytes
    (replyDocument basis r past result batch attempts execution plan)

private def fallbackAttempt (session : Nat) (q : Scope) (checked : Except Failure (Ready q)) :
    Report.AttemptRecord :=
  let raw := NU8Prefix.sourceDigest q.input.cursor.bytes
  ⟨Json.mkObj [
    ("session",toJson session),("generation",toJson q.input.job),("height",toJson (q.before.height + 1)),
    ("parent",toJson q.before.tip.displayHex),("receivedAt",toJson q.receivedAt),
    ("profile",toJson q.before.profile.profileSha256),("phase",toJson "modern"),
    ("raw",toJson raw),("earlySource",toJson raw),
    ("cause",match checked with | .error e => modernCause e | .ok _ => .null),
    ("status",toJson (match checked with | .error e => (failure e).1 | .ok _ => "ok"))],[]⟩

private def observedCheck (p : Providers) (action : Option ActionCheck) (session : Nat)
    (exchange : ExchangeMap) (attempts : Report.Attempts)
    (execution : Option ExecutionConfig := none) : Retained.Checker IO := fun q => do
  let record ← IO.mkRef (none : Option Report.AttemptRecord)
  let trace ← IO.mkRef #[]
  let checked ← attemptRecordAuthorized p action session trace (record.set ∘ some) exchange q
  let row := match ← record.get with
    | some row => row
    | none => fallbackAttempt session q checked
  if ← attempts.record (NU8Prefix.withAttemptFields execution row) then return checked
  close p
  return .error (.operation .spool "attempt spool")

/-- Return the actual controller read from the installation cell at EOF. -/
def serve (p : Providers) (action : Option ActionCheck) (exchange : ExchangeMap)
    (label : String) (replay : NU8Prefix.Replay) (past : Zcash.Chain.Historical.Branch.Path)
    (initial : Retained.Controller) (reader : Frames.Reader)
    (execution : Option ExecutionConfig := none) : IO Retained.Controller := do
  reply label replay past {outcome := ⟨initial,none,0⟩, pending := none, status := "initialized"} 0 0 p.batch
    (execution := execution)
  let installed ← IO.mkRef ((initial, none) : Retained.Controller × Option Retained.Pending)
  let mut invocation := 1
  let mut lookAhead : Option (Command × Nat) := none
  repeat
    let (c,pending) ← installed.get
    let (read, bytes) ← match lookAhead with
      | none => readCommand reader
      | some (x,width) => pure (.ok (some x),width)
    lookAhead := none
    let (command,width,next) ← match read with
      | .ok none => break
      | .error why => pure (.error (.operational why),bytes,none)
      | .ok (some x) =>
        if let .part .begin := x.op then
          assemble reader c {
            frameBytes := bytes
            failure := if x.matches c then none else some (.stale "session/generation") }
        else
          pure (if x.matches c then .ok x.op else .error (.stale "session/generation"),bytes,none)
    lookAhead := next
    Report.withAttempts fun attempts =>
      discard <| Report.publishThenReport (do
        let result ← operate (observedCheck p action c.session exchange attempts execution) c pending p.batch command
        installed.set (result.outcome.published,result.pending)
        return result) fun result =>
          let plan := if execution.isSome && c.generation != result.outcome.published.generation then
            acceptancePlan c command result.outcome.progress else none
          reply label replay past result invocation width p.batch (some attempts) (plan := plan)
    invocation := invocation + 1
  return (← installed.get).1

/-- Diagnose deployment capabilities without launching providers, importing a
parent or asking the header checker to decide if a block is invalid. -/
private def report (path : System.FilePath) (h : Nat) : IO Unit := do
  let bytes ← IO.FS.readBinFile path
  let .ok profile := NU8Prefix.decodeProfile bytes
    | return ← IO.println (Json.mkObj [("status",.str "malformed"),("reason",.str "profile")]).compress
  let (status,reason) := match Deployment.select profile h with
    | .ok .historical => ("historical","")
    | .ok (.modern _) => ("modern","")
    | .error (.deployment .parameters) => ("malformed","parameters")
    | .error e => failure e
  IO.println (Json.mkObj [("status",.str status),("reason",.str reason),
    ("activation",toJson profile.consensus.activations.nu8),("stop",toJson profile.consensus.nu8Stop)]).compress

/-- Run the acceptance worker from its selected startup through the returned
installed controller. The simulator and production command use this endpoint. -/
def runWorker (options : WorkerOptions) (paths : WorkerPaths) (exchange : ExchangeMap)
    (basis : Basis) (headerCommand : Array String) (headerDeadlineMs : Nat)
    (shieldedLimits : NU8MixedShieldedWire.Limits) (oldTranscriptLimit : Nat) :
    IO Retained.Controller := do
  if options.startup.isSome then
    if let .suppliedFunded := basis then
      throw (IO.userError "local validation requires an original funded history")
  let setup ← prepareWorkerReplay options paths none none
  let replay ← try replayPrepared options paths setup finally NU8Prefix.stopReplay setup.providers none
  let (replay,before) ← startup replay basis
  let co := before.profile.consensus
  let label := match basis with
    | .suppliedFunded => "supplied-funded"
    | .historical =>
      if co.subsidy.fundingStreams.any (Economics.redirected co (before.height + 1))
      then "funded-history" else "historical"
  let session := (← IO.getRandomBytes 8).toUInt64LE!.toNat
  let batch ← options.spendBatch.mapM (NU8BatchOwner.create session)
  let initial := Retained.Controller.start session before
  let p ← setupProviders options paths setup.providers.localSapling none batch headerCommand
    headerDeadlineMs shieldedLimits oldTranscriptLimit
  let past := { replay.controller.active with state := before }
  try
    serve p options.authorization.action exchange label replay past initial
      (← Frames.Reader.ofStream (← IO.getStdin) (options.frameBytes - 1)) setup.providers.execution
  finally close p

/-- Test callers may supply a bounded native header provider. Production
uses the fixed provider for native or strict comparison mode only. -/
def runWithProviders (args : List String) (exchange : ExchangeMap) (basis : Basis)
    (headerCommand : Array String) (headerDeadlineMs : Nat)
    (shieldedLimits : NU8MixedShieldedWire.Limits)
    (oldTranscriptLimit : Nat := NU8OldScript.maxTranscriptBytes)
    (localCheck : Option LocalCheck := none) (actionCheck : Option ActionCheck := none) : IO Unit := do
  let (options,args) ← IO.ofExcept (workerOptions args localCheck actionCheck)
  if let ["--deployment",profile,height] := args then
    let some h := height.toNat? | throw (IO.userError "expected candidate height")
    return ← report profile h
  let paths ← IO.ofExcept (workerPaths options args)
  discard <| runWorker options paths exchange basis headerCommand headerDeadlineMs shieldedLimits oldTranscriptLimit

def runWith (args : List String) (exchange : ExchangeMap) (basis : Basis)
    (localCheck : Option LocalCheck := none) (actionCheck : Option ActionCheck := none) : IO Unit :=
  runWithProviders args exchange basis #["python3","-I","-S","-B","tools/nu8_header_provider.py"]
    60000 NU8MixedShieldedWire.productionLimits (localCheck := localCheck) (actionCheck := actionCheck)

def run (args : List String) (localCheck : Option LocalCheck := none)
    (actionCheck : Option ActionCheck := none) : IO Unit :=
  runWith args id .historical localCheck actionCheck

end Zcash.Runtime.NU8Acceptance
