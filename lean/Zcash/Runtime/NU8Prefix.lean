module

public import Zcash.Runtime.NU8ProtocolSinsemilla
import Zcash.Runtime.NU8ProtocolPedersen
public import Zcash.Experimental.NU8.Acceptance.Domain
public import Zcash.Experimental.NU8.Acceptance.Digest
public import Zcash.Experimental.NU8.Acceptance.RetainedCore
public import Zcash.Runtime.NU8Report
import all Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.Historical.BranchReport
public import Zcash.Runtime.Historical.ExecutionConfig
public import Zcash.Runtime.Historical.BranchReplay
public import Zcash.Validation.Historical.LocalHeader
public import Zcash.Validation.Historical.ConcretePedersen
public import Zcash.Validation.Historical.ConcreteSprout
public import Zcash.Validation.Historical.SaplingGroth16.Route
import Zcash.Runtime.FeesProfile

public section
namespace Zcash.Runtime.NU8Prefix

open Lean Zcash.Types Zcash.Runtime.Historical
open Zcash.Chain.Historical.Branch
open Zcash.Experimental.NU8
open Zcash.Validation.Historical

structure Inputs where
  profile : System.FilePath
  initPath : System.FilePath
  advance : System.FilePath
  sha : String
  blake : String
  native : String

structure Replay where
  initial : Zcash.Validation.Historical.State
  consensus : Json
  controller : Controller

private def profileDocument (bytes : ByteArray) : Except String (Zcash.Network.Historical.Profile × Json) := do
  let some text := String.fromUTF8? bytes | throw "profile encoding"
  let j ← Json.parse text
  let network ← j.getObjVal? "network"
  let consensus ← j.getObjVal? "consensus"
  return (⟨← j.getObjValAs? String "profileId", Protocol.hexOfBytes (Acceptance.Digest.sha bytes).val,
    ← Protocol.decodeConsensus consensus, ← network.getObjValAs? Bool "zebraCompatible"⟩, consensus)

/-- Bind original file bytes, not a JSON reserialization. Only typed
consensus fields affect deployment selection. -/
def decodeProfile (bytes : ByteArray) : Except String Zcash.Network.Historical.Profile :=
  Prod.fst <$> profileDocument bytes

structure Admission where
  consensus : Json
  deployment : Zcash.Network.Historical.Profile
  last : Nat

inductive AdmissionError where
  | malformed (reason : String)
  | deployment (cause : Acceptance.DeploymentFailure)

def AdmissionError.message : AdmissionError → String
  | .malformed reason => reason
  | .deployment cause => "unsupported: " ++ cause.code

private def admit (profile : Zcash.Network.Historical.Profile) (original : Json)
    (legacyH600 : Bool) (cut : Option Nat) : Except AdmissionError Admission := do
  let (deployment, consensus) ← if legacyH600 then do
      unless profile.profileSha256 == FeesProfile.baseSha256 && profile.consensus.activations.nu8.isNone do
        throw (.malformed "legacy overlay requires the original unscheduled fixture")
      let activations ← (original.getObjVal? "activations").mapError .malformed
      let consensus := original.setObjVal! "activations" (activations.setObjVal! "nu8" (toJson (600 : Nat)))
      pure ({profile with consensus := ← (Protocol.decodeConsensus consensus).mapError .malformed}, consensus)
    else pure (profile, original)
  let some activation := deployment.consensus.activations.nu8 | throw (.deployment .unscheduled)
  match Acceptance.Deployment.select deployment activation with
  | .ok (.modern _) => pure ()
  | .error (.deployment cause) => throw (.deployment cause)
  | _ => throw (.malformed "invalid deployment")
  let last := cut.getD (activation - 1)
  unless last < activation do throw (.malformed "not a historical cut")
  return ⟨consensus, deployment, last⟩

/-- Select the actual scheduled deployment before checking genesis. An
unscheduled profile is not a modern deployment without the pinned overlay. -/
def admitReplayTyped (bytes : ByteArray) (legacyH600 : Bool) (cut : Option Nat) :
    Except AdmissionError Admission := do
  let (profile, consensus) ← (profileDocument bytes).mapError .malformed
  admit profile consensus legacyH600 cut

def admitReplay (bytes : ByteArray) (legacyH600 : Bool) (cut : Option Nat) : Except String Admission :=
  (admitReplayTyped bytes legacyH600 cut).mapError AdmissionError.message

def localGenesis (admission : Admission) (raw : ByteArray) : Except LocalHeader.Error State :=
  LocalHeader.initializeGenesis admission.deployment raw

structure ReplaySetup where
  initial : State
  consensus : Json
  deployment : Zcash.Network.Historical.Profile
  last : Nat
  providers : BranchProbe.Providers

/-- Receipt-backed compatibility startup for the native and older opt-in modes. -/
def prepareReplay (input : Inputs) (legacyH600 : Bool) (cut : Option Nat)
    (supervision : Option NoteTree.Supervision) (localPedersen : Bool)
    (script : ScriptLocal.Profile) (localSapling : Option SaplingGroth16.Keys)
    (sprout : JoinSplitPlan.Groth16Route)
    (signatures : Option JoinSplitPlan.LocalSignatureMode := none) : IO ReplaySetup := do
  let bytes ← IO.FS.readBinFile input.profile
  let profile ← IO.ofExcept (decodeProfile bytes)
  let line ← IO.FS.readFile input.initPath
  let init ← IO.ofExcept (Json.parse line)
  let original ← IO.ofExcept (init.getObjVal? "consensus")
  let supplied ← IO.ofExcept (Protocol.decodeConsensus original)
  unless decide (supplied = profile.consensus) &&
      (init.getObjValAs? String "profileId").toOption == some profile.profileId &&
      (init.getObjValAs? String "profileSha256").toOption == some profile.profileSha256 &&
      (init.getObjValAs? Bool "zebraCompatible").toOption == some profile.zebraCompatible do
    throw (IO.userError "foreign genesis deployment")
  let a ← IO.ofExcept ((admit profile original legacyH600 cut).mapError AdmissionError.message)
  if localPedersen && !ConcretePedersen.checkProfile a.deployment then
    throw (IO.userError "Sapling profile")
  let changed := init.setObjVal! "consensus" a.consensus
  let (.ready initial none, .single output) := Protocol.processLine .cold changed.compress
    | throw (IO.userError "invalid checked genesis")
  unless (output.getObjValAs? String "outcome").toOption == some "initialized" &&
      decide (initial.profile = a.deployment) do
    throw (IO.userError "genesis refused")
  let trees := fun (b : NoteTree.Backend) => (supervision.map b.supervise).getD b
  let p : BranchProbe.Providers := {
    sha := input.sha, blake := input.blake, history := ← History.Backend.create input.blake
    note := trees (← NoteTree.Backend.create input.native)
    sapling := trees (← NoteTree.Backend.createSapling input.native)
    localHash := true, sequence := ← IO.mkRef 0, script
    joinSplitSignatures := signatures, localSapling, sproutGroth16 := sprout }
  return ⟨initial, a.consensus, a.deployment, a.last, p⟩

inductive LocalStartupError where
  | configuration (error : ExecutionConfig.Error)
  | cutEra (height : Nat)
  | signatureDeployment (height : Nat)
  | sproutProfile
  | saplingProfile

def LocalStartupError.message : LocalStartupError → String
  | .configuration error => "configuration: " ++ error.message
  | .cutEra height => s!"unsupported: historical deployment at height {height}"
  | .signatureDeployment height => s!"unsupported: JoinSplit signature deployment at height {height}"
  | .sproutProfile => "initialize: sprout-empty-tree"
  | .saplingProfile => "initialize: sapling-empty-tree"

/-- Admission checks the two exact tree profiles and the selected SDK at
both ends of the admitted historical interval. The historical selector orders
the eras, and legacy authority is supported only before Canopy. -/
structure LocalReplayAdmission (execution : ExecutionConfig) (a : Admission) : Prop where
  genesis : execution.checkProfile a.deployment = .ok ()
  cut : ∃ era, Zcash.Upgrades.Historical.eraAt a.deployment.consensus a.last = some era ∧
    execution.supportsEra era = true
  sprout : ConcreteSprout.checkProfile a.deployment = true
  sapling : ConcretePedersen.checkProfile a.deployment = true

def checkLocalReplay (execution : ExecutionConfig) (a : Admission) :
    Except LocalStartupError (PLift (LocalReplayAdmission execution a)) :=
  match genesis : execution.checkProfile a.deployment with
  | .error error => .error (.configuration error)
  | .ok () =>
    match cut : Zcash.Upgrades.Historical.eraAt a.deployment.consensus a.last with
    | none => .error (.cutEra a.last)
    | some era =>
      if signature : execution.supportsEra era then
        if sprout : ConcreteSprout.checkProfile a.deployment then
          if sapling : ConcretePedersen.checkProfile a.deployment then
            .ok ⟨⟨genesis, ⟨era, cut, signature⟩, sprout, sapling⟩⟩
          else .error .saplingProfile
        else .error .sproutProfile
      else .error (.signatureDeployment a.last)

structure LocalReplayOpening (execution : ExecutionConfig) where private mk ::
  admission : Admission
  checked : LocalReplayAdmission execution admission
  initial : State

/-- Preflight the requested cut and canonical empty trees, then check the
original genesis buffer. No key or replay file is opened here. -/
def openLocalReplay (profile rawGenesis : System.FilePath) (legacyH600 : Bool)
    (cut : Option Nat) (execution : ExecutionConfig) : IO (LocalReplayOpening execution) := do
  let a ← IO.ofExcept (admitReplay (← IO.FS.readBinFile profile) legacyH600 cut)
  let checked ← IO.ofExcept ((checkLocalReplay execution a).mapError (·.message))
  let raw ← IO.FS.withFile rawGenesis .read fun file => file.read (maxBlockBytes + 1).toUSize
  let initial ← match localGenesis a raw with
    | .error error => throw (IO.userError s!"local genesis: {BranchProbe.code (.finish error.toHistorical)}")
    | .ok state => pure state
  unless decide (initial.profile = a.deployment) do throw (IO.userError "wrong genesis deployment")
  return ⟨a, checked.down, initial⟩

/-- The selected backend uses the attempt counters but has no native
SHA, BLAKE, history, Script or tree command to acquire. -/
def allocateLocalReplayProviders (supervision : Option NoteTree.Supervision)
    (localSapling : SaplingGroth16.Keys) (sprout : JoinSplitPlan.Groth16Route)
    (phgr : JoinSplitPlan.PhgrRoute) (execution : ExecutionConfig) : IO BranchProbe.Providers := do
  let trees := fun (b : NoteTree.Backend) => (supervision.map b.supervise).getD b
  return {
    sha := "", blake := "", history := ← History.Backend.create ""
    note := trees (← NoteTree.Backend.createLocal)
    sapling := trees (← NoteTree.Backend.createLocal)
    localHash := true, sequence := ← IO.mkRef 0, script := ScriptLocal.combined
    state := execution.authorization.state, joinSplitSignatures := some execution.signatureMode
    localSapling := some localSapling, sproutGroth16 := sprout, execution := some execution
    sproutPhgr := phgr }

/-- Pair the checked founding state and admitted schedule with the one
selected backend. Setup neither rereads the profile nor changes the cut. -/
def prepareLocalReplay {execution : ExecutionConfig} (opening : LocalReplayOpening execution)
    (supervision : Option NoteTree.Supervision) (localSapling : SaplingGroth16.Keys)
    (sprout : JoinSplitPlan.Groth16Route) (phgr : JoinSplitPlan.PhgrRoute) : IO ReplaySetup := do
  let providers ← allocateLocalReplayProviders supervision localSapling sprout phgr execution
  let a := opening.admission
  return ⟨opening.initial, a.consensus, a.deployment, a.last, providers⟩

abbrev HistoricalUse := Backend BranchProbe.Transport → Backend BranchProbe.Transport

def historicalUse (localSinsemilla localPedersen : Bool) : IO HistoricalUse := do
  let action ← if localSinsemilla then pure (NU8ProtocolSinsemilla.historical (← IO.mkRef .empty)) else pure id
  return if localPedersen then NU8ProtocolPedersen.historical none ∘ action else action

def rawInput (j : Json) : Except String Input := do
  unless (← j.getObj?).size == 2 do throw "invalid block fields"
  let bytes ← LegacyIdentity.decodeHex (← j.getObjVal? "sourceHex")
  let time ← j.getObjValAs? Nat "receivedAt"
  unless bytes.size ≤ 2100000 && time < 2^64 do throw "source representation"
  return ⟨bytes, time⟩

/-- The full local route accepts raw occurrences and can replay existing
captures without interpreting the captured provider results. Only the hybrid
route decodes their residual PHGR rows. -/
def selectedCandidate (execution : ExecutionConfig) (frame : Json) : Except String Candidate := do
  if !(← frame.getObj?).contains "request" then return ⟨← rawInput frame, []⟩
  match execution with
  | .hybrid _ =>
    let candidate ← BranchProbe.candidateWith (some execution.signatureMode) frame
    return {candidate with receipts := candidate.receipts.filter (fun row => row.job.kind == .phgr)}
  | .local _ =>
    let request ← frame.getObjVal? "request"
    let raw ← LegacyIdentity.decodeHex (← request.getObjVal? "sourceHex")
    let receivedAt ← frame.getObjValAs? Nat "receivedAt"
    unless (← frame.getObj?).size == 3 && (← request.getObj?).size == 6 &&
        !(← request.getObjValAs? String "id").isEmpty && (← request.getObjValAs? Nat "job") < 2^64 &&
        (← request.getObjValAs? Nat "start") == 0 && (← request.getObjValAs? Nat "limit") == raw.size &&
        (← request.getObjVal? "parentHistoryRoot").isNull && receivedAt < 2^64 &&
        raw.size ≤ 2100000 && (frame.getObjVal? "finalize").isOk do
      throw "expected exact original frame"
    return ⟨⟨raw, receivedAt⟩, []⟩

private def advanceBlock (h generation : Nat) (row : String) : Except String Json := do
  let frame ← Json.parse row
  unless (frame.getObj?).toOption.any (·.size == 4) &&
      (frame.getObjValAs? String "op").toOption == some "advance" &&
      (frame.getObjValAs? Bool "observe").isOk &&
      (frame.getObjValAs? Nat "generation").toOption == some generation do
    throw s!"invalid command at height {h}"
  let rows ← frame.getObjValAs? (List Json) "blocks"
  let [row] := rows | throw s!"invalid block count at height {h}"
  return row

/-- Decode one original line using the current controller's generation. -/
def decodeAdvance (h generation : Nat) (row : String)
    (signatures : Option JoinSplitPlan.LocalSignatureMode := none) : Except String Candidate := do
  BranchProbe.candidateWith signatures (← advanceBlock h generation row)

def decodeSelectedAdvance (execution : ExecutionConfig) (h generation : Nat)
    (row : String) : Except String Candidate := do
  selectedCandidate execution (← advanceBlock h generation row)

def decodeReplayAdvance (p : BranchProbe.Providers) (h generation : Nat)
    (row : String) : Except String Candidate :=
  match p.execution with
  | none => decodeAdvance h generation row p.joinSplitSignatures
  | some execution => decodeSelectedAdvance execution h generation row

private def replayStep (file : IO.FS.Handle) (p : BranchProbe.Providers) (use : HistoricalUse)
    (actions : Option BranchProbe.ActionPolicy) (h : Nat) (c : Controller) : IO Controller := do
  let row ← file.getLine
  let block ← IO.ofExcept (decodeReplayAdvance p h c.generation row)
  let result ← switchM (BranchProbe.attemptWith p (c.generation + 1) use
    (localSprout := p.execution.isSome) (actions := actions)) c [] [block]
  if let some failure := result.failure then
    throw (IO.userError s!"historical replay refused height {h}: {BranchProbe.code failure}")
  let next := result.published
  unless next.active.state.height == h do throw (IO.userError s!"wrong replay height {h}")
  return next

def replayFile (setup : ReplaySetup) (file : IO.FS.Handle) (use : HistoricalUse)
    (actions : Option BranchProbe.ActionPolicy) : IO Replay := do
  let mut c : Controller := ⟨⟨setup.initial, []⟩, 0⟩
  for h in [1:setup.last + 1] do
    c ← replayStep file setup.providers use actions h c
  unless (← file.getLine).isEmpty do throw (IO.userError "extra replay commands")
  unless c.active.state.height == setup.last && decide (c.active.state.profile = setup.deployment) do
    throw (IO.userError "wrong historical cut")
  return ⟨setup.initial, setup.consensus, c⟩

def stopReplay (p : BranchProbe.Providers) (supervision : Option NoteTree.Supervision) : IO Unit := do
  try p.note.stop finally
    try p.sapling.stop finally p.history.stop
  if let some s := supervision then s.confirm

def replayTo (input : Inputs) (legacyH600 : Bool) (cut : Option Nat)
    (supervision : Option NoteTree.Supervision := none) (localSinsemilla := false)
    (localPedersen := false) (script : ScriptLocal.Profile := {})
    (localSapling : Option SaplingGroth16.Keys := none)
    (actions : Option BranchProbe.ActionPolicy := none)
    (sprout : JoinSplitPlan.Groth16Route := .native)
    (signatures : Option JoinSplitPlan.LocalSignatureMode := none) : IO Replay := do
  let setup ← prepareReplay input legacyH600 cut supervision localPedersen script localSapling sprout signatures
  try
    let file ← IO.FS.Handle.mk input.advance .read
    let use ← historicalUse localSinsemilla localPedersen
    replayFile setup file use actions
  finally stopReplay setup.providers supervision

/-- The modern-only worker cannot opt into a partial prefix. -/
def replay (input : Inputs) (legacyH600 := false) (localSinsemilla := false) (localPedersen := false)
    (script : ScriptLocal.Profile := {}) (localSapling : Option SaplingGroth16.Keys := none)
    (actions : Option BranchProbe.ActionPolicy := none)
    (sprout : JoinSplitPlan.Groth16Route := .native)
    (signatures : Option JoinSplitPlan.LocalSignatureMode := none) : IO Replay :=
  replayTo input legacyH600 none (localSinsemilla := localSinsemilla) (localPedersen := localPedersen)
    (script := script) (localSapling := localSapling) (actions := actions) (sprout := sprout) (signatures := signatures)

open Report (Document array object value json hex)

private structure StartupWork where
  header : Nat := 0
  scriptInput : Nat := 0
  saplingRecovery : Nat := 0
  orchardRecovery : Nat := 0
  ironwoodRecovery : Nat := 0
  phgr : Nat := 0
  groth16 : Nat := 0

private def startupWork (r : Replay) : StartupWork :=
  r.controller.active.records.foldl (init := {}) fun work edge =>
    edge.result.receipts.foldl (init := work) fun count receipt =>
      match receipt.job.kind with
      | .header => {count with header := count.header + 1}
      | .scripts => {count with scriptInput :=
          count.scriptInput + (receipt.scriptExecution.map (·.inputs.length)).getD 0}
      | .coinbaseRecovery => {count with saplingRecovery := count.saplingRecovery + receipt.recoveredOutputs.length}
      | .orchardCoinbaseRecovery => {count with orchardRecovery := count.orchardRecovery + receipt.recoveredOutputs.length}
      | .ironwoodCoinbaseRecovery => {count with ironwoodRecovery := count.ironwoodRecovery + receipt.recoveredOutputs.length}
      | .phgr => {count with phgr := count.phgr + 1}
      | .sproutGroth16 => {count with groth16 := count.groth16 + 1}
      | _ => count

/-- Raw source fingerprints use byte order (unlike displayed block ids). -/
def sourceDigest (raw : ByteArray) : String :=
  LegacyIdentity.encodeHex (Acceptance.Digest.sha raw).val

/-- Per-block job coordinates inherit the height, parent, block, profile
and original raw digest from their enclosing attempt. -/
def jobOccurrence (job : Zcash.Primitives.Historical.Job) : List Nat :=
  [Protocol.jobKindJson job.kind, job.txIndex, job.joinSplitIndex]

/-- Residual verdicts are scoped by the actual wire job, not just by the
position of a kind tag in the current report. -/
def externalJobOccurrence (job : Zcash.Primitives.Historical.Job) : Json :=
  Json.mkObj [("height",toJson job.height),("parent",toJson job.parentHash.displayHex),
    ("block",toJson job.blockHash.displayHex),("raw",toJson job.rawSha256.displayHex),
    ("profile",toJson job.profileSha256),("job",toJson (jobOccurrence job))]

private def startupResidual (r : Replay) : Document := array fun emit =>
  Report.chronological r.controller.active.records fun edge => do
    for receipt in edge.result.receipts do
      let job := receipt.job
      if job.kind == .phgr then emit (json (externalJobOccurrence job))

/-- An operation's expected input is separate from the validator's row.
Known historical/selector parents are read from the retained frames. -/
def attemptInput (source : Input) (parent : Option String := none) : Document :=
  object ([("raw",value (sourceDigest source.raw)),("receivedAt",value source.receivedAt)] ++
    parent.toList.map fun tip => ("parent",value tip))

def attemptPlan (owner : List Nat) (op : String) (height : Nat) (parent : String)
    (count : Nat) (inputs : Document) (budget : Option Nat := none) : Document :=
  object [("owner",value owner),("op",value op),("baseHeight",value height),("parent",value parent),
    ("count",value count),("budget",value budget),("inputs",inputs)]

/-- Mandatory selection readback. A hybrid opening does not advertise a
local PHGR owner. Work counts come from the installed prefix, not its input
captures. -/
def executionFields (r : Replay) (execution : Option ExecutionConfig) : List (String × Document) :=
  execution.toList.flatMap fun config =>
    let work := startupWork r
    let fields := [("executionProfile",value config.name), ("joinSplitSignatureDeployment",value config.deploymentName),
      ("shaMode",value config.hashMode.name), ("blakeMode",value config.hashMode.name),
      ("executionProfileSha256",value r.initial.profile.profileSha256),
      ("nu8Activation",value r.initial.profile.consensus.activations.nu8),
      ("historicalLocalWork",object [
        ("genesisTip",value r.initial.tip.displayHex), ("genesisRawSha256",value r.initial.profile.consensus.genesis.rawSha256.displayHex),
        ("header",value work.header), ("scriptInputs",value work.scriptInput),
        ("saplingRecovered",value work.saplingRecovery), ("orchardRecovered",value work.orchardRecovery),
        ("ironwoodRecovered",value work.ironwoodRecovery), ("sproutGroth16",value work.groth16)] )]
    match config with
    | .hybrid _ => fields ++ [("historicalExternalPhgr",value work.phgr),("historicalExternalJobs",startupResidual r)]
    | .local _ => fields ++ [("sproutPhgrMode",value (JoinSplitPlan.PhgrMode.name config.authorization.sproutPhgr)),
        ("historicalLocalPhgr",value work.phgr)]

@[expose] def attemptFields (execution : Option ExecutionConfig) : List (String × Json) :=
  execution.toList.flatMap fun config =>
    [("execution",toJson config.name), ("signatureDeployment",toJson config.deploymentName)]

@[expose] def withAttemptFields (execution : Option ExecutionConfig) (row : Report.AttemptRecord) : Report.AttemptRecord :=
  {row with fields := (attemptFields execution).foldl (fun j (k, v) => j.setObjVal! k v) row.fields}

@[simp] theorem withAttemptFields_none (row : Report.AttemptRecord) : withAttemptFields none row = row := rfl

private def typedEntry (entry : OutPoint × Coins.Coin) : Document :=
  let (point, coin) := entry
  let payload := match coin.payload with
    | .legacy o => object [("kind", value "legacy"), ("value", value o.value),
        ("scriptPubKey", hex o.scriptPubKey)]
    | .pq o => object [("kind", value "pq"), ("value", value o.value),
        ("format", value o.format.toNat), ("scheme", value o.scheme.toNat),
        ("commitment", value o.commitment.displayHex)]
  object [("hash", value point.hash.displayHex), ("index", value point.index.toNat),
    ("payload", payload), ("created", value coin.created), ("coinbase", value coin.coinbase),
    ("version", value coin.version), ("creator", value coin.creator)]

private def withEntries (r : Replay) (s : State) (coinCount : Nat)
    (coins : BranchProbe.CoinSource)
    (entries : Document) (fdldf : Int) : Document :=
  object [("historical",BranchProbe.historicalDocument r.initial r.consensus s coinCount coins),("entries",entries),("fdldf",value fdldf),
    ("decision",value "decision:nu8-conformance-2026-12-21"),
    ("nu8Activation",value s.profile.consensus.activations.nu8),("stop",value s.profile.consensus.nu8Stop)]

/-- Complete observation of one retained phase. No full map conversion and
no encoded copy of a spent script are needed to observe either phase. -/
def observe (r : Replay) : Acceptance.RetainedCore.Phase → Document
  | .historical s =>
    withEntries r s s.utxos.size (BranchProbe.coinsOf s)
      (array fun emit => do for (k,u) in s.utxos do emit (typedEntry (k,Coins.embedLegacy u))) 0
  | .modern s =>
    let historicalView : State := {
      profile := s.profile, height := s.height, tip := s.tip, chainWork := s.chainWork,
      headers := s.headers, utxos := {}, sprout := s.sprout,
      sapling := s.sapling, orchard := s.orchard, ironwood := s.ironwood, history := s.history,
      transparentValueBalance := s.transparentValueBalance, deferredValueBalance := s.deferredValueBalance,
      nsmValueBalance := s.nsmValueBalance, «prefix» := s.prefix }
    let count := s.entries.foldl (fun n (_,c) => match c.payload with
      | .legacy _ => n + 1 | .pq _ => n) 0
    withEntries r historicalView count (BranchProbe.coinsFrom s.entries fun (k,c) =>
      match c.payload with
      | .legacy o => some (k,⟨c.point,⟨o.value,o.scriptPubKey⟩,c.created,c.coinbase,c.version⟩)
      | .pq _ => none)
      (array fun emit => do for entry in s.entries do emit (typedEntry entry)) s.fdldf

end Zcash.Runtime.NU8Prefix
