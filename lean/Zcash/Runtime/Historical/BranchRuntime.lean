module

public import Zcash.Chain.Historical.SproutExec
public import Zcash.Chain.Historical.SeedExec
public import Zcash.Runtime.Historical.Protocol
public import Zcash.Runtime.Historical.BranchAttemptReport
public import Zcash.Runtime.Historical.JoinSplitSignatures
public import Zcash.Runtime.Historical.JoinSplitProofs
public import Zcash.Runtime.Historical.HashBackend
public import Zcash.Runtime.Historical.ExecutionConfig
public import Zcash.Runtime.Historical.StateOperations
public import Zcash.Validation.Historical.ConcretePedersen
public import Zcash.Validation.Historical.SinsemillaExchange
public import Zcash.Runtime.Historical.History
public import Zcash.Runtime.Historical.ScriptTrace
public import Zcash.Runtime.Historical.SaplingTree
public import Zcash.Runtime.Historical.Ironwood
import Zcash.Runtime.Historical.BranchDiagnostics
public import Zcash.Validation.Historical.LocalStateMode
import all Zcash.Runtime.Historical.RedJubjub.Gate

namespace Zcash.Runtime.Historical.BranchProbe

open Lean Zcash.Types Zcash.Validation.Historical Zcash.Chain.Historical.Branch
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Chain.Historical

public structure Providers where
  sha : String
  blake : String
  history : History.Backend
  note : NoteTree.Backend
  sapling : NoteTree.Backend
  localHash : Bool
  sequence : IO.Ref Nat
  script : ScriptLocal.Profile := {}
  scriptChallenge : Option String := none
  state : LocalState.Mode := {}
  joinSplitSignatures : Option JoinSplitPlan.LocalSignatureMode := none
  localSapling : Option SaplingGroth16.Keys := none
  sproutGroth16 : JoinSplitPlan.Groth16Route := .native
  execution : Option ExecutionConfig := none
  sproutPhgr : JoinSplitPlan.PhgrRoute := .native

@[expose] public def Providers.proofs (p : Providers) : JoinSplitPlan.ProofRoute :=
  ⟨p.sproutGroth16, p.sproutPhgr⟩

/-- Fail closed if a selected owner is paired with an inconsistent set of
acquired keys, authorizers or execution switches. The legacy diagnostics
and challenge switches are not execution profiles. -/
@[expose] public def Providers.readyFor (p : Providers)
    (mode : Zcash.Validation.Historical.Ironwood.ProofMode) (config : ExecutionConfig) : Bool :=
  p.localHash && p.localSapling.isSome && mode == config.authorization.action &&
    p.script.hash.isSome && p.script.verify.isSome && p.scriptChallenge.isNone &&
    p.state == config.authorization.state && p.sproutGroth16.mode == config.authorization.sproutGroth16 &&
    p.sproutPhgr.mode == config.authorization.sproutPhgr &&
    match p.joinSplitSignatures with
    | some (.standalone sdk) => decide (sdk = config.deployment)
    | _ => false

/-- Only check the selected deployment against an actual successor policy.
Policy and cutoff refusals still come from the historical preparation. -/
public def Providers.rejectsNextEra (p : Providers) (parent : State) : Bool :=
  p.execution.any fun config =>
    match MixedBlockValidation.selectNextPolicy parent with
    | .error _ => false
    | .ok policy => !config.supportsEra policy.era

/-- Both standalone and NU8 prefix/replacement workers select the historical
    Action checker before preparing the parent-specific receipt inventory. -/
public structure ActionPolicy where
  mode : Zcash.Validation.Historical.Ironwood.ProofMode
  check : Zcash.Primitives.Ironwood.Input → Zcash.Validation.Historical.Ironwood.LocalAuthorization.Verdict

private def jobs (p : Providers) (scope : MixedBlockValidation.Prepared)
    (mode : Zcash.Validation.Historical.Ironwood.ProofMode := .native) : List Job :=
  (mode.receiptMode p.localSapling.isSome).jobs scope

/-- Residual after state production, before projecting standalone signatures.
The full internal schedule remains with the pending owner for the scope check. -/
public def externalJobs (state : LocalState.Mode) (jobs : List Job) : List Job :=
  if state.enabled then jobs.filter (fun j => state.external j.kind) else jobs

public def stateFields (state : LocalState.Mode) : List (String × Json) :=
  (if state.trees then [("treeOperations", .str "local")] else []) ++
  (if state.recovery then [("coinbaseRecovery", .str "local")] else []) ++
  (if state.orchardRecovery then [("orchardRecovery", .str "local")] else []) ++
  (if state.verdicts then [("verdicts", .str "local")] else [])

public abbrev Transport := ExceptT Failure IO

/-- All frontiers of a Sapling authorization use the common binding scope,
including the ZIP 243 components and final message. Script replay reserves
ordinals 4 and above. -/
@[expose] public def saplingDigestBatch (requests : List Blake2b256.Batch.Request) : Bool :=
  requests.head?.bind (·.signingRequest) == some 3

private def streamOperation (provider : ScriptBackend.Backend)
    (requests : List Blake2b256.Batch.Request) : IO (Except Failure (List Blake2b256.Batch.Reply)) :=
  tryCatch (Except.ok <$> provider.blake requests) fun _ => do
    let failure ← provider.takeFailure
    pure (.error (match failure with
      | some cause => if cause.kind == .resource then .resource else .provider
      | none => .provider))

private def streamDigest (path : String) (requests : List Blake2b256.Batch.Request) :
    IO (Except Failure (List Blake2b256.Batch.Reply)) := do
  let provider ← ScriptBackend.Backend.create path
  tryFinally (streamOperation provider requests) provider.stop

/-- Charge the prospective frame before constructing any hex. A large
singleton is charged the whole frame by `blakeCost`, forcing partitioning. -/
public def saplingPartition (requests : List Blake2b256.Batch.Request) : Bool :=
  requests.foldl (fun size r => size + ScriptBackend.blakeCost r) 3 > ScriptBackend.maxFrame

/-- Preserve the ordinary primitive and its audit. A larger Sapling frontier
uses the existing ordered native partitioner/incremental hasher, never a
local substitution. The explicitly selected concrete actor has no wire
coordinates or frame to serialize; the callers still check their plans. -/
public def blakeExchange (p : Providers) (trace : IO.Ref (List Json))
    (requests : List Blake2b256.Batch.Request) : Transport (List Blake2b256.Batch.Reply) := ExceptT.mk do
  if p.localHash then return .ok (ConcreteBlake.exchange requests)
  if saplingDigestBatch requests then
    if saplingPartition requests then
      return ← streamDigest p.note.path requests
  match ← (SignatureDigest.exchange p.blake trace requests).run with
  | .error .transportLimit | .error .requestLimit => return .error .resource
  | .error _ => return .error .provider
  | .ok replies => return .ok replies

public theorem blakeExchange_concrete {p : Providers} {trace requests}
    (mode : p.localHash = true) :
    (blakeExchange p trace requests).run = pure (.ok (ConcreteBlake.exchange requests)) := by
  simp [blakeExchange, mode]

@[expose] public def produceFailure : LocalState.Error → Failure
  | .sapling job (.note index stop) => .localRecovery (.sapling job index stop)
  | .ironwood job (.note index stop) => .localRecovery (.ironwood job index stop)
  | .orchard job (.note index stop) => .localRecovery (.orchard job index stop)
  | .header _ (.equihash .unsupportedProfile) => .provider
  | .header _ (.equihash .invalidSolution) => .localHeader .equihash
  | .header _ .proofOfWork => .localHeader .proofOfWork
  | .header _ .merkle => .localHeader .merkle
  | .header _ .mutated => .localHeader .mutated
  | .commitment _ .mismatch => .prepare .headerCommitment
  | error => .finish error.validation

@[expose] public def localPlan (p : Providers) (mode : Zcash.Validation.Historical.Ironwood.ProofMode)
    (scope : MixedBlockValidation.Prepared) : LocalState.Plan :=
  ⟨p.state, mode.receiptMode p.localSapling.isSome, scope⟩

@[expose] public def localResidual (p : Providers) (plan : LocalState.Plan) (rows : List Receipt) :
    Except Failure (List Receipt) := do
  let jobs := plan.residualJobs
  let proofs ← (p.proofs.normalize plan.scope
    (JoinSplitSignatures.wireJobs p.joinSplitSignatures jobs) rows).mapError
      (Failure.finish ∘ MixedBlockValidation.Error.joinSplitInputs)
  match p.joinSplitSignatures with
  | none => pure proofs
  | some option => (MixedBlockValidation.localSignatureReceipts option plan.scope proofs jobs).mapError .finish

/-- Produce against the newly prepared parent, then reconstruct the exact
internal receipt order. In particular no cached normalized row on a retained
edge authorizes the new occurrence. -/
@[expose] public def localRows (p : Providers) (mode : Zcash.Validation.Historical.Ironwood.ProofMode)
    (scope : MixedBlockValidation.Prepared) (rows : List Receipt) : Except Failure (List Receipt) := do
  let some config := p.execution | throw .provider
  unless config.supportsEra scope.prepared.era do throw .signatureDeployment
  unless p.readyFor mode config do throw .provider
  let plan := localPlan p mode scope
  let produced ← plan.produce.mapError produceFailure
  let residual ← localResidual p plan rows
  let packet ← (plan.materialize produced residual).mapError (Failure.finish ∘ LocalState.Error.validation)
  return packet.receipts

/-- The state producer owns the Script trace; there is no mutable native
capture to inspect or retire. The normal finisher rechecks all receipts. -/
@[expose] public def localExchanges (job : Nat) (rows : List Receipt) : Exchanges Transport :=
  ⟨fun req => pure (ConcreteBlake.exchange req), fun call req => pure (ConcreteBlake.historyExchange call req),
    fun req => pure (ConcreteSinsemilla.exchange req), fun req => pure (ConcretePedersen.exchange req),
    job, rows, fun _ => pure ()⟩

@[expose] public def localAuthorize (p : Providers) (mode : Zcash.Validation.Historical.Ironwood.ProofMode)
    (job : Nat) (scope : MixedBlockValidation.Prepared) (rows : List Receipt) : Transport (Exchanges Transport) :=
  ExceptT.mk (pure ((localRows p mode scope rows).map (localExchanges job)))

public def backend (p : Providers)
    (mode : Zcash.Validation.Historical.Ironwood.ProofMode := .native) : IO (Backend Transport) := do
  let job ← p.sequence.modifyGet fun n => (n + 1, n + 1)
  let trace ← IO.mkRef []
  let sha := HashBackend.shaExchange (fun | .transportLimit => Failure.resource | _ => .provider)
    (if p.execution.isSome then .local else .native) p.sha trace
  let blake := blakeExchange p trace
  let authorize : MixedBlockValidation.Prepared → List Receipt → Transport (Exchanges Transport) := fun scope receipts => do
    let jobs := externalJobs p.state (jobs p scope mode)
    let receipts ← ExceptT.mk (pure ((p.proofs.normalize scope
      (JoinSplitSignatures.wireJobs p.joinSplitSignatures jobs) receipts).mapError
        (Failure.finish ∘ MixedBlockValidation.Error.joinSplitInputs)))
    let receipts ← match p.joinSplitSignatures with
      | none => pure receipts
      | some mode => ExceptT.mk (pure ((MixedBlockValidation.localSignatureReceipts mode scope receipts
          jobs).mapError .finish))
    let .ok noteJob ← liftM p.note.allocateJob | throw Failure.resource
    let .ok saplingJob ← liftM p.sapling.allocateJob | throw Failure.resource
    unless noteJob == saplingJob do throw Failure.provider
    let script ← ExceptT.mk do
      try
        return .ok (← ScriptTrace.capture p.note.path job scope.commitments.projection scope.prepared
          receipts p.localHash false p.script jobs)
      catch e =>
        if p.script.enabled && e.toString.contains "script-backend resource:" then return .error Failure.resource
        throw e
    let checked ← match p.scriptChallenge with
      | none => pure script.receipts
      | some challenge => do
        let changed ← liftM (ScriptTrace.challenge challenge script.receipts)
        let detail := Json.mkObj [("job", toJson noteJob), ("scriptMode", toJson p.script.name),
          ("scriptChallenge", toJson challenge), ("scriptCaptured", ScriptTrace.traceJson script.receipts),
          ("scriptTrace", ScriptTrace.traceJson changed), ("finished", toJson false)]
        liftM (IO.eprintln detail.compress)
        pure changed
    if p.script.enabled && !script.shaBound checked then throw scriptAssociation
    let rounds ← liftM (IO.mkRef (#[] : Array Json))
    let history := if p.localHash then History.concreteExchange else p.history.exchange
    let inspect : Except MixedBlockValidation.Error MixedBlockValidation.Accepted → Transport Unit := fun result => do
      if ← liftM script.replayMismatch then throw Failure.provider
      match result with
      | .ok _ | .error (.scriptExecution (.script ..)) =>
        unless ← liftM script.exhausted do throw Failure.provider
      | .error (.historyTransport e) => liftM (p.history.retireRejectedStream e)
      | _ => pure ()
    return (⟨script.exchange blake, fun call req => liftM (history rounds call req),
      fun req => liftM (p.note.exchange none req), fun req => liftM (SaplingTree.exchange p.sapling none req),
      noteJob, checked, inspect⟩ : Exchanges Transport)
  return ⟨sha, blake, if p.execution.isSome then localAuthorize p mode job else authorize, job⟩

private def reportLocal {c x} (p : Providers) (mode : Zcash.Validation.Historical.Ironwood.ProofMode)
    (accepted : Checked c x) : IO Unit :=
  traceAttempt mode p.sproutGroth16.mode p.sproutPhgr.mode p.joinSplitSignatures
    (stateFields p.state ++ p.execution.toList.flatMap fun config =>
      [("executionProfile", .str config.name), ("shaMode", .str config.hashMode.name),
       ("blakeMode", .str config.hashMode.name), ("joinSplitSignatureDeployment", .str config.deploymentName)])
    (fun jobs => p.proofs.wireJobs
      (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state jobs))) c accepted

/-- Apply an opt-in checked exchange realization without replacing the live
provider, authorizer, job allocation or historical issuance path. -/
public def attemptWith (p : Providers) (limit : Nat)
    (realize : Backend Transport → Backend Transport) (localSprout : Bool := false)
    (actions : Option ActionPolicy := none) : Checker IO := fun c input => do
  if c.generation ≥ limit then return .error .attemptBudget
  if p.rejectsNextEra c.active.state then return .error .signatureDeployment
  try
    let mode := (actions.map ActionPolicy.mode).getD .native
    let active := realize (← backend p mode)
    let check := match actions with
      | some a => validateLocalProofsM a.check a.mode p.localSapling active p.script localSprout
      | none => match p.localSapling with
        | some keys => validateLocalM keys active p.script localSprout
        | none => if localSprout then validateSproutM active p.script
          else if p.script.enabled then validateScriptsM active p.script else validateM active
    match ← (check c input).run with
    | .error e => return .error e
    | .ok result =>
      if let .ok accepted := result then
        reportLocal p mode accepted
      return result
  catch _ =>
    p.history.stop
    p.note.retire
    p.sapling.retire
    return .error .provider

public def attempt (p : Providers) (limit : Nat) : Checker IO := attemptWith p limit id

/-- Gate the original prepared header before allocation of native tree jobs or
Script enrichment. Other native receipt obligations stay in the normal
finisher. The caller still owns the same controller and generation. -/
public def withEquihash (backend : Backend Transport) : Backend Transport :=
  { backend with authorize := fun scope receipts => do
      match ConcreteEquihash.checkCandidate scope receipts with
      | .error e => throw (equihashFailure e)
      | .ok () => backend.authorize scope receipts }

/-- The legacy request tag identifies a captured input, not a branch owner.
Advance/switch deliberately reuse observations: `validateM` freshly prepares
the whole buffer and its checker matches the ordered full jobs, including
previous outputs. Script and staged primitive exchanges run anew. -/
public def candidateWith (mode : Option JoinSplitPlan.LocalSignatureMode) (frame : Json) : Except String Candidate := do
  let request ← frame.getObjVal? "request"
  let raw ← LegacyIdentity.decodeHex (← request.getObjVal? "sourceHex")
  let receivedAt ← frame.getObjValAs? Nat "receivedAt"
  unless (← frame.getObj?).size == 3 && (← request.getObj?).size == 6 &&
      !(← request.getObjValAs? String "id").isEmpty && (← request.getObjValAs? Nat "job") < 2^64 &&
      (← request.getObjValAs? Nat "start") == 0 && (← request.getObjValAs? Nat "limit") == raw.size &&
      (← request.getObjVal? "parentHistoryRoot") == .null && receivedAt < 2^64 && raw.size ≤ 2100000 do
    throw "expected exact original frame"
  let .ok receipts := JoinSplitSignatures.decodeJson mode (← frame.getObjVal? "finalize")
    | throw "invalid receipt envelope"
  return ⟨⟨raw, receivedAt⟩, receipts⟩

public def candidate (frame : Json) : Except String Candidate := candidateWith none frame

private def mapJson {α β} (rows : List (α × β)) (key : α → Json) (value : β → Json) : Json :=
  .arr (rows.toArray.map fun (k, v) => .arr #[key k, value v])

private def hash (h : Hash32) : Json := .str h.displayHex
private def inventory (m : Zcash.Validation.Historical.HashSet) := mapJson m.toList hash hash

/-- The legacy snapshot omits some map values and dormant pools. Include
all ten key/value maps and both stored and logical NSM, without changing
that worker's protocol. The profile's serialized consensus was decoded by
that same worker and must equal this actual state's complete deployment. -/
public def observe (initial : State) (consensus : Json) (s : State) : IO Json := do
  unless decide (s.profile = initial.profile) do throw (IO.userError "deployment changed")
  let mut cursor := Protocol.snapshotCursor s
  let mut rows := #[]
  while true do
    let some (row, next) := Protocol.nextSnapshotFrame cursor | break
    rows := rows.push row
    cursor := next
  let profile := Json.mkObj [("profileId", .str s.profile.profileId), ("profileSha256", .str s.profile.profileSha256),
    ("zebraCompatible", toJson s.profile.zebraCompatible), ("consensus", consensus)]
  let coins := mapJson s.utxos.toList (fun k => .arr #[hash k.hash, toJson k.index.toNat]) fun u =>
    Json.mkObj [("hash", hash u.point.hash), ("index", toJson u.point.index.toNat), ("value", toJson u.output.value),
      ("scriptPubKey", .str (Protocol.hexOfBytes u.output.scriptPubKey)), ("originHeight", toJson u.originHeight),
      ("coinbase", toJson u.coinbase), ("originVersion", toJson u.originVersion)]
  let trees := mapJson s.sprout.anchors.toList hash fun tree => Json.mkObj [("root", hash tree.root),
    ("frontier", .str (Protocol.hexOfBytes tree.frontier)), ("leafCount", toJson tree.leafCount)]
  let ancestry := mapJson s.prefix.toList toJson fun e => Json.mkObj [("height", toJson e.height),
    ("blockHash", hash e.blockHash), ("rawSha256", hash e.rawSha256)]
  let maps := Json.mkObj [("utxos", coins), ("prefix", ancestry), ("sproutAnchors", trees),
    ("sproutNullifiers", inventory s.sprout.nullifiers), ("saplingAnchors", inventory s.sapling.anchors),
    ("saplingNullifiers", inventory s.sapling.nullifiers), ("orchardAnchors", inventory s.orchard.anchors),
    ("orchardNullifiers", inventory s.orchard.nullifiers), ("ironwoodAnchors", inventory s.ironwood.anchors),
    ("ironwoodNullifiers", inventory s.ironwood.nullifiers)]
  return Json.mkObj [("snapshot", .arr rows), ("modern", Protocol.modernSnapshot s), ("maps", maps),
    ("profile", profile), ("headerWork", toJson (s.headers.map (·.work))),
    ("nsmRaw", toJson s.nsmValueBalance), ("saplingActive", toJson s.sapling.active)]

public def code : Failure → String
  | .stale => "stale" | .record => "record" | .unavailable => "unavailable"
  | .provider => "provider" | .resource | .attemptBudget => "resource"
  | .spool => "report"
  | .wire _ => "wire"
  | .localHeader _ => "finish"
  | .signatureDeployment => "joinsplit-signature-unsupported"
  | .prepare (.prepare (.unsupported .nu8)) => "capability"
  | .prepare (.prepare .localFuture) => "local-future"
  | .prepare (.prepare (.rejected _ .headerTime)) => "header-time"
  | .prepare _ => "prepare"
  | .finish (.completion .receipt) => "receipt"
  | .finish (.scriptExecution (.script ..)) => "script"
  | .finish (.scriptExecution .association) => "script-association"
  | .finish (.saplingRecovery _) => "sapling-recovery-provider"
  | .finish (.sproutConstruction .sourceMismatch) => "sprout-source"
  | .finish (.sproutConstruction (.unknownAnchor ..)) => "sprout-anchor"
  | .finish (.sproutConstruction (.anchorCapacity ..)) => "sprout-anchor-capacity"
  | .finish (.sproutConstruction .globalCapacity) => "sprout-capacity"
  | .finish (.sproutConstruction _) => "sprout-cache-provider"
  | .finish (.sproutNativeRefusal _) => "sprout-native-refusal"
  | .finish .sproutCurrentComparison => "sprout-current-comparison"
  | .finish .sproutTraceComparison => "sprout-trace-comparison"
  | .finish (.saplingV4Inputs _) => "sapling-v4-inputs"
  | .finish (.joinSplitInputs (.localSignatureUnsupported _)) => "joinsplit-signature-unsupported"
  | .finish (.joinSplitInputs (.localSignatureDisagreement ..)) => "joinsplit-signature-disagreement"
  | .finish (.joinSplitInputs (.localSignatureInvalid ..)) => "joinsplit-signature"
  | .finish (.joinSplitInputs (.localGroth16Invalid ..)) => "sprout-groth16"
  | .finish (.joinSplitInputs (.localGroth16Disagreement ..)) => "sprout-groth16-disagreement"
  | .finish (.joinSplitInputs (.localPhgrInvalid ..)) => "sprout-phgr"
  | .finish (.joinSplitInputs (.localPhgrDisagreement ..)) => "sprout-phgr-disagreement"
  | .finish (.joinSplitInputs _) => "joinsplit-inputs"
  | .finish (.ironwoodRecovery _) => "ironwood-recovery-provider"
  | .finish (.noteTreeTransport _) | .finish (.saplingTreeTransport _) | .finish (.historyTransport _) => "provider"
  | .finish _ => "finish"
  | .localSapling _ .association => "local-sapling-association"
  | .localSapling _ .source => "local-sapling-source"
  | .localSapling _ (.point ..) => "local-sapling-point"
  | .localSapling _ (.signature none) => "local-sapling-binding"
  | .localSapling _ (.signature (some _)) => "local-sapling-spend"
  | .localSapling _ (.inventory ..) => "local-sapling-inventory"
  | .localSapling _ (.proof _ _ (.key _)) => "local-sapling-key"
  | .localSapling _ (.proof ..) => "local-sapling-proof"
  | .localAction error => Zcash.Runtime.Historical.Ironwood.branchCode error
  | .localRecovery _ => BranchDiagnostics.recoveryCode
  | .nativeActionSignature _ => "finish"

public def localSaplingDetail (job : Job) (error : SaplingFailure) : Json :=
  Json.mkObj <| ("txIndex", toJson job.txIndex) :: match error with
  | .association | .source => []
  | .point role ordinal issue =>
    [("role", toJson (reprStr role)), ("ordinal", toJson ordinal), ("fieldError", toJson (reprStr issue))]
  | .signature spend => [("spend", toJson spend)]
  | .inventory circuit ordinal => [("role", toJson (RedJubjub.role circuit)), ("ordinal", toJson ordinal)]
  | .proof circuit ordinal error =>
    [("role", toJson (RedJubjub.role circuit)), ("ordinal", toJson ordinal), ("checkError", toJson (reprStr error))]

public def prepare (p : Providers) (c : Controller) (source : Input)
    (actions : Option ActionPolicy := none) : IO (Except Failure Pending) := do
  try
    let mode := (actions.map ActionPolicy.mode).getD .native
    match ← (prepareM (← backend p mode) c source).run with
    | .error e => return .error e
    | .ok (.error e) => return .error (.prepare e)
    | .ok (.ok scope) =>
      if p.execution.any (fun config => !config.supportsEra scope.prepared.era) then return .error .signatureDeployment
      match actions with
      | some action => return pendingWithLocalActions action.check action.mode p.localSapling.isSome c source scope
      | none => return .ok (pending c source scope (mode.receiptMode p.localSapling.isSome))
  catch _ => return .error .provider

end Zcash.Runtime.Historical.BranchProbe
