module

public import Zcash.Chain.Historical.SproutExec
public import Zcash.Chain.Historical.SeedExec
public import Zcash.Runtime.Historical.Protocol
public import Zcash.Runtime.Historical.BranchReport
public import Zcash.Runtime.Historical.JoinSplitSignatures
public import Zcash.Runtime.Historical.JoinSplitProofs
public import Zcash.Runtime.Historical.History
public import Zcash.Runtime.Historical.ScriptTrace
public import Zcash.Runtime.Historical.SaplingTree
public import Zcash.Runtime.Historical.Ironwood
public import Zcash.Runtime.Historical.BranchAttemptReport
public import Zcash.Runtime.Historical.HashBackend
public import Zcash.Runtime.Historical.ExecutionConfig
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
  localSprout : Bool := false
  joinSplitSignatures : Option JoinSplitPlan.LocalSignatureMode := none
  localSapling : Option SaplingGroth16.Keys := none
  actionMode : Zcash.Validation.Historical.Ironwood.ProofMode
  checkAction : Zcash.Primitives.Ironwood.Input → Zcash.Validation.Historical.Ironwood.LocalAuthorization.Verdict
  sproutGroth16 : JoinSplitPlan.Groth16Route := .native
  sproutPhgr : JoinSplitPlan.PhgrRoute := .native
  config : Option ExecutionConfig := none

public def Providers.receiptMode (p : Providers) : MixedBlockValidation.ReceiptMode :=
  p.actionMode.receiptMode p.localSapling.isSome

/-- Residual after state production, before projecting standalone signatures.
The full internal schedule remains with the pending owner for the scope check. -/
public def externalJobs (state : LocalState.Mode) (jobs : List Job) : List Job :=
  if state.enabled then jobs.filter (fun j => state.external j.kind) else jobs

public def Providers.proofRoute (p : Providers) : JoinSplitPlan.ProofRoute :=
  ⟨p.sproutGroth16, p.sproutPhgr⟩

/-- The same residual projection is used for plans, resume coverage and
finished reports. All three independent owners preserve slot ordering. -/
public def Providers.wireJobs (p : Providers) (jobs : List Job) : List Job :=
  p.proofRoute.wireJobs (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state jobs))

public def Providers.checkEra (p : Providers) (scope : MixedBlockValidation.Prepared) : Except Failure Unit := do
  if p.config.any (fun config => !config.supportsEra scope.prepared.era) then throw .signatureDeployment

/-- Only check the selected deployment against an actual successor policy.
Policy and cutoff refusals still come from the historical preparation. -/
public def Providers.rejectsNextEra (p : Providers) (parent : State) : Bool :=
  p.config.any fun config =>
    match MixedBlockValidation.selectNextPolicy parent with
    | .error _ => false
    | .ok policy => !config.supportsEra policy.era

public def Providers.configurationFields (p : Providers) : List (String × Json) :=
  let hash := if p.localHash then "local" else "native"
  [("shaMode", .str hash), ("blakeMode", .str hash)] ++
    p.config.toList.flatMap (fun config =>
      [("executionProfile", .str config.name), ("joinSplitSignatureDeployment", .str config.deploymentName)])

public def stateFields (state : LocalState.Mode) : List (String × Json) :=
  (if state.trees then [("treeOperations", .str "local")] else []) ++
  (if state.recovery then [("coinbaseRecovery", .str "local")] else []) ++
  (if state.orchardRecovery then [("orchardRecovery", .str "local")] else []) ++
  (if state.verdicts then [("verdicts", .str "local")] else [])

public abbrev Transport := ExceptT Failure IO

private def SignatureRows (p : Providers) (scope : MixedBlockValidation.Prepared)
    (supplied : List Receipt) (jobs : List Job) (rows : List Receipt) : Prop :=
  ∀ mode, p.joinSplitSignatures = some mode →
    MixedBlockValidation.localSignatureReceipts mode scope supplied jobs = .ok rows

private def signatureRows (p : Providers) (scope : MixedBlockValidation.Prepared) (supplied : List Receipt)
    (jobs : List Job) : Except Failure { rows : List Receipt // SignatureRows p scope supplied jobs rows } :=
  match selected : p.joinSplitSignatures with
  | none => .ok ⟨supplied, by intro mode impossible; rw [selected] at impossible; cases impossible⟩
  | some mode =>
    match checked : MixedBlockValidation.localSignatureReceipts mode scope supplied jobs with
    | .error e => .error (.finish e)
    | .ok rows => .ok ⟨rows, fun chosen eq => (Option.some.inj (selected.symm.trans eq)) ▸ checked⟩

private def ExchangesSignatureOrigin (p : Providers) (scope : MixedBlockValidation.Prepared)
    (supplied : List Receipt) (calls : Exchanges Transport) : Prop :=
  ∀ mode, p.joinSplitSignatures = some mode →
    ∃ rows, MixedBlockValidation.localSignatureReceipts mode scope supplied
        (externalJobs p.state (p.receiptMode.jobs scope)) = .ok rows ∧
      ScriptTrace.ReceiptOrigins rows calls.receipts

private def captureAttempt (p : Providers) (job : Nat) (scope : MixedBlockValidation.Prepared)
    (rows : List Receipt) (jobs : List Job) :
    IO (Except Failure { run : ScriptTrace.Capture // ScriptTrace.ReceiptOrigins rows run.receipts }) :=
  try
    (Except.ok ·) <$> (if p.state.verdicts then ScriptTrace.vacantCapture rows p.localHash p.script.enabled
      else ScriptTrace.captureWithOrigins p.note.path job scope.commitments.projection scope.prepared
        rows p.localHash false p.script jobs)
  catch e =>
    if e.toString.contains "script-backend resource:" then pure (.error .resource) else throw e

private def authorizeExchanges (p : Providers)
    (blake : List Blake2b256.Batch.Request → Transport (List Blake2b256.Batch.Reply))
    (script : ScriptTrace.Capture) (rounds : IO.Ref (Array Json)) (noteJob : Nat)
    (receipts : List Receipt) : Exchanges Transport :=
  let history := if p.localHash then History.concreteExchange else p.history.exchange
  let inspect : Except MixedBlockValidation.Error MixedBlockValidation.Accepted → Transport Unit := fun result => do
    if ← liftM script.replayMismatch then throw Failure.provider
    match result with
    | .ok _ | .error (.scriptExecution (.script ..)) =>
      unless ← liftM script.exhausted do throw Failure.provider
    | .error (.historyTransport e) => liftM (p.history.retireRejectedStream e)
    | _ => pure ()
  ⟨script.exchange blake, fun call req => liftM (history rounds call req),
    fun req => liftM (p.note.exchange none req), fun req => liftM (SaplingTree.exchange p.sapling none req),
    noteJob, receipts, inspect⟩

/-- The selected signatures are verified before Script dispatch. Erased
evidence ties the final exchanges to those exact signature-bearing rows. -/
private def authorizeCore (p : Providers) (job : Nat)
    (blake : List Blake2b256.Batch.Request → Transport (List Blake2b256.Batch.Reply))
    (scope : MixedBlockValidation.Prepared) (supplied : List Receipt) :
    Transport { calls : Exchanges Transport // ExchangesSignatureOrigin p scope supplied calls } := do
  let jobs := externalJobs p.state (p.receiptMode.jobs scope)
  let bound ← ExceptT.mk (pure (signatureRows p scope supplied jobs))
  let .ok noteJob ← liftM p.note.allocateJob | throw Failure.resource
  let .ok saplingJob ← liftM p.sapling.allocateJob | throw Failure.resource
  unless noteJob == saplingJob do throw Failure.provider
  let captured ← ExceptT.mk (captureAttempt p job scope bound.val jobs)
  let script := captured.val
  let checked : { rows : List Receipt // ScriptTrace.ReceiptOrigins script.receipts rows } ←
    match p.scriptChallenge with
    | none => pure ⟨script.receipts, ScriptTrace.ReceiptOrigins.refl _⟩
    | some challenge => do
      let changed ← liftM (ScriptTrace.challengeWithOrigins challenge script.receipts)
      let detail := Json.mkObj [("job", toJson noteJob), ("scriptMode", toJson p.script.name),
        ("scriptChallenge", toJson challenge), ("scriptCaptured", ScriptTrace.traceJson script.receipts),
        ("scriptTrace", ScriptTrace.traceJson changed.val), ("finished", toJson false)]
      liftM (IO.eprintln detail.compress)
      pure changed
  if p.script.enabled && !script.shaBound checked.val then throw scriptAssociation
  let rounds ← liftM (IO.mkRef (#[] : Array Json))
  return ⟨authorizeExchanges p blake script rounds noteJob checked.val, fun mode selected =>
    ⟨bound.val, bound.property mode selected, captured.property.trans checked.property⟩⟩

/-- All frontiers of a Sapling authorization use the common binding scope,
including the ZIP 243 components and final message. Script replay reserves
ordinals 4 and above. -/
@[expose] public def saplingDigestBatch (requests : List Blake2b256.Batch.Request) : Bool :=
  requests.head?.bind (·.signingRequest) == some 3

private def streamOperation (provider : ScriptBackend.Backend)
    (requests : List Blake2b256.Batch.Request) : IO (Except Failure (List Blake2b256.Batch.Reply)) :=
  tryCatch (Except.ok <$> provider.blake requests) fun _ =>
    pure (.error (if requests.any (fun r => !decide (ScriptBackend.BlakeFits r)) then
      .resource else .provider))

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

public def shaExchange (p : Providers) (trace : IO.Ref (List Json))
    (requests : List Sha256.Batch.Request) : Transport (List Sha256.Batch.Reply) :=
  HashBackend.shaExchange
    (fun | .transportLimit => .resource | _ => .provider)
    (if p.localHash then .local else .native) p.sha trace requests

public theorem shaExchange_concrete {p : Providers} {trace requests}
    (mode : p.localHash = true) :
    (shaExchange p trace requests).run = pure (.ok (Sha256.Batch.localExchange requests)) := by
  simp [shaExchange, mode]

private def backendCore (p : Providers) : IO (Backend Transport) := do
  let job ← p.sequence.modifyGet fun n => (n + 1, n + 1)
  let trace ← IO.mkRef []
  let blake := blakeExchange p trace
  let authorize := fun scope receipts => do
    let issued ← authorizeCore p job blake scope receipts
    pure issued.val
  return ⟨shaExchange p trace, blake, authorize, job⟩

/-- Leave an exact terminal prefix available to the ordinary finisher and
its failure diagnostics. No downstream authorizer or observer may turn
that terminal proof-schedule result into a successful publication. -/
public def sealSproutProofSchedule (rows : List Receipt) (calls : Exchanges Transport) : Exchanges Transport :=
  if rows.all (·.ok) then calls else
    { calls with inspect := fun
      | .error e => calls.inspect (.error e)
      | .ok _ => throw Failure.provider }

/-- Normalize the shared Sprout proof schedule before signatures and Script
enrichment. No proof input is reconstructed by those downstream owners. -/
public def withSproutGroth16 (p : Providers) (base : Backend Transport) : Backend Transport :=
  if !p.proofRoute.enabled then base else
  { base with authorize := fun scope supplied => do
      let jobs := JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope))
      let rows ← ExceptT.mk (pure ((p.proofRoute.normalize scope jobs supplied).mapError
        (Failure.finish ∘ MixedBlockValidation.Error.joinSplitInputs)))
      let calls ← base.authorize scope rows
      pure (sealSproutProofSchedule rows calls) }

public def backend (p : Providers) : IO (Backend Transport) := do
  let core ← backendCore p
  pure (withSproutGroth16 p core)

/-- This dispatch uses one fixed receipt owner for the entire invocation. -/
public def selectedChecker (p : Providers) (active : Backend Transport) : Checker Transport :=
  if p.actionMode != .native || p.localSapling.isSome then
    validateLocalProofsM p.checkAction p.actionMode p.localSapling active p.script p.localSprout
  else if p.localSprout then validateSproutM active p.script
  else if p.script.enabled then validateScriptsM active p.script else validateM active

public def reportAttempt (p : Providers) (c : Controller) {input : Candidate}
    (accepted : Checked c input) : IO Unit :=
  traceAttempt p.actionMode p.sproutGroth16.mode p.joinSplitSignatures
    ((if p.localHash then p.configurationFields else []) ++ stateFields p.state)
    p.wireJobs c accepted p.sproutPhgr.mode

/-- Apply an opt-in checked exchange realization without replacing the live
provider, authorizer, job allocation or historical issuance path. -/
public def attemptWith (p : Providers) (limit : Nat)
    (realize : Backend Transport → Backend Transport) : Checker IO := fun c input => do
  if c.generation ≥ limit then return .error .attemptBudget
  if p.rejectsNextEra c.active.state then return .error .signatureDeployment
  try
    let active := realize (← backend p)
    match ← (selectedChecker p active c input).run with
    | .error e => return .error e
    | .ok result =>
      if let .ok accepted := result then reportAttempt p c accepted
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

public def prepare (p : Providers) (c : Controller) (source : Input) : IO (Except Failure Pending) := do
  try
    match ← (prepareM (← backend p) c source).run with
    | .error e => return .error e
    | .ok (.error e) => return .error (.prepare e)
    | .ok (.ok scope) =>
      return do
        p.checkEra scope
        pendingWithLocalActions p.checkAction p.actionMode p.localSapling.isSome c source scope
  catch _ => return .error .provider

end Zcash.Runtime.Historical.BranchProbe
