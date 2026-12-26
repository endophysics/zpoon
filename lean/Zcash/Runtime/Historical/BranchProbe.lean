module

import Zcash.Chain.Historical.BranchExec
import Zcash.Chain.Historical.SeedExec
import Zcash.Runtime.Historical.SelectionProbe
import Zcash.Runtime.Historical.WitnessProbe
import Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.Historical.History
import Zcash.Runtime.Historical.ScriptTrace
import Zcash.Runtime.Historical.SaplingTree

namespace Zcash.Runtime.Historical.BranchProbe

open Lean Zcash.Types Zcash.Validation.Historical Zcash.Chain.Historical.Branch
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Chain.Historical

private structure Providers where
  sha : String
  blake : String
  history : History.Backend
  note : NoteTree.Backend
  sapling : NoteTree.Backend
  localHash : Bool
  sequence : IO.Ref Nat

private abbrev Transport := ExceptT Failure IO

private def backend (p : Providers) : IO (Backend Transport) := do
  let job ← p.sequence.modifyGet fun n => (n + 1, n + 1)
  let trace ← IO.mkRef []
  let sha := fun requests => ExceptT.mk do
    match ← (LegacyIdentity.exchange p.sha trace requests).run with
    | .error .transportLimit => return .error Failure.resource
    | .error _ => return .error .provider
    | .ok replies => return .ok replies
  let blake := fun (requests : List Blake2b256.Batch.Request) => ExceptT.mk do
    if p.localHash then
      if requests.isEmpty then return .ok []
      if requests.any (fun r => r.input.size > Blake2b256.Batch.maxInputBytes) then return .error Failure.resource
      if let .error _ ← (SignatureDigest.envelope requests).run then return .error Failure.resource
      return .ok (ConcreteBlake.exchange requests)
    match ← (SignatureDigest.exchange p.blake trace requests).run with
    | .error .transportLimit | .error .requestLimit => return .error .resource
    | .error _ => return .error .provider
    | .ok replies => return .ok replies
  let authorize : MixedBlockValidation.Prepared → List Receipt → Transport (Exchanges Transport) := fun scope receipts => do
    let .ok noteJob ← liftM p.note.allocateJob | throw Failure.resource
    let .ok saplingJob ← liftM p.sapling.allocateJob | throw Failure.resource
    unless noteJob == saplingJob do throw Failure.provider
    let script ← liftM (ScriptTrace.capture p.note.path job scope.commitments.projection scope.prepared receipts p.localHash)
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
      noteJob, script.receipts, inspect⟩ : Exchanges Transport)
  return ⟨sha, blake, authorize, job⟩

private def attempt (p : Providers) (limit : Nat) : Checker IO := fun c input => do
  if c.generation ≥ limit then return .error .resource
  try
    match ← (validateM (← backend p) c input).run with
    | .error e => return .error e
    | .ok result => return result
  catch _ =>
    p.history.stop
    p.note.retire
    p.sapling.retire
    return .error .provider

/-- The legacy request tag identifies a captured input, not a branch owner.
Advance/switch deliberately reuse observations: `validateM` freshly prepares
the whole buffer and its checker matches the ordered full jobs, including
previous outputs. Script and staged primitive exchanges run anew. -/
private def candidate (frame : Json) : Except String Candidate := do
  let request ← frame.getObjVal? "request"
  let raw ← LegacyIdentity.decodeHex (← request.getObjVal? "sourceHex")
  let receivedAt ← frame.getObjValAs? Nat "receivedAt"
  unless (← frame.getObj?).size == 3 && (← request.getObj?).size == 6 &&
      !(← request.getObjValAs? String "id").isEmpty && (← request.getObjValAs? Nat "job") < 2^64 &&
      (← request.getObjValAs? Nat "start") == 0 && (← request.getObjValAs? Nat "limit") == raw.size &&
      (← request.getObjVal? "parentHistoryRoot") == .null && receivedAt < 2^64 && raw.size ≤ 2100000 do
    throw "expected exact original frame"
  let .ok receipts := Protocol.decodeFinalizeFrame (← frame.getObjVal? "finalize").compress
    | throw "invalid receipt envelope"
  return ⟨⟨raw, receivedAt⟩, receipts⟩

private def mapJson {α β} (rows : List (α × β)) (key : α → Json) (value : β → Json) : Json :=
  .arr (rows.toArray.map fun (k, v) => .arr #[key k, value v])

private def hash (h : Hash32) : Json := .str h.displayHex
private def inventory (m : Zcash.Validation.Historical.HashSet) := mapJson m.toList hash hash

/-- The legacy snapshot omits some map values and dormant pools. Include
all ten key/value maps and both stored and logical NSM, without changing
that worker's protocol. The profile's serialized consensus was decoded by
that same worker and must equal this actual state's complete deployment. -/
private def observe (initial : State) (consensus : Json) (s : State) : IO Json := do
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

private def code : Failure → String
  | .stale => "stale" | .record => "record" | .unavailable => "unavailable"
  | .provider => "provider" | .resource => "resource"
  | .prepare (.prepare (.unsupported .nu8)) => "capability"
  | .prepare (.prepare .localFuture) => "local-future"
  | .prepare (.prepare (.rejected _ .headerTime)) => "header-time"
  | .prepare _ => "prepare"
  | .finish (.completion .receipt) => "receipt"
  | .finish (.scriptExecution (.script ..)) => "script"
  | .finish (.saplingRecovery _) => "sapling-recovery-provider"
  | .finish (.noteTreeTransport _) | .finish (.saplingTreeTransport _) | .finish (.historyTransport _) => "provider"
  | .finish _ => "finish"

/-- Qualification holds at most the last private preparation. It never
promotes it to the live slot, even if the consensus state is identical. -/
private structure Capture where
  issued : Array Nat := #[]
  plan : Option Pending := none

private def prepare (p : Providers) (c : Controller) (source : Input) : IO (Except Failure Pending) := do
  try
    match ← (prepareM (← backend p) c source).run with
    | .error e => return .error e
    | .ok (.error e) => return .error (.prepare e)
    | .ok (.ok scope) => return .ok (pending c source scope)
  catch _ => return .error .provider

/-- Bounded instrumentation of the actual checker. At the final call it
persists a genuine preflight, then runs the full check with the supplied
receipts, an exhausted budget, or an unavailable SHA executable. No success
can be supplied or synthesized by the capture hook. -/
private def recording (p : Providers) (capture : IO.Ref Capture) (last : Nat) (kind : String) :
    Checker IO := fun work x => do
  capture.modify fun log => { log with issued := log.issued.push work.generation }
  if work.generation != last then return ← attempt p last work x
  match ← prepare p work x.source with
  | .error e => return .error e
  | .ok plan =>
    capture.modify fun log => { log with plan := some plan }
    let provider := if kind == "provider" then {p with sha := p.sha ++ "/unavailable"} else p
    return ← attempt provider (if kind == "resource" then last else last + 1) work x

private def reply (initial : State) (consensus : Json) (result : Outcome) (full : Bool)
    (plan : Option Pending := none) (starting : Bool := false) (log : Capture := {}) : IO Unit := do
  let c := result.published
  let s := c.active.state
  let status := if starting then "initialized" else if result.failure.isSome then "refused" else "ok"
  let state ← if full then observe initial consensus s else pure Json.null
  let occurrence := match full, c.active.records with
    | true, edge :: _ => Json.mkObj [("issued", toJson edge.issued),
        ("sourceHex", .str (Protocol.hexOfBytes edge.source.raw)), ("receivedAt", toJson edge.source.receivedAt)]
    | _, _ => Json.null
  let captured ← match log.plan with
    | none => pure Json.null
    | some saved => do
      let parent ← observe initial consensus saved.parent
      pure <| Json.mkObj [("owner", toJson saved.generation), ("sourceHex", .str (Protocol.hexOfBytes saved.source.raw)),
        ("current", toJson (current c saved saved.generation saved.source)),
        ("receivedAt", toJson saved.source.receivedAt), ("parent", parent), ("jobs", Protocol.encodeJobs saved.jobs)]
  let row := Json.mkObj [("status", .str status), ("generation", toJson c.generation), ("height", toJson s.height),
    ("tip", hash s.tip), ("progress", toJson result.progress), ("head", toJson (c.active.records.head?.map Edge.issued)),
    ("code", .str ((result.failure.map code).getD "ok")), ("state", state),
    ("occurrence", occurrence), ("issued", toJson log.issued), ("captured", captured),
    ("pending", toJson (plan.map Pending.generation)), ("jobs", (plan.map (Protocol.encodeJobs ·.jobs)).getD .null)]
  let out ← IO.getStdout
  out.putStrLn row.compress
  out.flush

private def operate (p : Providers) (c : Controller) (plan : Option Pending) (capture : IO.Ref Capture) (frame : Json) :
    IO (Outcome × Option Pending) := do
  let refuse : Failure → Outcome × Option Pending := fun e => (⟨retire c, some e, 0⟩, none)
  let some op := (frame.getObjValAs? String "op").toOption | return refuse .record
  let some obj := frame.getObj?.toOption | return refuse .record
  if op == "snapshot" && obj.size == 2 then return (⟨c, none, 0⟩, plan)
  -- No snapshot or journal import. Each write compares the session's current generation.
  unless (frame.getObjValAs? Nat "generation").toOption == some c.generation do return refuse .stale
  unless (frame.getObjValAs? Bool "observe").isOk do return refuse .record
  let some rows := (frame.getObjValAs? (List Json) "blocks").toOption | return refuse .record
  if rows.length > 1024 then return refuse .resource
  let .ok blocks := rows.mapM candidate | return refuse .record
  let check := attempt p (c.generation + 1024)
  match op, blocks with
  | "prepare", [block] =>
    unless obj.size == 4 && plan.isNone do return refuse .stale
    match ← prepare p c block.source with
    | .error e => return refuse e
    | .ok prepared => return (⟨c, none, 0⟩, some prepared)
  | "resume", [] | "deliver", [] =>
    let .ok envelope := frame.getObjVal? "completion" | return refuse .record
    let .ok fields := envelope.getObj? | return refuse .record
    unless obj.size == 5 && fields.size == 2 do return refuse .record
    let .ok owner := envelope.getObjValAs? Nat "owner" | return refuse .stale
    let .ok block := (envelope.getObjVal? "response").bind candidate | return refuse .record
    let selected ← if op == "deliver" then do pure (← capture.get).plan else pure plan
    let some active := selected | return refuse .stale
    let result ← resumeM check c active ⟨owner, block⟩
    return (result, if result.published.generation == c.generation then plan else none)
  | "advance", [_] =>
    unless obj.size == 4 do return refuse .record
    return (← switchM check c [] blocks, none)
  | "switch", _ | "trial", _ | "detach", [] =>
    let some ids := (frame.getObjValAs? (List Nat) "undo").toOption | return refuse .record
    if ids.length > 1024 then return refuse .resource
    let keys ← match selectHandles c.generation c.active.records ids with
      | .ok keys => pure keys
      | .error e => return refuse e
    if op == "detach" && obj.size == 5 then return (detach c keys, none)
    if op == "trial" then
      let .ok kind := frame.getObjValAs? String "failure" | return refuse .record
      unless obj.size == 6 && !blocks.isEmpty && ["receipt", "resource", "provider"].contains kind do
        return refuse .record
      let result ← switchM (recording p capture (c.generation + blocks.length - 1) kind) c keys blocks
      if result.failure.isNone then capture.set {}
      return (result, none)
    let budget := (frame.getObjValAs? Nat "budget").toOption
    unless op == "switch" && obj.size == (if budget.isSome then 6 else 5) do return refuse .record
    return (← switchM (attempt p (c.generation + budget.getD 1024)) c keys blocks, none)
  | _, _ => return refuse .record

private def auditEntry (edge : Edge) : Json :=
  let e := Seed.entry edge
  let h := e.before.height + 1
  let fees := e.prepared.feeTotal
  Json.mkObj [("height", toJson h), ("issued", toJson edge.issued), ("parent", hash e.before.tip),
    ("tip", hash e.after.tip), ("sourceHex", .str (Protocol.hexOfBytes e.raw)), ("receivedAt", toJson e.receivedAt),
    ("totalSubsidy", toJson e.prepared.totalSubsidy), ("fees", toJson fees),
    ("minerFees", toJson (sourceMinerFees e.before.profile.consensus h fees)), ("claim", toJson e.claim),
    ("deferred", toJson e.prepared.deferredNetChange), ("loss", toJson e.loss)]

private def auditJson (c : Controller) (k : Nat) (r : Seed.Report) : Json :=
  let s := c.active.state
  Json.mkObj [("generation", toJson c.generation), ("height", toJson s.height), ("tip", hash s.tip),
    ("profileId", toJson s.profile.profileId), ("profileSha256", toJson s.profile.profileSha256),
    ("activation", toJson (Seed.activation s.profile.consensus)), ("seed", toJson (Seed.seed s.profile.consensus)),
    ("checkpoint", toJson k), ("checkpointTip", hash r.checkpointTip), ("checkpointLoss", toJson r.checkpointLoss),
    ("lossTotal", toJson r.lossTotal), ("scheduled", toJson r.scheduled), ("issued", toJson r.issued),
    ("stored", toJson r.stored), ("logical", toJson r.logical), ("credit", toJson r.credit),
    ("backed", toJson r.backed), ("exact", toJson r.exact), ("storedBound", toJson r.storedBound),
    ("logicalBound", toJson r.logicalBound), ("entries", .arr (c.active.records.reverse.toArray.map auditEntry))]

private def serve (p : Providers) (path : System.FilePath) : IO Unit := do
  let line ← IO.FS.readFile path
  let (.ready initial none, .single output) := Protocol.processLine .cold line
    | throw (IO.userError "expected valid checked genesis")
  unless (output.getObjValAs? String "outcome").toOption == some "initialized" do
    throw (IO.userError "genesis refused")
  let consensus ← IO.ofExcept ((Json.parse line).bind (·.getObjVal? "consensus"))
  let mut c : Controller := ⟨⟨initial, []⟩, 0⟩
  let mut plan := none
  let mut selection : Option SelectionProbe.Session := none
  let mut publication : Option WitnessProbe.Publication := none
  let capture ← IO.mkRef ({} : Capture)
  reply initial consensus ⟨c, none, 0⟩ true none true
  let reader ← Frames.Reader.ofStream (← IO.getStdin) Protocol.maxFrameBytes
  for _ in [:4096] do
    let incoming ← reader.readFrame
    if let .ok none := incoming then return
    let json := incoming.bind fun line => Json.parse (line.getD "")
    let op := (json.bind (·.getObjValAs? String "op")).toOption
    if op == some "witnessSource" || op == some "witness" then
      let out ← IO.getStdout
      let observation ← WitnessProbe.observe p.note.path c publication (json.toOption.getD .null)
      out.putStrLn observation.compress
      out.flush
      continue
    if op == some "seedAudit" then
      let out ← IO.getStdout
      if let .ok k := json.bind (·.getObjValAs? Nat "checkpoint") then
        if k ≤ c.active.state.height && (json.bind (·.getObj?)).toOption.any (·.size == 2) then
          let (unchanged, report) := Seed.audit c k
          c := unchanged
          out.putStrLn (auditJson c k report).compress
          out.flush
          continue
      out.putStrLn (Json.mkObj [("error", .str "invalid checkpoint")]).compress
      out.flush
      continue
    -- Once selection owns the controller, no direct switch or live reply
    -- may bypass its observation registry. Opening never adopts a live job.
    if selection.isSome || (op.any (·.startsWith "work") && plan.isNone) then
      selection ← SelectionProbe.operate candidate (attempt p) (observe initial consensus)
        c selection (json.toOption.getD .null)
      if let some run := selection then c := run.book.current
      publication := none
      continue
    let trial := op == some "trial"
    if trial then capture.set {}
    let (result, next) ← match json with
      | .ok frame => operate p c plan capture frame
      | .error _ => pure (⟨retire c, some .resource, 0⟩, none)
    publication := some ⟨c, result⟩
    c := result.published
    plan := next
    let log ← if trial then capture.get else pure {}
    reply initial consensus result ((json.bind (·.getObjValAs? Bool "observe")).toOption.getD true) plan false log
  throw (IO.userError "branch session request limit")

public def run (args : List String) : IO UInt32 := do
  let [sha, blake, native, init, mode] := args | return 2
  unless mode == "local" || mode == "native" do return 2
  let p : Providers := ⟨sha, blake, ← History.Backend.create blake, ← NoteTree.Backend.create native,
    ← NoteTree.Backend.createSapling native, mode == "local", ← IO.mkRef 0⟩
  try
    serve p init
    return 0
  finally
    p.note.stop
    p.sapling.stop
    p.history.stop

end Zcash.Runtime.Historical.BranchProbe
