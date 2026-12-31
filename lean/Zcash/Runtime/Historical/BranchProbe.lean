module

public import Zcash.Runtime.Historical.BranchRuntime
import Zcash.Runtime.Historical.BranchState
import Zcash.Runtime.Historical.AuthorizationMode
import Zcash.Runtime.Historical.BranchReplay
import Zcash.Runtime.Historical.SelectionProbe
import Zcash.Runtime.Historical.WitnessProbe
import all Zcash.Runtime.Historical.RedJubjub.Gate

namespace Zcash.Runtime.Historical.BranchProbe
open Lean Zcash.Types Zcash.Validation.Historical Zcash.Chain.Historical.Branch
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Chain.Historical

private structure ProbeProviders extends Providers where
  action : ActionPolicy

private def ProbeProviders.receiptMode (p : ProbeProviders) : MixedBlockValidation.ReceiptMode :=
  p.action.mode.receiptMode p.localSapling.isSome

private def ProbeProviders.policy (p : ProbeProviders) : Option ActionPolicy :=
  if p.action.mode == .native then none else some p.action

private def hash (h : Hash32) : Json := .str h.displayHex

/-- Qualification holds at most the last private preparation. It never
promotes it to the live slot, even if the consensus state is identical. -/
private structure Capture where
  issued : Array Nat := #[]
  plan : Option Pending := none

/-- Bounded instrumentation of the actual checker. At the final call it
persists a genuine preflight, then runs the full check with the supplied
receipts, an exhausted budget, or an unavailable SHA executable. No success
can be supplied or synthesized by the capture hook. -/
private def recording (p : ProbeProviders) (capture : IO.Ref Capture) (last : Nat) (kind : String)
    (realize : Backend Transport → Backend Transport) (localSprout : Bool) :
    Checker IO := fun work x => do
  capture.modify fun log => { log with issued := log.issued.push work.generation }
  if work.generation != last then return ← attemptWith p.toProviders last realize localSprout p.policy work x
  match ← prepare p.toProviders work x.source p.action.mode with
  | .error e => return .error e
  | .ok plan =>
    capture.modify fun log => { log with plan := some plan }
    let provider := if kind == "provider" then {p with sha := p.sha ++ "/unavailable"}
      else if kind == "wrong-result" then {p with scriptChallenge := some kind} else p
    return ← attemptWith provider.toProviders (if kind == "resource" then last else last + 1) realize localSprout p.policy work x

/-- Native invalidity after local proof and header checks identifies the terminal
job of an exact failed prefix. Read that already associated job from the request
that supplied the failed candidate, not from the active (unchanged) edge. -/
private def actionSignatureDetail (result : Outcome) (request : Json) : Option Json := do
  let some (.finish (.completion .nativeInvalid)) := result.failure | none
  let op ← (request.getObjValAs? String "op").toOption
  let frame ← match op with
    | "resume" | "deliver" =>
      ((request.getObjVal? "completion").bind (·.getObjVal? "response")).toOption
    | "advance" | "switch" | "trial" => do
      let blocks ← ((request.getObjVal? "blocks").bind Json.getArr?).toOption
      blocks[result.progress]?
    | _ => none
  let receipts ← ((frame.getObjVal? "finalize").bind (·.getObjVal? "receipts") |>.bind Json.getArr?).toOption
  let receipt ← receipts.back?
  let job ← (receipt.getObjVal? "job").toOption
  let kind ← (job.getObjValAs? Nat "kind").toOption
  if kind == 18 || kind == 19 then
    some (Json.mkObj [("stage", .str "completion"), ("reason", .str "native_invalid"), ("job", job)])
  else none

private def reply (initial : State) (consensus : Json) (result : Outcome) (full : Bool)
    (plan : Option Pending := none) (starting : Bool := false) (log : Capture := {})
    (joinSplitSignatures : Option JoinSplitPlan.LocalSignatureMode := none) (localSapling : Bool := false)
    (actionMode : Zcash.Validation.Historical.Ironwood.ProofMode := .native) (request : Json := .null)
    (stateMode : LocalState.Mode := {}) : IO Unit := do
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
        ("receivedAt", toJson saved.source.receivedAt), ("parent", parent),
        ("jobs", Protocol.encodeJobs (externalJobs stateMode saved.jobs))]
  let signatureFields := match joinSplitSignatures with
    | none => []
    | some mode =>
      let detail := match result.failure with
        | some (.finish (.joinSplitInputs (.localSignatureDisagreement tx adapter input))) =>
          [("kind", toJson "provider"), ("ordinal", toJson tx),
            ("detail", JoinSplitSignatures.signatureDetail tx adapter input)]
        | some (.finish (.joinSplitInputs (.localSignatureInvalid tx adapter input))) =>
          [("kind", toJson "complete"), ("ordinal", toJson tx),
            ("detail", JoinSplitSignatures.signatureDetail tx adapter input)]
        | _ => []
      [("joinSplitSignatureMode", toJson (JoinSplitSignatures.name mode))] ++ detail ++
        if starting || result.failure.isSome || result.progress == 0 then []
        else c.active.records.head?.toList.map (fun edge =>
          ("joinSplitSignatures", JoinSplitSignatures.observations mode edge.result))
  let saplingFields := if localSapling then ("saplingProofMode", toJson "local-sapling") ::
    (match result.failure with
     | some (.localSapling job error) => [("detail", localSaplingDetail job error)]
     | _ => [])
    else []
  let actionFields := if actionMode == .native then [] else ("ironwoodProofMode", toJson actionMode.name) ::
    (match result.failure with
     | some (.localAction error) => [("detail", Zcash.Runtime.Historical.Ironwood.detail error)]
     | _ => if actionMode == .localOnly then (actionSignatureDetail result request).toList.map ("detail", ·) else [])
  let row := Json.mkObj <| stateFields stateMode ++ signatureFields ++ saplingFields ++ actionFields ++ [
    ("status", .str status), ("generation", toJson c.generation), ("height", toJson s.height),
    ("tip", hash s.tip), ("progress", toJson result.progress), ("head", toJson (c.active.records.head?.map Edge.issued)),
    ("code", .str ((result.failure.map code).getD "ok")), ("state", state),
    ("occurrence", occurrence), ("issued", toJson log.issued), ("captured", captured),
    ("pending", toJson (plan.map Pending.generation)),
    ("jobs", (plan.map fun saved => Protocol.encodeJobs (externalJobs stateMode saved.jobs)).getD .null)]
  let out ← IO.getStdout
  out.putStrLn row.compress
  out.flush

private def operate (p : ProbeProviders) (c : Controller) (plan : Option Pending) (capture : IO.Ref Capture)
    (realize : Backend Transport → Backend Transport) (localSprout : Bool) (frame : Json) :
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
  let readCandidate := candidateWith p.joinSplitSignatures
  let .ok blocks := rows.mapM readCandidate | return refuse .record
  let check := attemptWith p.toProviders (c.generation + 1024) realize localSprout p.policy
  match op, blocks with
  | "prepare", [block] =>
    unless obj.size == 4 && plan.isNone do return refuse .stale
    match ← prepare p.toProviders c block.source p.action.mode with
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
    let result ← resumeM check c active ⟨owner, block⟩ p.receiptMode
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
      unless obj.size == 6 && !blocks.isEmpty && (["receipt", "resource", "provider"].contains kind ||
          (kind == "wrong-result" && p.script.verify.isSome)) do
        return refuse .record
      let result ← switchM (recording p capture (c.generation + blocks.length - 1) kind realize localSprout) c keys blocks
      if result.failure.isNone then capture.set {}
      return (result, none)
    let budget := (frame.getObjValAs? Nat "budget").toOption
    unless op == "switch" && obj.size == (if budget.isSome then 6 else 5) do return refuse .record
    return (← switchM (attemptWith p.toProviders (c.generation + budget.getD 1024) realize localSprout p.policy) c keys blocks, none)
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

private def genesis (line : String) (original : Option System.FilePath) : IO State := do
  match original with
  | none =>
    let (.ready initial none, .single output) := Protocol.processLine .cold line
      | throw (IO.userError "expected valid checked genesis")
    unless (output.getObjValAs? String "outcome").toOption == some "initialized" do
      throw (IO.userError "genesis refused")
    return initial
  | some path =>
    let (profile, block, receipt) ← match Protocol.decodeGenesisLine line with
      | .ok row => pure row
      | .error (.malformed detail) => throw (IO.userError detail)
    let raw ← IO.FS.withFile path .read (fun file => file.read 2100001)
    if raw.size > 2100000 then throw (IO.userError "resource: equihash-genesis-size")
    match ConcreteEquihash.initializeRaw profile raw block receipt with
    | .ok state => return state
    | .error error => throw (IO.userError s!"equihash genesis: {code (equihashFailure error)}")

private def serve (p : ProbeProviders) (path : System.FilePath) (original : Option System.FilePath)
    (extend : Backend Transport → Backend Transport)
    (checkProfile : Option (Zcash.Network.Historical.Profile → Bool)) (localSprout : Bool) : IO Unit := do
  let line ← IO.FS.readFile path
  let initial ← genesis line original
  if localSprout && !ConcreteSprout.checkProfile initial.profile then
    throw (IO.userError "initialize: sprout-empty-tree")
  if checkProfile.any (fun check => !check initial.profile) ||
      (p.state.trees && !ConcretePedersen.checkProfile initial.profile) then
    throw (IO.userError "initialize: sapling-empty-tree")
  let extended := if original.isSome then withEquihash ∘ extend else extend
  let realize := withState p.state p.receiptMode ∘ extended
  let consensus ← IO.ofExcept ((Json.parse line).bind (·.getObjVal? "consensus"))
  let mut c : Controller := ⟨⟨initial, []⟩, 0⟩
  let mut plan := none
  let mut selection : Option SelectionProbe.Session := none
  let mut publication : Option WitnessProbe.Publication := none
  let capture ← IO.mkRef ({} : Capture)
  reply initial consensus ⟨c, none, 0⟩ true none true (joinSplitSignatures := p.joinSplitSignatures)
    (localSapling := p.localSapling.isSome) (actionMode := p.action.mode) (stateMode := p.state)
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
    -- Selection owns the controller once opened; direct operations cannot bypass it.
    if selection.isSome || (op.any (·.startsWith "work") && plan.isNone) then
      selection ← SelectionProbe.operate (candidateWith p.joinSplitSignatures)
        (fun limit => attemptWith p.toProviders limit realize localSprout p.policy)
        (fun limit => publishRetained p.toProviders limit realize localSprout p.policy)
        (observe initial consensus) c selection (json.toOption.getD .null)
      if let some run := selection then c := run.book.current
      publication := none
      continue
    let trial := op == some "trial"
    if trial then capture.set {}
    let (result, next) ← match json with
      | .ok frame => operate p c plan capture realize localSprout frame
      | .error _ => pure (⟨retire c, some .resource, 0⟩, none)
    publication := some ⟨c, result⟩
    c := result.published
    plan := next
    let log ← if trial then capture.get else pure {}
    reply initial consensus result ((json.bind (·.getObjValAs? Bool "observe")).toOption.getD true)
      plan false log p.joinSplitSignatures p.localSapling.isSome p.action.mode (json.toOption.getD .null) p.state
  throw (IO.userError "branch session request limit")

public def runWith (check : Zcash.Primitives.Ironwood.Input →
      Zcash.Validation.Historical.Ironwood.LocalAuthorization.Verdict)
    (extend : MixedBlockValidation.ReceiptMode → Backend Transport → Backend Transport)
    (checkProfile : Option (Zcash.Network.Historical.Profile → Bool)) (args : List String)
    (profile : ScriptLocal.Profile := {}) (localSprout : Bool := false) : IO UInt32 := do
  let sha :: blake :: native :: init :: mode :: extra := args | return 2
  unless mode == "local" || mode == "native" do return 2
  let some (extra, joinSplitSignatures) := JoinSplitSignatures.options extra | return 2
  let (flags, extra) := extra.partition AuthorizationMode.isFlag
  let some auth := AuthorizationMode.retained flags | return 2
  let original ← match extra with
    | [] => pure none
    | ["--local-equihash", path] => pure (some (System.FilePath.mk path))
    | _ => return 2
  let keys ← if auth.sapling == .fullLocal then some <$> RedJubjub.selectedKeys else pure none
  let p : ProbeProviders := { toProviders := ⟨sha, blake, ← History.Backend.create blake, ← NoteTree.Backend.create native,
    ← NoteTree.Backend.createSapling native, mode == "local", ← IO.mkRef 0, profile, none, auth.state,
    joinSplitSignatures, keys⟩, action := ⟨auth.action, check⟩ }
  try
    serve p init original (extend p.receiptMode) checkProfile (localSprout || auth.state.trees)
    return 0
  finally
    p.note.stop
    p.sapling.stop
    p.history.stop

public def run (check : Zcash.Primitives.Ironwood.Input →
    Zcash.Validation.Historical.Ironwood.LocalAuthorization.Verdict) (args : List String) : IO UInt32 :=
  runWith check (fun _ => id) none args

end Zcash.Runtime.Historical.BranchProbe
