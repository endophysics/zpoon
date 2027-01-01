module

public import Zcash.Runtime.Historical.ScriptBackend
public import Zcash.Runtime.Historical.Protocol
public import Zcash.Validation.Historical.ScriptExecutionExec

public section

namespace Zcash.Runtime.Historical.ScriptTrace

open Lean Zcash.Pools.Transparent.Script Zcash.Primitives.Historical
open Zcash.Validation.Historical Zcash.Primitives.Blake2b256
open Zcash.Validation.Historical.ScriptExecution (selected program spends version)
open ScriptDigest (TxView)

/-- The runtime only proposes transcripts. The pure and staged consumers
reconstruct the complete plan, including all control-dependent calls. -/
def drive (call : Nat → VM.Event → IO VM.Event) (plan : VM.Plan Unit)
    (events : Array VM.Event := #[]) : IO (List VM.Event × Except VM.Failure Unit) := do
  match plan with
  | .done result => return (events.toList, result)
  | .attempt c next => drive call next (events.push (.attempt c))
  | .hash site algorithm input next =>
    let answer ← call events.size (.hash site algorithm input .empty)
    let .hash _ _ _ output := answer | throw (IO.userError "script-backend protocol: expected hash")
    drive call (next output) (events.push answer)
  | .verify trial next =>
    let answer ← call events.size (.verify trial .empty false)
    let .verify _ _ valid := answer | throw (IO.userError "script-backend protocol: expected verification")
    drive call (next valid) (events.push answer)

/-- The first pass computes the dynamically selected BLAKE digests before
verification. The second pass consumes the retained replies via `Staged.runM`. -/
abbrev Batches := IO.Ref (Array (List Batch.Reply))

def answer (backend : ScriptBackend.Backend) (batches : Batches)
    (signing : IO.Ref (Array VM.Event)) (job txIndex : Nat)
    (tx : TxView) (previous : List Output) (input : Nat) (identity : Json)
    (ordinal : Nat) (event : VM.Event) (concrete : Bool := false) (localSha : Bool := false)
    (hash160 : Option (IO.Ref (Array VM.Event)) := none) (profile : ScriptLocal.Profile := {}) : IO VM.Event := do
  let localSha := localSha || profile.enabled
  let context := Json.mkObj [("source", identity), ("job", toJson job), ("transaction", toJson txIndex),
    ("version", toJson (version tx)), ("branch", toJson tx.branch), ("input", toJson input),
    ("ordinal", toJson ordinal)]
  match event with
  | .attempt _ => throw (IO.userError "script-backend protocol: attempt is local")
  | .hash _ algorithm .. =>
    let reply ← if profile.hash.isSome then ScriptBackend.owned profile context event
      else if localSha then backend.callSha context event else backend.call context event
    if localSha && algorithm == .hash160 then
      if let some retained := hash160 then retained.modify (·.push reply)
    return reply
  | .verify trial .. =>
    let exchange := fun requests => do
      let replies ← if concrete then ScriptBackend.Backend.localBlake requests else backend.blake requests
      batches.modify (·.push replies)
      return replies
    match ← ScriptDigest.messageM exchange job txIndex tx previous input ordinal trial with
    | .error (.schedule (.batch .inputLimit)) | .error (.zip (.batch .inputLimit)) =>
      throw (IO.userError "script-backend resource: message")
    | .error e => throw (IO.userError s!"script-backend protocol: message {reprStr e}")
    | .ok (.ready digest) =>
      if profile.verify.isSome then ScriptBackend.owned profile context (.verify trial digest.val false)
      else backend.call context (.verify trial digest.val false)
    | .ok (.sha256d bytes) =>
      let call := VM.Event.hash trial.candidate.site .hash256 bytes .empty
      let signingContext := context.setObjVal! "trial" (ScriptBackend.eventJson (.attempt trial.candidate))
      let reply ← if profile.hash.isSome then ScriptBackend.owned profile signingContext call
        else if localSha then backend.callSha signingContext call else backend.call signingContext call
      let .hash _ _ _ digest := reply | throw (IO.userError "script-backend protocol: signing hash")
      signing.modify (·.push reply)
      if profile.verify.isSome then ScriptBackend.owned profile context (.verify trial digest false)
      else backend.call context (.verify trial digest false)

/-- Script enrichment can change only the Script transcript, not the owning
job or any independently checked result attached to the receipt. -/
def ReceiptOrigins (original enriched : List Receipt) : Prop :=
  ∀ row ∈ enriched, ∃ source ∈ original,
    { row with scriptExecution := none } = { source with scriptExecution := none }

theorem ReceiptOrigins.refl (rows : List Receipt) : ReceiptOrigins rows rows :=
  fun row mem => ⟨row, mem, rfl⟩

theorem ReceiptOrigins.trans {original middle enriched : List Receipt}
    (first : ReceiptOrigins original middle) (last : ReceiptOrigins middle enriched) :
    ReceiptOrigins original enriched := by
  intro row mem
  obtain ⟨prior, present, same⟩ := last row mem
  obtain ⟨source, sourceMem, bound⟩ := first prior present
  exact ⟨source, sourceMem, same.trans bound⟩

theorem ReceiptOrigins.signature {original enriched : List Receipt} (origins : ReceiptOrigins original enriched)
    {row : Receipt} (member : row ∈ enriched) {observation} (seen : row.sproutSignature = some observation) :
    ∃ source ∈ original, source.sproutSignature = some observation := by
  obtain ⟨source, sourceMem, same⟩ := origins row member
  exact ⟨source, sourceMem, (congrArg Receipt.sproutSignature same).symm.trans seen⟩

private abbrev ScriptRows (original : List Receipt) :=
  { rows : Array Receipt // ReceiptOrigins original rows.toList }

private def ScriptRows.push {original : List Receipt} (rows : ScriptRows original)
    (source : Receipt) (mem : source ∈ original) (row : Receipt)
    (same : { row with scriptExecution := none } = { source with scriptExecution := none }) : ScriptRows original :=
  ⟨rows.val.push row, by
    intro row listed
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at listed
    rcases listed with old | rfl
    · exact rows.property row old
    · exact ⟨source, mem, same⟩⟩

private def attachWithOrigins (backend : ScriptBackend.Backend) (batches : Batches) (job : Nat)
    (projection : MixedBlockProjection.Projection) (prepared : Prepared) (receipts : List Receipt)
    (concrete : Bool := false) (localSha : Bool := false)
    (hash160 : Option (IO.Ref (Array VM.Event)) := none) (profile : ScriptLocal.Profile := {})
    (jobs : List Job) : IO { rows : List Receipt // ReceiptOrigins receipts rows } := do
  -- A malformed or refused native frame must reach the usual completion
  -- guard unchanged. Never request work on a foreign previous-output vector.
  unless receipts.all (·.ok) && receipts.map (·.job) == jobs do
    return ⟨receipts, ReceiptOrigins.refl receipts⟩
  let mut result : ScriptRows receipts := ⟨#[], by intro _ mem; cases mem⟩
  let mut failed := false
  for mem : r in receipts do
    if failed then
      result := result.push r mem r rfl
      continue
    match selected projection prepared r.job with
    | none => result := result.push r mem r rfl
    | some tx =>
      unless ScriptExecution.admitted prepared tx do
        return ⟨receipts, ReceiptOrigins.refl receipts⟩
      let mut inputs : Array ScriptInput := #[]
      let mut i := 0
      let origin := Json.mkObj [("rawSha256", .str r.job.rawSha256.displayHex),
        ("parent", .str r.job.parentHash.displayHex), ("profile", .str r.job.profileSha256),
        ("height", toJson r.job.height)]
      for wire in spends tx r.job.txIndex, coin in r.job.previousOutputs do
        if failed then break
        let signing ← IO.mkRef #[]
        let (events, verdict) ← drive (fun ordinal event =>
          answer backend batches signing job r.job.txIndex tx r.job.previousOutputs i origin ordinal event concrete localSha hash160 profile)
          (program tx i wire coin)
        inputs := inputs.push ⟨i, events, (← signing.get).toList⟩
        i := i+1
        if let .error _ := verdict then failed := true
      result := result.push r mem { r with scriptExecution := some ⟨r.job, version tx, tx.branch, inputs.toList⟩ } rfl
  return ⟨result.val.toList, result.property⟩

def attach (backend : ScriptBackend.Backend) (batches : Batches) (job : Nat)
    (projection : MixedBlockProjection.Projection) (prepared : Prepared) (receipts : List Receipt)
    (concrete : Bool := false) (localSha : Bool := false)
    (hash160 : Option (IO.Ref (Array VM.Event)) := none) (profile : ScriptLocal.Profile := {})
    (jobs : List Job := prepared.jobs) : IO (List Receipt) :=
  (·.val) <$> attachWithOrigins backend batches job projection prepared receipts concrete localSha hash160 profile jobs

structure Capture where
  receipts : List Receipt
  replies : Array (List Batch.Reply)
  position : IO.Ref Nat
  concrete : Bool
  mismatch : IO.Ref Bool
  localSha : Bool
  hash160 : Array VM.Event

/-- Nothing in this inventory could dispatch a Script VM operation. The
ordinary association and replay checks still inspect the unchanged rows. -/
def vacantPlan (projection : MixedBlockProjection.Projection) (prepared : Prepared) (rows : List Receipt) : Bool :=
  rows.all fun row => (selected projection prepared row.job).isNone

def vacantCapture (rows : List Receipt) (concrete localSha : Bool) :
    IO { run : Capture // ReceiptOrigins rows run.receipts } := do
  let position ← IO.mkRef 0
  let mismatch ← IO.mkRef false
  return ⟨⟨rows, #[], position, concrete, mismatch, localSha, #[]⟩, ReceiptOrigins.refl rows⟩

def captureWithOrigins (path : String) (job : Nat) (projection : MixedBlockProjection.Projection)
    (prepared : Prepared) (receipts : List Receipt) (concrete : Bool := false)
    (localSha : Bool := false) (profile : ScriptLocal.Profile := {}) (jobs : List Job := prepared.jobs) :
    IO { run : Capture // ReceiptOrigins receipts run.receipts } :=
  if vacantPlan projection prepared receipts then
    vacantCapture receipts concrete (localSha || profile.enabled)
  else do
    let provider ← ScriptBackend.Backend.create path
    try
      let batches ← IO.mkRef #[]
      let hash160 ← IO.mkRef #[]
      let enriched ← attachWithOrigins provider batches job projection prepared receipts concrete localSha (some hash160) profile jobs
      return ⟨⟨enriched.val, ← batches.get, ← IO.mkRef 0, concrete, ← IO.mkRef false,
        localSha || profile.enabled, ← hash160.get⟩, enriched.property⟩
    finally
      provider.stop

def capture (path : String) (job : Nat) (projection : MixedBlockProjection.Projection)
    (prepared : Prepared) (receipts : List Receipt) (concrete : Bool := false)
    (localSha : Bool := false) (profile : ScriptLocal.Profile := {}) (jobs : List Job := prepared.jobs) : IO Capture :=
  (·.val) <$> captureWithOrigins path job projection prepared receipts concrete localSha profile jobs

/-- Only Script signing coordinates use retained replies. Other domains
keep their existing exchange, including the independent Sapling calls. -/
def Capture.exchange [Monad m] [MonadLiftT IO m] (run : Capture)
    (other : List Batch.Request → m (List Batch.Reply)) (requests : List Batch.Request) :
    m (List Batch.Reply) := do
  if ((requests.head?.bind (·.signingRequest)).getD 0) < 4 then other requests
  else
    let i ← liftM (run.position.get : IO Nat)
    liftM (run.position.set (i+1) : IO Unit)
    let retained := run.replies[i]?.getD []
    if run.concrete then
      let expected ← liftM (ScriptBackend.Backend.localBlake requests)
      if retained != expected then
        liftM (run.mismatch.set true : IO Unit)
        return []
    pure retained

/-- Compare published HASH160 events with the exact replies obtained from the
transformed RIPEMD160 requests before those events were consumed by the VM. -/
def Capture.shaBound (run : Capture) (receipts : List Receipt) : Bool :=
  if !run.localSha then false else
  let events := receipts.flatMap fun r =>
    match r.scriptExecution with
    | none => []
    | some t => t.inputs.flatMap fun row => row.events.filter fun event =>
      match event with | .hash _ .hash160 .. => true | _ => false
  events == run.hash160.toList

def Capture.replayMismatch (run : Capture) : IO Bool :=
  run.mismatch.get

def Capture.exhausted (run : Capture) : IO Bool := do
  return (← run.position.get) == run.replies.size

/-- Corrupt an actual retained local replay batch before the checked consumer runs. -/
def Capture.challengeReplay (run : Capture) (name : String) : IO Capture := do
  unless run.concrete do throw (IO.userError "replay challenge requires concrete capture")
  unless (← run.position.get) == 0 do throw (IO.userError "replay challenge requires fresh capture")
  let some batch := run.replies[0]? | throw (IO.userError "replay challenge did not reach a batch")
  let first :: tail := batch | throw (IO.userError "replay challenge did not reach a reply")
  if name == "replay-extra" then return {run with replies := run.replies.push batch}
  if name == "replay-drop" then return {run with replies := run.replies.pop}
  let mut target := 0
  let altered ← match name with
    | "replay-digest" =>
      if first.digest.isEmpty then throw (IO.userError "replay challenge has empty digest")
      pure ({first with digest := first.digest.set! 0 (first.digest[0]! ^^^ 1)} :: tail)
    | "replay-personalization" =>
      let p := first.request.personalization
      let bytes := p.val.set! 0 (p.val[0]! ^^^ 1)
      if h : bytes.size = 16 then
        let wrong := Zcash.Primitives.Blake2b256.hash ⟨bytes, h⟩ first.request.input
        pure ({first with digest := wrong.val} :: tail)
      else throw (IO.userError "unexpected personalization width")
    | "replay-missing" => pure tail
    | "replay-surplus" => pure (batch ++ [first])
    | "replay-job" => pure ({first with request := {first.request with job := first.request.job + 1}} :: tail)
    | "replay-role" =>
      let stage := if first.request.stage == .primitive then Batch.Stage.final else Batch.Stage.primitive
      pure ({first with request := {first.request with stage}} :: tail)
    | "replay-site" => pure ({first with request := {first.request with index := first.request.index + 1}} :: tail)
    | "replay-stale" =>
      let some index := (List.range run.replies.size).find? (fun i =>
        i > 0 && run.replies[i]?.getD [] != batch)
        | throw (IO.userError "replay challenge did not reach a distinct later batch")
      target := index
      pure batch
    | _ => throw (IO.userError "unknown replay challenge")
  let position ← IO.mkRef 0
  let mismatch ← IO.mkRef false
  return {run with replies := run.replies.set! target altered, position, mismatch}

/-- Fault injection is selected only by the checked-history probe. Mutate the
actual completed input, not a reconstruction that never reaches finishM. -/
def challengeWithOrigins (name : String) (receipts : List Receipt) :
    IO { rows : List Receipt // ReceiptOrigins receipts rows } := do
  let mut result : ScriptRows receipts := ⟨#[], by intro _ mem; cases mem⟩
  let mut changed := false
  for mem : r in receipts do
    let some t := r.scriptExecution | result := result.push r mem r rfl; continue
    let ⟨i, events, signing⟩ :: tail := t.inputs | result := result.push r mem r rfl; continue
    let isCheck := fun (e : VM.Event) => match e with
      | .verify .. => name != "wrong-hash"
      | .hash .. => name == "wrong-hash"
      | _ => false
    if changed || !events.any isCheck then result := result.push r mem r rfl; continue
    let mutated := events.map fun event =>
      match event with
      | .verify trial digest valid =>
        match name with
        | "foreign-key" => .verify {trial with candidate := {trial.candidate with key := .empty}} digest valid
        | "wrong-digest" | "wrong-digest-false" =>
          .verify trial (digest.set! 0 (digest[0]! ^^^ 1)) (valid && name != "wrong-digest-false")
        | "wrong-result" => .verify trial digest (!valid)
        | _ => event
      | .hash site a input output =>
        if name == "wrong-hash" then .hash site a input (output.set! 0 (output[0]! ^^^ 1)) else event
      | _ => event
    let altered ← match name with
      | "missing" => pure { t with inputs := ⟨i, events.dropLast, signing⟩ :: tail }
      | "surplus" => pure { t with inputs := ⟨i, events ++ events, signing⟩ :: tail }
      | "wrong-index" => pure { t with inputs := ⟨i+1, events, signing⟩ :: tail }
      | "wrong-source" => pure { t with job := { t.job with txIndex := t.job.txIndex + 1 } }
      | "wrong-branch" => pure { t with branch := t.branch + 1 }
      | "foreign-key" | "wrong-digest" | "wrong-digest-false" | "wrong-result" | "wrong-hash" =>
        pure { t with inputs := ⟨i, mutated, signing⟩ :: tail }
      | _ => throw (IO.userError "unknown execution challenge")
    result := result.push r mem { r with scriptExecution := some altered } rfl
    changed := true
  unless changed do throw (IO.userError "challenge did not reach the requested primitive")
  return ⟨result.val.toList, result.property⟩

def challenge (name : String) (receipts : List Receipt) : IO (List Receipt) :=
  (·.val) <$> challengeWithOrigins name receipts

/-- Corrupt one actual retained local SHA event or signing digest. -/
def challengeSha (name : String) (receipts : List Receipt) : IO (List Receipt) := do
  unless name == "sha-event" || name == "sha-signing" do
    throw (IO.userError "unknown SHA challenge")
  let mut changed := false
  let mut result := #[]
  for r in receipts do
    let some t := r.scriptExecution | result := result.push r; continue
    let mut inputs := #[]
    for row in t.inputs do
      let mutate := fun (changed : Bool) (e : VM.Event) => match e with
        | .hash site algorithm input output =>
          if !changed && !output.isEmpty &&
              (algorithm == .sha256 || algorithm == .hash256 || (name == "sha-event" && algorithm == .hash160)) then
            (true, VM.Event.hash site algorithm input (output.set! 0 (output[0]! ^^^ 1)))
          else (false, e)
        | _ => (false, e)
      let mut events := #[]
      for e in row.events do
        let (altered, e') := if name == "sha-event" then mutate changed e else (false, e)
        if altered then changed := true
        events := events.push e'
      let mut signing := #[]
      for e in row.signing do
        let (altered, e') := if name == "sha-signing" then mutate changed e else (false, e)
        if altered then changed := true
        signing := signing.push e'
      inputs := inputs.push {row with events := events.toList, signing := signing.toList}
    result := result.push {r with scriptExecution := some {t with inputs := inputs.toList}}
  unless changed do throw (IO.userError "SHA challenge did not reach a hash")
  return result.toList

def traceJson (receipts : List Receipt) : Json := .arr <| (receipts.filterMap fun r =>
  r.scriptExecution.map fun t => Json.mkObj [
    ("job", ((Protocol.encodeJobs [t.job]).getArrVal? 0).toOption.getD .null),
    ("version", toJson t.version), ("branch", toJson t.branch),
    ("inputs", .arr <| t.inputs.toArray.map fun row => Json.mkObj <|
      [("inputIndex", toJson row.index), ("events", .arr (row.events.toArray.map ScriptBackend.eventJson))] ++
      if t.version ≤ 2 then [("sha256d", .arr (row.signing.toArray.map ScriptBackend.eventJson))] else [])]).toArray

end Zcash.Runtime.Historical.ScriptTrace
