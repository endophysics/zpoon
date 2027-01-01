-- Explicit opt-in to the concrete Action decision; not part of `import Zcash`.
import Zcash.Validator.Historical.Types
import Zcash.Runtime.Historical.TypedSelection
import Zcash.Validation.Historical.Ironwood.LocalDecision
import Std.Sync.Mutex

namespace Zcash.Validator.Historical

open Zcash.Runtime Zcash.Runtime.Historical Zcash.Chain.Historical
open Zcash.Validation.Historical.Ironwood
open Zcash.Primitives.Historical (Job Receipt)
open BranchProbe.WorkerPublication (AttemptContext)

structure Config where
  profile : Zcash.Network.Historical.Profile
  execution : Execution
  limits : Limits := ⟨.missing, 0, none⟩
  /-- Receives bounded stream frames under the handle lock. Do not reenter it. -/
  sink : Option (String → IO Unit) := none

/-- Decode the deployment document, not a worker initialization message.
The fingerprint covers the complete original byte sequence, including metadata. -/
private def profileDocument (bytes : ByteArray) : Except String Zcash.Network.Historical.Profile := do
  let some text := String.fromUTF8? bytes | throw "profile encoding"
  let doc ← Lean.Json.parse text
  let fields ← doc.getObj?
  unless fields.size == 6 do throw "unexpected or missing profile field"
  unless (← doc.getObjValAs? Nat "schemaVersion") == 2 do throw "unsupported historical profile schema"
  let profileId ← doc.getObjValAs? String "profileId"
  let network ← doc.getObjVal? "network"
  let zebraCompatible ← network.getObjValAs? Bool "zebraCompatible"
  let consensus ← Protocol.decodeConsensus (← doc.getObjVal? "consensus")
  let _ ← (← doc.getObjVal? "parameters").getArr?
  let _ ← (← doc.getObjVal? "sources").getArr?
  let profileSha256 := Protocol.hexOfBytes (Zcash.Primitives.Sha256.hash bytes).val
  return {profileId, profileSha256, consensus, zebraCompatible}

def Config.ofProfile (bytes : ByteArray) (execution : Execution) : Except Error Config := do
  let profile ← (profileDocument bytes).mapError (Error.malformed .transport)
  return {profile, execution}

structure Retained where private mk ::
  private key : IO.Ref Unit
  private ordinal : Nat
  private child : Zcash.Validation.Historical.State
  private original : Option Input
  private parentOrdinal : Option Nat

def Retained.rank (x : Retained) : Nat := x.ordinal

def Retained.state (x : Retained) : Zcash.Validation.Historical.State := x.child

def Retained.source (x : Retained) : Option Input := x.original

def Retained.parent (x : Retained) : Option Nat := x.parentOrdinal

structure Submission where private mk ::
  private key : IO.Ref Unit
  private generation : Nat
  private revision : Nat
  private ordinal : Nat
  private parentOrdinal : Nat
  private original : Input

def Submission.rank (x : Submission) : Nat := x.ordinal

def Submission.parent (x : Submission) : Nat := x.parentOrdinal

def Submission.source (x : Submission) : Input := x.original

structure Ticket where private mk ::
  private key : IO.Ref Unit
  private nomination : Nat
  private generation : Nat
  private revision : Nat
  private ordinal : Nat
  private cutHeight : Nat
  private suffixLength : Nat

def Ticket.rank (x : Ticket) : Nat := x.ordinal

def Ticket.commonHeight (x : Ticket) : Nat := x.cutHeight

def Ticket.required (x : Ticket) : Nat := x.suffixLength

private structure Live where
  provider : BranchProbe.Providers
  actor : BranchProbe.Actor
  rank : Nat := 0
  invocation : Nat := 1
  nomination : Nat := 0
  sink : Option (String → IO Unit)
  last : Option Delivered := none

structure Handle where private mk ::
  private key : IO.Ref Unit
  private cell : Std.Mutex (Option Live)

/-- Owns the whole checked session, not a deserializable state assertion. -/
structure CheckedCut where private mk ::
  private cell : Std.Mutex (Option Live)

private def newHandle (live : Live) : IO Handle :=
  return ⟨← IO.mkRef (), ← Std.Mutex.new (some live)⟩

private def withLive (h : Handle)
    (act : Live → SelectionProbe.Session → IO (Live × Except Error α)) : IO (Except Error α) :=
  h.cell.atomically do
    let some live ← get | return .error .closed
    let some run := live.actor.selection | return .error (.operational .incomplete "missing selection")
    let (after, result) ← act live run
    set (some after)
    return result

def openGenesis (cfg : Config) (raw : ByteArray) : IO (Except Error Handle) := do
  if raw.size > Zcash.Types.maxBlockBytes then return .error (.malformed .caller "genesis bytes")
  match ← (BranchProbe.startLocal LocalDecision.check cfg.execution cfg.profile raw).toBaseIO with
  | .error e => return .error (.operational .io e.toString)
  | .ok (.error (.genesis (.projection (.wire e)))) => return .error (blockWireError e)
  | .ok (.error (.genesis e)) => return .error (.genesis e)
  | .ok (.error e) => return .error (.unsupported .deployment e.message)
  | .ok (.ok (p, c)) =>
    let actor : BranchProbe.Actor := {controller := c, selection := some ⟨Selection.start c cfg.limits, none⟩}
    return .ok (← newHandle {provider := p, actor, sink := cfg.sink})

/-- Transfers ownership. Every old capability, including an unpublished
nomination, is invalid on the resumed handle. -/
def checkpoint (h : Handle) : IO (Except Error CheckedCut) := h.cell.atomically do
  let some live ← get | return .error .closed
  let actor := {live.actor with selection := live.actor.selection.map fun s => {s with saved := none}}
  let cut ← Std.Mutex.new (some {live with actor})
  set (none : Option Live)
  return .ok ⟨cut⟩

def openCut (cut : CheckedCut) : IO (Except Error Handle) := cut.cell.atomically do
  let some live ← get | return .error .closed
  let h ← newHandle live
  set (none : Option Live)
  return .ok h

private def dispose (cell : Std.Mutex (Option Live)) : IO (Except Error Unit) := cell.atomically do
  let some live ← get | return .ok ()
  set (none : Option Live)
  let p := live.provider
  try
    try
      try p.note.stop finally p.sapling.stop
    finally p.history.stop
    return .ok ()
  catch e => return .error (.operational .io e.toString)

def close (h : Handle) : IO (Except Error Unit) := dispose h.cell

def CheckedCut.close (cut : CheckedCut) : IO (Except Error Unit) := dispose cut.cell

private def observation (live : Live) (book : Selection.Book) : Observation :=
  let incomplete := live.actor.incomplete.map fun d =>
    Delivered.mk d.outcome.invocation d.outcome.operation d.generation d.outcome.committed
      d.outcome.progress .incomplete
  ⟨book.current.active.state, live.rank, book.current.generation, book.revision, live.last, incomplete⟩

def observe (h : Handle) : IO (Except Error Observation) :=
  withLive h fun live run => pure (live, .ok (observation live run.book))

private def atRank (h : Handle) (s : Selection.Book) (rank : Nat) : Except Error Retained := do
  let some tip := Selection.findTip s rank | throw (.selection .unknownParent)
  return ⟨h.key, rank, tip.path.state, tip.path.records.head?.map (·.source),
    (s.notices.lookup rank).map (·.parent)⟩

def current (h : Handle) : IO (Except Error Retained) :=
  withLive h fun live run =>
    let path := run.book.current.active
    pure (live, .ok ⟨h.key, live.rank, path.state, path.records.head?.map (·.source),
      (run.book.notices.lookup live.rank).map (·.parent)⟩)

def retained (h : Handle) (rank : Nat) : IO (Except Error Retained) :=
  withLive h fun live run => pure (live, atRank h run.book rank)

private def deliverySnapshot (s : Zcash.Validation.Historical.State) : IO Report.Document :=
  pure (Report.object [("height", Report.value s.height), ("tip", Report.value s.tip.displayHex)])

private def deliverSelection (live : Live) (context : AttemptContext) (spool : Report.Attempts)
    (step : SelectionProbe.Transition) (saved : Bool) (installed : BranchProbe.SelectedInstall) :
    IO (BranchProbe.Actor × Delivery) :=
  match live.sink with
  | none => pure ((live.actor.afterSelection step installed).installed
      (BranchProbe.selectionOutcome context step installed), Outcome.Delivery.notRequested)
  | some sink => do
    let ref ← IO.mkRef live.actor
    BranchProbe.presentSelected sink deliverySnapshot ref live.actor context spool 0 false (step,saved)
    let chosen ← ref.get
    pure (chosen, if chosen.last.any (·.complete) then .complete else .incomplete)

private def perform (live : Live) (run : SelectionProbe.Session) (command : SelectionProbe.Command)
    (result : Live → SelectionProbe.Session → SelectionProbe.Transition → Bool → Delivery → Except Error α) :
    IO (Live × Except Error α) := Report.withAttempts (optionalBytes := 0) fun spool => do
  let actor := live.actor
  let p := live.provider
  let failed ← IO.mkRef false
  let owner := [actor.controller.generation, run.book.revision]
  let context : AttemptContext := ⟨live.invocation, owner, some command.name,
    BranchProbe.modeSeries p, ← IO.mkRef none⟩
  let (step,saved) ← BranchProbe.TypedSelection.runSealed p context spool failed run command
  let installed := BranchProbe.selectedInstall actor.controller actor.selection step saved
  let (actor', delivery) ← deliverSelection live context spool step saved installed
  let rank := if installed.committed then step.rank.getD live.rank else live.rank
  let last : Delivered := ⟨live.invocation, context.operation, actor'.controller.generation,
    installed.committed, step.progress, delivery⟩
  let nomination := match command with | .plan => live.invocation | _ => live.nomination
  let next := {live with actor := actor', rank, nomination, invocation := live.invocation + 1, last := some last}
  let some selected := actor'.selection | return (next, .error (.operational .incomplete "missing installed selection"))
  return (next, result next selected step saved delivery)

private def checked (live : Live) (run : SelectionProbe.Session) (command : SelectionProbe.Command)
    (result : SelectionProbe.Session → SelectionProbe.Transition → Except Error α) :=
  perform live run command fun _ selected step saved _ =>
    if saved then result selected step else .error (.operational .spool "mandatory spool")

private def configureResult (_ : SelectionProbe.Session) (_ : SelectionProbe.Transition) : Except Error Unit := .ok ()

def configure (h : Handle) (limits : Limits) : IO (Except Error Unit) :=
  withLive h fun live run => checked live run (.configure limits) configureResult

private def receiveResult (h : Handle) (parent : Retained) (source : Input)
    (next : SelectionProbe.Session) (step : SelectionProbe.Transition) : Except Error Submission := do
  let some rank := step.rank | throw (refusal step.status step.failure)
  return ⟨h.key, next.book.current.generation, next.book.revision, rank, parent.rank, source⟩

def receive (h : Handle) (parent : Retained) (source : Input) : IO (Except Error Submission) :=
  withLive h fun live run => do
    unless ← h.key.ptrEq parent.key do return (live, .error .stale)
    if source.raw.size > Zcash.Types.maxBlockBytes then return (live, .error (.malformed .caller "block bytes"))
    if source.receivedAt ≥ 2^64 then return (live, .error (.malformed .caller "receipt time"))
    checked live run (.receive ⟨parent.rank, source⟩ wireRefusal) (receiveResult h parent source)

private def owns (h : Handle) (s : Selection.Book) (x : Submission) : IO Bool :=
  return x.generation == s.current.generation && x.revision == s.revision && (← h.key.ptrEq x.key)

/-- Only hybrid clients need the in-order residual PHGR requests. This is
not a resumable authorization: validation repeats preparation. -/
def residual (h : Handle) (x : Submission) : IO (Except Error (List Job)) :=
  withLive h fun live run => do
    unless ← owns h run.book x do return (live, .error .stale)
    let .ok (c, _) := Selection.checkedAt run.book x.rank ⟨x.source, []⟩
      | return (live, .error .stale)
    let p := live.provider
    unless p.config.any (fun m => match m with | .hybrid _ => true | _ => false) do
      return (live, .ok [])
    match ← BranchProbe.prepare p c x.source with
    | .error e => return (live, .error (branchError e))
    | .ok plan => return (live, .ok (p.wireJobs plan.jobs))

private def checkResult (h : Handle) (x : Submission) (budget : Nat)
    (selected : SelectionProbe.Session) (step : SelectionProbe.Transition) : Except Error Retained := do
  match step.failure with
  | some .attemptBudget => throw (.quota ⟨.checkerBudget, some 1, some budget, some 0⟩)
  | _ =>
    unless step.status == .checked do throw (refusal step.status step.failure)
    atRank h selected.book x.rank

private def checkInput (h : Handle) (x : Submission) (receipts : List Receipt) (budget : Nat) :
    IO (Except Error Retained) := withLive h fun live run => do
  unless ← owns h run.book x do return (live, .error .stale)
  if !receipts.isEmpty then
    let some (.hybrid _) := live.provider.config | return (live, .error (.unsupported .mode "external receipts"))
    unless receipts.all (·.job.kind == .phgr) do return (live, .error (.unsupported .mode "non-PHGR receipt"))
  checked live run (.check x.rank ⟨x.source, receipts⟩ (some budget)) (checkResult h x budget)

def validate (h : Handle) (x : Submission) (budget : Nat := 1) : IO (Except Error Retained) :=
  checkInput h x [] budget

def validateHybrid (h : Handle) (x : Submission) (receipts : List Receipt) (budget : Nat := 1) :
    IO (Except Error Retained) := checkInput h x receipts budget

def nominate (h : Handle) : IO (Except Error Ticket) :=
  withLive h fun live run => checked live run .plan fun selected step => do
    let some key := selected.saved | throw (refusal step.status)
    return ⟨h.key, live.invocation, key.generation, key.revision, key.rank, key.ancestor,
      SelectionProbe.publishAllowance selected.book key none⟩

private def publicationResult (command : SelectionProbe.Command) (next : Live)
    (selected : SelectionProbe.Session) (step : SelectionProbe.Transition) (saved : Bool)
    (delivery : Delivery) : Publication :=
  let error : Option Error := if !saved then some (.operational .spool "mandatory spool")
    else match command, step.status, step.failure with
    | .publish .., .published, none | .rewind _, .checked, none => none
    | .publish key budget, _, some .attemptBudget =>
      let required := SelectionProbe.publishAllowance selected.book key none
      some (.quota ⟨.replacementBudget, some required, some (budget.getD required), some step.progress⟩)
    | _, status, cause => some (refusal status cause)
  ⟨saved && step.committed, error, step.progress, observation next selected.book, delivery⟩

private def publish (live : Live) (run : SelectionProbe.Session) (command : SelectionProbe.Command) :
    IO (Live × Except Error Publication) :=
  perform live run command fun next selected step saved delivery =>
    .ok (publicationResult command next selected step saved delivery)

/-- The selected public observation does not conflate commitment and delivery. -/
private theorem publicationResult_coordinates (command next selected step saved delivery) :
    let result := publicationResult command next selected step saved delivery
    result.committed = (saved && step.committed) ∧ result.delivery = delivery ∧
      result.progress = step.progress ∧ result.installed = observation next selected.book :=
  ⟨rfl, rfl, rfl, rfl⟩

def install (h : Handle) (ticket : Ticket) (budget : Option Nat := none) : IO (Except Error Publication) :=
  withLive h fun live run => do
    let some key := run.saved | return (live, .error .stale)
    unless (← h.key.ptrEq ticket.key) && ticket.nomination == live.nomination &&
        ticket.generation == key.generation &&
        ticket.revision == key.revision && ticket.rank == key.rank &&
        key.generation == run.book.current.generation && key.revision == run.book.revision do
      return (live, .error .stale)
    publish live run (.publish key budget)

def rewind (h : Handle) (target : Retained) : IO (Except Error Publication) :=
  withLive h fun live run => do
    unless ← h.key.ptrEq target.key do return (live, .error .stale)
    publish live run (.rewind target.rank)

end Zcash.Validator.Historical
