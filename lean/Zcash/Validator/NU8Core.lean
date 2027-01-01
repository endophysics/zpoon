module

public import Zcash.Experimental.NU8.Selection.Path
public import Zcash.Runtime.Historical.ExecutionConfig
public import Zcash.Validation.Historical.LocalHeader
public import Zcash.Runtime.NU8Selection
public import Zcash.Validator.Historical.Cause
import all Zcash.Runtime.NU8Prefix
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8BatchOwner
import Std.Sync.Mutex

public section
namespace Zcash.Validator.NU8Core

open Zcash.Chain.Historical
open Zcash.Runtime Zcash.Runtime.Historical
open Zcash.Experimental.NU8
open Zcash.Chain.Historical.Selection (Limits Status)
open Zcash.Validation.Historical

/-- Dedicated full-local or PHGR-hybrid execution. Neither falls back to
native signatures or changes the historical signature authority. -/
abbrev Execution := ExecutionConfig

inductive Authorization where
  | individual | strictAudit | conditional
  deriving DecidableEq, Repr

structure BatchBudget where
  attempts : Nat
  width : Nat
  groupQuota : Nat

structure Config where
  /-- Original profile bytes, bound to the deployment fingerprint. -/
  profile : ByteArray
  execution : Execution
  limits : Limits := ⟨.missing, 0, none⟩
  authorization : Authorization := .individual
  /-- Optional lifetime budget, not credit per command or block. -/
  batch : Option BatchBudget := none
  /-- The existing pinned overlay for the otherwise unscheduled H600 fixture. -/
  legacyH600 : Bool := false

inductive Rejection where
  | modern (rule : Acceptance.Rule)
  | historical (cause : Branch.Failure)

def Rejection.code : Rejection → String
  | .modern rule => rule.code
  | .historical cause => Historical.branchRuleCode cause

def Rejection.occurrence : Rejection → Option Nat
  | .modern rule => rule.occurrence
  | .historical cause => (Historical.branchSite cause).txIndex

def Rejection.site : Rejection → Option Nat
  | .modern rule => rule.site
  | .historical cause => (Historical.branchSite cause).itemIndex

inductive WireFailure where
  | modern (cause : Acceptance.WireFailure)
  | historical (cause : Zcash.Block.Supported.Error)

inductive Error where
  | malformed (provenance : Outcome.Representation) (reason : String)
  | wire (cause : WireFailure)
  | receivedAtOutOfRange
  | genesis (error : LocalHeader.Error)
  | unsupported (kind : Outcome.Unsupported) (reason : String)
  | deferred (kind : Outcome.Deferred)
  | quota (cause : Outcome.Quota)
  | rejected (cause : Rejection)
  | operational (kind : Outcome.Operational) (reason : String)
  | selection (cause : Outcome.Context)
  | stale | closed

def Error.category : Error → Outcome.Category
  | .malformed .. | .wire _ | .receivedAtOutOfRange => .malformed
  | .genesis e => (Historical.Error.genesis e).category
  | .unsupported .. => .unsupported
  | .deferred _ => .deferred
  | .quota _ => .quota
  | .rejected _ => .rejected
  | .operational .. => .operational
  | .selection _ => .context
  | .stale | .closed => .ownership

def Error.provenance : Error → Option Outcome.Representation
  | .malformed provenance _ => some provenance
  | .wire _ => some .wire
  | .receivedAtOutOfRange => some .caller
  | _ => none

def Error.code : Error → String
  | .malformed provenance _ => provenance.code
  | .wire _ => Outcome.Representation.wire.code
  | .receivedAtOutOfRange => "received-at-out-of-range"
  | .genesis _ => "genesis"
  | .unsupported kind _ => kind.code
  | .deferred kind => kind.code
  | .quota cause => cause.resource.code
  | .rejected cause => cause.code
  | .operational kind _ => kind.code
  | .selection cause => cause.code
  | .stale => Outcome.Ownership.stale.code
  | .closed => Outcome.Ownership.closed.code

@[expose] def Error.rejection : Error → Option Rejection
  | .rejected cause => some cause
  | _ => none

structure Accounting where
  authorization : Authorization
  issued : Nat
  cap : Nat
  pending : Nat
  deriving Repr

abbrev Phase := Acceptance.RetainedCore.Phase

structure Observation where private mk ::
  state : Phase
  rank : Nat
  generation : Nat
  accounting : Accounting
  private recent : List Acceptance.RetainedCore.Edge

/-- A later individual or audit check does not change the assurance of the
ancestors still retained in the installed path. -/
def Observation.conditionalAncestry (o : Observation) : Bool :=
  o.recent.any fun e => !e.checked.assurance.batch.isEmpty

structure Retained where private mk ::
  private key : IO.Ref Unit
  private ordinal : Nat
  private phase : Phase
  private original : Option Branch.Input
  private parentOrdinal : Option Nat

def Retained.rank (t : Retained) : Nat := t.ordinal

def Retained.state (t : Retained) : Phase := t.phase

def Retained.source (t : Retained) : Option Branch.Input := t.original

def Retained.parent (t : Retained) : Option Nat := t.parentOrdinal

structure Submission where private mk ::
  private key : IO.Ref Unit
  private owner : Selection.Owner
  private ordinal : Nat
  private original : Branch.Input
  private parentOrdinal : Nat

def Submission.rank (s : Submission) : Nat := s.ordinal

def Submission.source (s : Submission) : Branch.Input := s.original

def Submission.parent (s : Submission) : Nat := s.parentOrdinal

structure Ticket where private mk ::
  private nonce : IO.Ref Unit
  private ordinal : Nat
  private cutHeight : Nat
  private slots : Nat

def Ticket.rank (t : Ticket) : Nat := t.ordinal

def Ticket.commonHeight (t : Ticket) : Nat := t.cutHeight

def Ticket.required (t : Ticket) : Nat := t.slots

inductive Delivery where
  | notRequested | complete | incomplete (reason : IO.Error)

def Delivery.status : Delivery → Outcome.Delivery
  | .notRequested => .notRequested
  | .complete => .complete
  | .incomplete _ => .incomplete

/-- The selected state and charges are available even after a refused
private suffix or an incomplete delivery. -/
structure Publication where private mk ::
  committed : Bool
  refusal : Option Error
  progress : Nat
  installed : Observation
  delivery : Delivery := .notRequested

/-- Internal state passed through the locked operational turns. Only an
opaque handle can install a turn in its cell. -/
structure Live where private mk ::
  old : BranchProbe.Providers
  modern : NU8Acceptance.Providers
  monitor : NoteTree.Supervision
  session : NU8Selection.Session
  nomination : Option (IO.Ref Unit) := none

private def Live.forgetNomination (live : Live) : Live :=
  {live with session.saved := none, nomination := none}

private def Live.liveTicket (live : Live) (ticket : Ticket) :
    IO (Option Zcash.Experimental.NU8.Selection.Ticket) := do
  let some nonce := live.nomination | return none
  unless ← (BaseIO.toEIO (nonce.ptrEq ticket.nonce) : IO _) do return none
  let some saved := live.session.saved | return none
  if saved.owner = Selection.owner live.session.book then return some saved else return none

structure Handle (_check : NU8Acceptance.ActionCheck) where private mk ::
  private key : IO.Ref Unit
  private cell : Std.Mutex (Option Live)

/-- A movable checked cut. It owns the retained path, configuration and the
same authorization owner; it cannot be consumed twice. -/
structure CheckedCut (_check : NU8Acceptance.ActionCheck) where private mk ::
  private cell : Std.Mutex (Option Live)

private def newHandle (check : NU8Acceptance.ActionCheck) (live : Live) : IO (Handle check) :=
  return ⟨← IO.mkRef (), ← Std.Mutex.new (some live)⟩

private def withLive (h : Handle check) (act : Live → IO (Live × Except Error α)) : IO (Except Error α) :=
  h.cell.atomically fun (cell : IO.Ref (Option Live)) => do
    let some live ← (BaseIO.toEIO cell.get : IO _) | return .error .closed
    let (after, result) ← act live
    BaseIO.toEIO (cell.set (some after))
    return result

private def readLive (h : Handle check) (act : Live → IO (Except Error α)) : IO (Except Error α) :=
  h.cell.atomically do
    let some live ← get | return .error .closed
    act live

private def Authorization.mode : Authorization → Option Parallel.SpendBatch.Mode
  | .individual => none
  | .strictAudit => some .strict
  | .conditional => some .conditional

private def authorizationOf : Option Parallel.SpendBatch.Mode → Authorization
  | none => .individual
  | some .strict => .strictAudit
  | some .conditional => .conditional

private def Config.batchOptions (c : Config) : Except Error (Option NU8BatchOwner.Options) := do
  let some q := c.batch |
    if c.authorization = .individual then return none else throw (.unsupported .mode "missing batch budget")
  unless q.attempts ≤ 1024 do throw (.quota ⟨.spendAuthLifetime, some q.attempts, some 1024, none⟩)
  if width : 0 < q.width ∧ q.width ≤ 16 then
    if quota : q.groupQuota ≤ 16 then
      return some ⟨q.attempts, ⟨q.width, width⟩, ⟨q.groupQuota, quota⟩,
        c.authorization.mode.getD .strict⟩
    else throw (.quota ⟨.checkerBudget, some q.groupQuota, some 16, none⟩)
  else if q.width = 0 then throw (.malformed .caller "batch width must be positive")
  else throw (.quota ⟨.checkerBudget, some q.width, some 16, none⟩)

private def Live.stop (live : Live) : IO Unit := do
  try
    if let some owner := live.session.batch then NU8BatchOwner.setMode owner none
  finally
    try NU8Acceptance.close live.modern finally NU8Prefix.stopReplay live.old (some live.monitor)

private def openCheckedGenesis (c : Config) (raw : ByteArray) : Except Error
    (NU8Prefix.LocalReplayOpening c.execution) := do
  unless raw.size ≤ Zcash.Types.maxBlockBytes do throw (.malformed .caller "genesis bytes")
  let admission ← (NU8Prefix.admitReplayTyped c.profile c.legacyH600 (some 0)).mapError fun reason =>
    match reason with
    | .malformed detail => .malformed .transport detail
    | .deployment .parameters => .malformed .caller "deployment parameters"
    | .deployment cause => .unsupported .deployment cause.code
  let checked ← (NU8Prefix.checkLocalReplay c.execution admission).mapError
    (.unsupported .deployment ∘ NU8Prefix.LocalStartupError.message)
  let initial ← (NU8Prefix.localGenesis admission raw).mapError .genesis
  unless initial.profile = admission.deployment do throw (.selection .wrongContext)
  return ⟨admission, checked.down, initial⟩

private def cleanupOnError (cleanup : IO Unit) (act : IO α) : IO α := do
  match ← act.toBaseIO with
  | .ok result => return result
  | .error e =>
    cleanup
    throw e

private def openSelected (check : NU8Acceptance.ActionCheck)
    (c : Config) (opening : NU8Prefix.LocalReplayOpening c.execution)
    (budget : Option NU8BatchOwner.Options) : IO (Except Error (Handle check)) := do
  let start : IO (Handle check) := do
    -- These paths are used only by positional/native startup. The selected
    -- startup below works from the already admitted original bytes.
    let startup : ExecutionConfig.Startup := ⟨c.execution, "", ""⟩
    let options := NU8Acceptance.localWorkerOptions startup check none 0 budget c.legacyH600
    let paths := NU8Acceptance.localWorkerPaths startup ""
    let monitor : NoteTree.Supervision := {broken := ← IO.mkRef false}
    let setup ← NU8Acceptance.prepareSelectedReplay options.authorization opening (some monitor)
    cleanupOnError (NU8Prefix.stopReplay setup.providers (some monitor)) do
      let session := (← IO.getRandomBytes 8).toUInt64LE!.toNat
      let batch ← budget.mapM (NU8BatchOwner.create session)
      if let some h := batch then NU8BatchOwner.setMode h c.authorization.mode
      let book := Selection.start ⟨⟨setup.initial, []⟩, 0⟩ session c.limits
      let modern ← NU8Selection.setupSelectionProviders options paths setup.providers monitor batch
      cleanupOnError (NU8Acceptance.close modern)
        (newHandle check {old := setup.providers, modern, monitor, session := {book, batch}})
  return (← start.toBaseIO).mapError (.operational .io ∘ IO.Error.toString)

/-- Core opening indexed by the Action checker. The explicit `NU8` entry
point fixes this index to the selected formal verifier. The other keys are
the authenticated keys selected by the dedicated worker. -/
def openGenesis (check : NU8Acceptance.ActionCheck) (c : Config) (raw : ByteArray) :
    IO (Except Error (Handle check)) :=
  match (do let budget ← c.batchOptions; return (← openCheckedGenesis c raw, budget)) with
  | .error e => pure (.error e)
  | .ok (opening, budget) => openSelected check c opening budget

/-- Consume the old handle, keeping the installed path and all charges. -/
def checkpoint (h : Handle check) : IO (Except Error (CheckedCut check)) := h.cell.atomically do
  let some live ← get | return .error .closed
  let cell ← Std.Mutex.new (some live.forgetNomination)
  set (none : Option Live)
  return .ok ⟨cell⟩

/-- Reopen a checked cut once. No parameters, clock, authorization mode,
or lifetime credit can be substituted in this handoff. -/
def openCut (cut : CheckedCut check) : IO (Except Error (Handle check)) := cut.cell.atomically do
  let some live ← get | return .error .stale
  let h ← newHandle check live
  set (none : Option Live)
  return .ok h

/-- A cut can also be explicitly disposed without reopening it. -/
def CheckedCut.close (cut : CheckedCut check) : IO (Except Error Unit) := do
  let live ← cut.cell.atomically do
    let live ← get
    set (none : Option Live)
    return live
  let some live := live | return .error .stale
  try live.stop; return .ok () catch e => return .error (.operational .io e.toString)

private def accounting (batch : Option NU8BatchOwner.Handle) : IO Accounting := do
  let some h := batch | return ⟨.individual, 0, 0, 0⟩
  h.state.atomically do
    let s ← get
    let issued := s.owner.issued.size
    return ⟨authorizationOf s.mode, issued, h.cap, issued - s.rows.size⟩

def snapshot (session : NU8Selection.Session) : IO Observation := do
  let path := session.book.current.active
  return ⟨path.image.phase, (path.frames.head?.map (·.request.rank)).getD 0,
    session.book.current.generation, ← accounting session.batch, path.image.recent⟩

def observe (h : Handle check) : IO (Except Error Observation) :=
  readLive h fun live => return .ok (← snapshot live.session)

private def atRank (key : IO.Ref Unit) (book : Zcash.Experimental.NU8.Selection.Book)
    (tip : Zcash.Experimental.NU8.Selection.Tip) : Retained :=
  let frame := tip.path.frames.head?
  let parent := frame.bind fun f => (book.journal.notices.lookup f.request.rank).map (·.parent)
  ⟨key, tip.rank, tip.path.image.phase, frame.map (·.request.block.source), parent⟩

/-- The currently published occurrence, not a nomination or an unseen
network branch. -/
def current (h : Handle check) : IO (Except Error Retained) := readLive h fun live => do
  let book := live.session.book
  let path := book.current.active
  let rank := (path.frames.head?.map (·.request.rank)).getD 0
  return .ok (atRank h.key book ⟨rank, path⟩)

/-- Obtain a capability for an already checked occurrence in this handle,
including checked ancestors and side tips after reopening a cut. -/
def retained (h : Handle check) (rank : Nat) : IO (Except Error Retained) := readLive h fun live => do
  let book := live.session.book
  let some tip := Selection.findTip book rank | return .error (.selection .unknownParent)
  return .ok (atRank h.key book tip)

def ofHistoricalError : Historical.Error → Error
  | .malformed provenance detail => .malformed provenance detail
  | .wire cause => .wire (.historical cause)
  | .genesis cause => .genesis cause
  | .unsupported kind detail => .unsupported kind detail
  | .deferred kind => .deferred kind
  | .quota cause => .quota cause
  | .rejected cause => .rejected (.historical cause)
  | .operational kind detail => .operational kind detail
  | .selection kind => .selection kind
  | .stale => .stale
  | .closed => .closed

def statusError (status : Status) : Error := ofHistoricalError (Historical.statusError status)

@[simp] theorem ofHistoricalError_category (e : Historical.Error) :
    (ofHistoricalError e).category = e.category := by cases e <;> rfl

@[simp] theorem statusError_noRejection (status : Status) :
    (statusError status).rejection = none := by cases status <;> rfl

private def receiveAt (h : Handle check) (key : IO.Ref Unit) (parent : Nat) (source : Branch.Input) :
    IO (Except Error Submission) := withLive h fun live => do
  unless ← h.key.ptrEq key do return (live, .error .stale)
  if source.receivedAt ≥ 2^64 then return (live, .error .receivedAtOutOfRange)
  if source.raw.isEmpty || source.raw.size > 2100000 then
    return (live, .error (.malformed .wire "block representation"))
  match Selection.receive live.session.book ⟨parent, source⟩ with
  | .error e => return (live, .error (statusError e))
  | .ok (book, rank) =>
    return ({live with session.book := book}, .ok ⟨h.key, Selection.owner book, rank, source, parent⟩)

/-- Receive exact original bytes for an already checked parent. Repeating
reception of the same original refreshes the submission after an owner
change without replacing the first observation. -/
def receive (h : Handle check) (parent : Retained) (source : Branch.Input) : IO (Except Error Submission) :=
  receiveAt h parent.key parent.rank source

/-- Reception also accepts a known, not yet checked parent. Validation
still waits for that exact parent's checked occurrence. -/
def receiveAfter (h : Handle check) (parent : Submission) (source : Branch.Input) :
    IO (Except Error Submission) :=
  receiveAt h parent.key parent.rank source

/-- Request another check of the same occurrence with current clock evidence.
The selector still checks the clock against the immutable first reception. -/
def refresh (h : Handle check) (x : Submission) (receivedAt : Nat) : IO (Except Error Submission) :=
  receiveAt h x.key x.parent {x.source with receivedAt}

@[expose] def modernError : Acceptance.Failure → Error
  | .stale _ => .stale
  | .unsupported why => .unsupported .deployment why
  | .deployment cause => .unsupported .deployment cause.code
  | .unsupportedCause kind why => .unsupported kind why
  | .timeDeferred => .deferred .time
  | .malformed cause => .wire (.modern cause)
  | .rejected rule => .rejected (.modern rule)
  | .context reason => .selection reason
  | .quota cause => .quota cause
  | .operational why => .operational .incomplete why
  | .operation kind why => .operational kind why
  | .provider why => .operational .provider why

def historicalError (e : Branch.Failure) : Error := ofHistoricalError (Historical.branchError e)

@[simp] theorem modernError_category (failure : Acceptance.Failure) :
    (modernError failure).category = failure.category := by cases failure <;> rfl

@[simp] theorem modernError_rejection (rule : Acceptance.Rule) :
    (modernError (.rejected rule)).rejection = some (.modern rule) := rfl

@[simp] theorem modernError_quota (quota : Outcome.Quota) :
    modernError (.quota quota) = .quota quota := rfl

theorem historicalError_rejection {e cause : Branch.Failure}
    (kept : historicalError e = .rejected (.historical cause)) :
    cause = e ∧ Historical.branchSite cause = Historical.branchSite e := by
  unfold historicalError at kept
  cases h : Historical.branchError e <;> simp only [h, ofHistoricalError, reduceCtorEq] at kept
  rename_i checked
  cases kept
  exact Historical.rejected_site h

private def Live.hybrid (live : Live) : Bool :=
  match live.old.execution with | some (.hybrid _) => true | _ => false

private def routeError : Selection.Refusal → Error
  | .historical e => historicalError e
  | .modern e => modernError e
  | .context => .selection .wrongContext

/-- Request the exact residual historical PHGR jobs for a live hybrid
submission. These jobs are bound to its original bytes and checked parent.
This does not validate or publish an edge or spend an authorization charge. -/
def phgrJobs (h : Handle check) (x : Submission) :
    IO (Except Error (List Zcash.Primitives.Historical.Job)) := readLive h fun live => do
  unless ← h.key.ptrEq x.key do return .error .stale
  unless live.hybrid do return .error (.unsupported .mode "PHGR receipt route not selected")
  let book := live.session.book
  match Selection.checkedAt book x.owner ⟨x.rank, ⟨x.source, []⟩⟩ with
  | .error status => return .error (statusError status)
  | .ok parent =>
    match Selection.route parent.path.image with
    | .error e => return .error (routeError e)
    | .ok .activation | .ok .modern => return .ok []
    | .ok .historical =>
      let c := Selection.historicalParent (Selection.parentAt book parent)
      match ← BranchProbe.prepare live.old c x.source (some (NU8Acceptance.historicalAction check)) with
      | .error e => return .error (historicalError e)
      | .ok pending => return .ok (live.old.wireJobs pending.jobs)

private def selectedValidators (check : NU8Acceptance.ActionCheck) (live : Live)
    (attempts : Report.Attempts) (budget : Nat) : Selection.Validators IO :=
  NU8Selection.observedValidators live.old live.modern (some check) attempts id
    (fun _ => none) none (live.session.book.current.generation + budget)

private def noteFailure (reason : IO.Ref (Option Error)) (classify : ε → Error)
    (act : IO (Except ε α)) : IO (Except ε α) := do
  let result ← act
  if let .error e := result then reason.set (some (classify e))
  return result

/-- Refusal metadata doesn't replace any returned authorization or alter the
recorded validator's result. The reached failing call is the only writer. -/
private def observeFailures (v : Selection.Validators IO) (reason : IO.Ref (Option Error))
    (limit : Nat) : Selection.Validators IO :=
  { historical := fun session c x =>
      noteFailure reason (fun e => match e with
        | .attemptBudget => modernError (Acceptance.attemptQuota c.generation limit)
        | e => historicalError e)
        (v.historical session c x)
    modern := fun session q => noteFailure reason modernError (v.modern session q) }

def recordedError (reason : IO.Ref (Option Error)) (status : Status) : IO (Option Error) :=
  if status == .checked || status == .published then pure none else do
    pure (some ((← reason.get).getD (statusError status)))

def withRecords (act : Report.Attempts → IO.Ref (Option Error) → IO α) : IO α :=
  Report.withAttempts fun attempts => do
    act attempts (← IO.mkRef none)

private def runRecorded (check : NU8Acceptance.ActionCheck) (live : Live) (budget : Nat)
    (attempts : Report.Attempts) (reason : IO.Ref (Option Error))
    (act : Selection.Validators IO → IO α) (status : α → Status) : IO (α × Option Error) := do
  let result ← act (observeFailures (selectedValidators check live attempts budget)
    reason (live.session.book.current.generation + budget))
  return (result, ← recordedError reason (status result))

def checkRecorded (check : NU8Acceptance.ActionCheck) (live : Live) (budget : Nat)
    (attempts : Report.Attempts) (reason : IO.Ref (Option Error)) (owner : Selection.Owner)
    (request : Selection.Request) :=
  runRecorded check live budget attempts reason
    (fun v => Selection.completeM v live.session.book owner request) Prod.snd

def publishRecorded (check : NU8Acceptance.ActionCheck) (live : Live) (budget : Nat)
    (attempts : Report.Attempts) (reason : IO.Ref (Option Error))
    (ticket : Zcash.Experimental.NU8.Selection.Ticket) :=
  runRecorded check live budget attempts reason
    (fun v => Selection.publishM v live.session.book ticket) (·.status)

private def validationPreflight (live : Live) (x : Submission) (request : Selection.Request) :
    Except Error Unit := do
  let book := live.session.book
  unless x.owner = Selection.owner book do throw .stale
  unless request.block.receipts.isEmpty do
    unless live.hybrid do throw (.unsupported .mode "receipts in local mode")
    if request.block.receipts.any (fun r => r.job.kind != .phgr) then
      throw (.unsupported .mode "non-PHGR receipt in hybrid mode")
    let parent ← (Selection.checkedAt book x.owner request).mapError statusError
    match Selection.route parent.path.image with
    | .error e => throw (routeError e)
    | .ok .activation | .ok .modern => throw (.unsupported .mode "PHGR receipts outside historical validation")
    | .ok .historical => pure ()

private def finishValidate (key : IO.Ref Unit) (x : Submission) (live : Live)
    (recorded : Except IO.Error ((Zcash.Experimental.NU8.Selection.Book × Status) × Option Error)) :
    Live × Except Error Retained :=
  match recorded with
  | .error e => (live, .error (.operational .io e.toString))
  | .ok ((after, _), failure) =>
    let live := {live with session.book := after}
    match failure with
    | some error => (live, .error error)
    | none => match Selection.findTip after x.rank with
      | none => (live, .error (.operational .incomplete "checked selection missing"))
      | some tip => (live, .ok (atRank key after tip))

def validateTurn (check : NU8Acceptance.ActionCheck) (key : IO.Ref Unit)
    (x : Submission) (budget : Nat) (phgr : List Zcash.Primitives.Historical.Receipt) (live : Live) :
    IO (Live × Except Error Retained) := do
  unless ← key.ptrEq x.key do return (live, .error .stale)
  let request : Selection.Request := ⟨x.rank, ⟨x.source, phgr⟩⟩
  if let .error error := validationPreflight live x request then return (live, .error error)
  let recorded ← ((withRecords fun attempts reason =>
    checkRecorded check live budget attempts reason x.owner request).toBaseIO.toEIO : IO _)
  return finishValidate key x live recorded

/-- Check the received original at its checked parent. Success is retained,
not published. Only the hybrid route takes a PHGR receipt argument; the
local route never requires a receipt vector or preparation record. -/
def validate (h : Handle check) (x : Submission) (budget : Nat := 1)
    (phgr : List Zcash.Primitives.Historical.Receipt := []) : IO (Except Error Retained) :=
  withLive h (validateTurn check h.key x budget phgr)

/-- Choose greatest checked eligible work, breaking ties by first reception,
using the selector's actual policy (including any settlement anchor). -/
def nominate (h : Handle check) : IO (Except Error Ticket) :=
  withLive h fun live => do
    match Selection.plan live.session.book with
    | .error e => return (live.forgetNomination, .error (statusError e))
    | .ok ticket =>
      let nonce ← IO.mkRef ()
      return ({live with session.saved := some ticket, nomination := some nonce},
        .ok ⟨nonce, ticket.rank, ticket.height, ticket.required⟩)

/-- Retire a live nomination without entering a checker or changing charges. -/
def cancel (h : Handle check) (ticket : Ticket) : IO (Except Error Unit) :=
  withLive h fun live => do
    let some _ ← live.liveTicket ticket | return (live, .error .stale)
    let book := Selection.attempted live.session.book
    return ({live.forgetNomination with session.book := book}, .ok ())

def configure (h : Handle check) (limits : Limits) : IO (Except Error Unit) :=
  withLive h fun live =>
    pure ({live with session.book := Selection.configure live.session.book limits}, .ok ())

private def selected (live : Live) (committed : Bool) (refusal : Option Error) (progress := 0) :
    IO Publication := do
  return ⟨committed, refusal, progress, ← snapshot live.session, .notRequested⟩

def Publication.withDelivery (result : Publication) (output : Except IO.Error Unit) : Publication :=
  {result with delivery := match output with | .ok _ => .complete | .error e => .incomplete e}

theorem Publication.withDelivery_preserves (result : Publication) (output : Except IO.Error Unit) :
    let returned := result.withDelivery output
    returned.committed = result.committed ∧ returned.refusal = result.refusal ∧
      returned.progress = result.progress ∧ returned.installed = result.installed :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Delivery is after publication. It takes the single returned observation,
never rereads the handle or reruns validation. -/
def Publication.deliver (result : Publication) (sink : Publication → IO Unit) : IO Publication := do
  let output ← ((sink result).toBaseIO.toEIO : IO _)
  return result.withDelivery output

private def refuseInstall (live : Live) (reason : Error) : IO (Live × Except Error Publication) := do
  return (live, .ok (← selected live false (some reason)))

private def finishInstall (live : Live) (result : Zcash.Experimental.NU8.Selection.Result)
    (failure : Option Error) : IO (Live × Except Error Publication) := do
  let after := {live.forgetNomination with session.book := result.book}
  return (after, .ok (← selected after (decide (result.status = .published)) failure result.progress))

def installTurn (check : NU8Acceptance.ActionCheck) (ticket : Ticket) (budget capacity : Option Nat)
    (live : Live) : IO (Live × Except Error Publication) := do
  let some saved ← live.liveTicket ticket | return ← refuseInstall live .stale
  -- `liveTicket` already checked this owner; only the deliberate capacity
  -- restriction remains before entering the selector.
  if capacity.getD saved.required < saved.required then
    return ← refuseInstall live (.quota ⟨.replacementBudget, some saved.required, capacity, none⟩)
  try
    let (result, failure) ← withRecords fun attempts reason =>
      publishRecorded check live (budget.getD saved.required) attempts reason saved
    finishInstall live result failure
  catch e => refuseInstall live (.operational .io e.toString)

/-- Recheck the nominated suffix privately, then publish its actual state.
The optional deliberate capacity gate is checked without spending owner
credit; the attempt quota counts the reached attempts of a private suffix. -/
def install (h : Handle check) (ticket : Ticket) (budget : Option Nat := none) (capacity : Option Nat := none) :
    IO (Except Error Publication) :=
  withLive h (installTurn check ticket budget capacity)

/-- Explicit ancestor rewind; checked contenders and charged attempts
remain retained. -/
def rewind (h : Handle check) (target : Retained) : IO (Except Error Publication) :=
  withLive h fun live => do
    unless ← h.key.ptrEq target.key do
      return (live, .ok (← selected live false (some .stale)))
    match Selection.detach live.session.book target.rank with
    | .error e => return (live, .ok (← selected live false (some (statusError e))))
    | .ok book =>
      let live := {live with session.book := book}
      return (live, .ok (← selected live true none))

def setAuthorization (h : Handle check) (mode : Authorization) : IO (Except Error Unit) :=
  withLive h fun live => do
    let some batch := live.session.batch |
      return (live, if mode = .individual then .ok () else .error (.unsupported .mode "no batch owner"))
    NU8BatchOwner.setMode batch mode.mode
    return ({live.forgetNomination with session.book := Selection.attempted live.session.book}, .ok ())

def close (h : Handle check) : IO (Except Error Unit) := do
  let live ← h.cell.atomically do
    let live ← get
    set (none : Option Live)
    return live
  let some live := live | return .error .closed
  try live.stop; return .ok () catch e => return .error (.operational .io e.toString)

end Zcash.Validator.NU8Core
