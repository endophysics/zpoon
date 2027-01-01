module

import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.Historical.Protocol
public import Zcash.Runtime.NU8Acceptance
public import Zcash.Experimental.NU8.Selection.Exec
import Zcash.Runtime.NU8ProtocolPedersen
import Zcash.Runtime.NU8BatchOwner
import Zcash.Runtime.NU8MonetaryReadback

public section
namespace Zcash.Runtime.NU8Selection
open Lean Zcash.Chain.Historical Zcash.Runtime.Historical
open Zcash.Experimental.NU8.Selection
open Zcash.Chain.Historical.Selection (Anchor Limits Status Notice)

structure Session where
  book : Book
  saved : Option Ticket := none
  capacity : Option Nat := none
  batch : Option NU8BatchOwner.Handle := none

/-- Without an operator ceiling, reserve the exact nominated suffix, not a
fixed number of edges. This selection neither funds nor issues an attempt. -/
def Session.capacityFor (s : Session) (ticket : Ticket) : Nat :=
  s.capacity.getD ticket.required

abbrev Session.capacityRefused (s : Session) (ticket : Ticket) : Prop :=
  ticket.owner = owner s.book ∧ ticket.withinCapacity (s.capacityFor ticket) = false

private def cost (t : Ticket) (limit : Nat) : Json :=
  let required := t.required
  Json.mkObj [("capacity", toJson limit), ("required", toJson required),
    ("withinCapacity", toJson (decide (required ≤ limit)))]

/-- Only the test executable supplies a different tree command. The real
backend still allocates the job and checks every reply. -/
inductive TreeChange where
  | fault (command : Array String)
  | warm (command : Array String)
  | reuse (prepare : NoteTree.Backend → IO Unit)

abbrev TreeControl := Nat → Option TreeChange

private def withTree {α : Type} (b : NoteTree.Backend) (control : TreeControl) (g : Nat)
    (traces : IO.Ref (Array Json)) (act : NoteTree.Backend → IO α) : IO α := do
  let some supervisor := b.supervision | throw (IO.userError "missing selector deadline")
  let (command, deadlineMs) ← match control g with
    | none =>
      let result ← act b
      supervisor.confirm
      return result
    | some (.warm command) =>
      b.stop
      let result ← act (b.supervise {supervisor with command})
      supervisor.confirm
      return result
    | some (.fault command) =>
      b.stop
      pure (command, 1000)
    | some (.reuse prepare) =>
      prepare b
      pure (supervisor.command, supervisor.deadlineMs)
  let capture ← IO.mkRef (none : Option Json)
  let controlled := b.supervise {supervisor with command, deadlineMs, capture := some capture}
  let result ← act controlled
  supervisor.confirm
  let some observed ← capture.get | throw (IO.userError "controlled exchange not entered")
  unless (← b.session.get).isNone && (← b.activeJob.get).isNone do
    throw (IO.userError "tree stream or owner not retired")
  traces.modify fun rows => rows.modify (rows.size - 1) fun row =>
    row.setObjVal! "treeFault" (observed.setObjVal! "retired" (.bool true))
  return result

private def label (e : Status) := ((reprStr e).splitOn ".").getLast!

private def phase (i : Image) := if i.recent.isEmpty then "historical" else "modern"

private def tip (i : Image) := match i.phase with
  | .historical s => s.tip.displayHex
  | .modern s => s.tip.displayHex

open Report (Document array object value json)

private def describe (root : Branch.Path) (s : Book) (showAssurance : Bool) (t : Tip) : Document := object ([
  ("rank",value t.rank),("height",value t.path.image.height),("tip",value (tip t.path.image)),
  ("phase",value (phase t.path.image)),("work",value (toString (score t))),
  ("cut",value (ancestor s.current.active t.path)),
  ("status",value (label (assess s.journal.limits s.current.active t.path))),
  ("monetary",NU8MonetaryReadback.image root t.path.image)] ++
  (if showAssurance then [("assurance",array fun emit => do
    for edge in t.path.image.recent do emit (NU8Acceptance.describeAssurance edge))] else []))

private def policy (j : Json) : Except String Limits := do
  let a ← j.getObjVal? "anchor"
  let anchor ← if a == .null then pure Anchor.missing else if a == .str "research" then pure Anchor.research
    else do
      unless (← a.getObj?).size == 2 do throw "invalid anchor"
      pure (Anchor.settled (← a.getObjValAs? Nat "height") (← a.getObjValAs? String "block"))
  unless (← j.getObj?).size == 3 do throw "invalid limits"
  return ⟨anchor,← j.getObjValAs? Nat "retainedFrom",← j.getObjValAs? (Option Nat) "maxUndo"⟩

private def candidate (providers : BranchProbe.Providers) (j : Json) : Except String Branch.Candidate := do
  if let some execution := providers.execution then return ← NU8Prefix.selectedCandidate execution j
  if (← j.getObj?).contains "request" then BranchProbe.candidateWith providers.joinSplitSignatures j
  else return ⟨← NU8Prefix.rawInput j,[]⟩

private def readOwner (j : Json) : Except String Owner := do
  let [s,g,r] ← (fromJson? j : Except String (List Nat)) | throw "expected [session,generation,revision]"
  return ⟨s,g,r⟩

private def writeOwner (k : Owner) := toJson [k.session,k.generation,k.revision]

private def describeTicket (t : Ticket) : Json := .mkObj [
  ("owner",writeOwner t.owner),("rank",toJson t.rank),("cut",toJson t.height),
  ("length",toJson t.common),("modern",toJson (!t.phases.2))]

private inductive PublicationEffect where
  | none
  | publish (accepted : Bool)
  | detach (accepted : Bool)

private def PublicationEffect.operation : PublicationEffect → Option String
  | .none => Option.none
  | .publish _ => some "publish"
  | .detach _ => some "detach"

private def PublicationEffect.committed : PublicationEffect → Bool
  | .none => false
  | .publish accepted | .detach accepted => accepted

private def refusedPublication (op : String) : PublicationEffect :=
  if op == "publish" then .publish false else if op == "detach" then .detach false else .none

private structure Response where
  status : Status
  rank : Option Nat := none
  progress : Nat := 0
  full : Bool := false
  detail : Document := json .null
  detailMonetary : Option Document := none
  publication : PublicationEffect := .none
  attemptPlan : Option Document := none

private def detachResponse (s : Session) (rank : Nat) (full : Bool) : Session × Response :=
  match detach s.book rank with
  | .error status => (s, {status, full, publication := .detach false})
  | .ok next =>
    ({s with book := next}, {status := .checked, rank := some rank, full, publication := .detach true})

private def publishResponse (s : Session) (rank : Nat) (full : Bool)
    (result : Zcash.Experimental.NU8.Selection.Result) (plan : Option Document := none) : Session × Response :=
  ({s with book := result.book, saved := none}, {
    status := result.status, rank := some rank, progress := result.progress, full,
    publication := .publish (decide (result.status = .published)), attemptPlan := plan })

private def outcomeFrameData (invocation : Nat) (s : Session) (response : Response) : Report.Outcome :=
  let key := owner s.book
  ⟨invocation,[key.session,key.generation,key.revision],label response.status, response.progress,
    response.publication.committed,response.publication.operation,Report.protocol⟩

private def reportFields (r : NU8Prefix.Replay) (s : Session) (response : Response)
    (rows diagnostics : Document) : List (String × Document) :=
  let active := s.book.current.active
  let key := owner s.book
  let visible := fun body => if response.full then body else json .null
  let root := r.controller.active
  let checked := visible (array fun emit => do
    for candidate in s.book.tips do emit (describe root s.book s.batch.isSome candidate))
  let issued := visible (array fun emit => Report.chronological active.frames fun f =>
    emit (value [f.request.rank,f.session,f.generation,f.request.block.source.receivedAt]))
  [("status",value (label response.status)),("rank",value response.rank),
    ("causeSchema",value (1 : Nat)),
    ("owner",value [key.session,key.generation,key.revision]),("notices",value s.book.journal.notices.length),
    ("height",value active.image.height),("phase",value (phase active.image)),
    ("tip",value (tip active.image)),("work",value (toString active.image.work)),
    ("progress",value response.progress),("checked",checked),("issued",issued),
    ("state",visible (NU8Prefix.observe r active.image.phase)),
    ("monetary",visible (NU8MonetaryReadback.image root active.image)),
    ("ticket",value (s.saved.map describeTicket)),("attempts",rows),("diagnostics",diagnostics),
    ("detail",response.detail)] ++
    response.publication.operation.toList.map fun name => ("operation",value name)

private def reportDocument (r : NU8Prefix.Replay) (s : Session) (response : Response)
    (attempts : Option Report.Attempts) (execution : Option ExecutionConfig := none) : Document := fun write => do
  let assurance ← NU8Acceptance.assuranceFields s.batch s.book.current.active.image.recent
  let (rows, diagnostics) ← match attempts with
    | none => pure (Report.emptyAttempts, Report.emptyDiagnostics)
    | some a => a.snapshot
  object (reportFields r s response rows diagnostics ++ assurance ++
    response.detailMonetary.toList.map ("detailMonetary", ·) ++
    response.attemptPlan.toList.map ("attemptPlan", ·) ++ NU8Prefix.executionFields r execution) write

private def report (r : NU8Prefix.Replay) (s : Session) (response : Response) (invocation frameBytes : Nat)
    (attempts : Option Report.Attempts := none) (execution : Option ExecutionConfig := none) : IO Unit :=
  Report.deliver (outcomeFrameData invocation s response) frameBytes (reportDocument r s response attempts execution)

/-- The historical job tag is not an owner. Re-prepare and authorize from
scratch, checking every retained observation against the new contextual jobs. -/
private def historicalLocal (p : BranchProbe.Providers) (actions : Option BranchProbe.ActionPolicy)
    (budget : Nat) : Branch.Checker IO :=
  BranchProbe.attemptWith p budget id (localSprout := true) (actions := actions)

def historicalResidual (p : BranchProbe.Providers) (actions : Option BranchProbe.ActionPolicy)
    (scope : Zcash.Validation.Historical.MixedBlockValidation.Prepared) :
    List Zcash.Primitives.Historical.Job :=
  let mode := (actions.map BranchProbe.ActionPolicy.mode).getD .native
  p.wireJobs ((mode.receiptMode p.localSapling.isSome).jobs scope)

private def jobKinds (jobs : List Zcash.Primitives.Historical.Job) : Json :=
  toJson (jobs.map fun j => Protocol.jobKindJson j.kind)

private def validators (old : BranchProbe.Providers) (modern : NU8Acceptance.Providers)
    (traces : IO.Ref (Array Json)) (exchange : NU8Acceptance.ExchangeMap) (tree : TreeControl)
    (memo : Option (IO.Ref Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.Memo))
    (budget : Nat) (check : (p : NU8Acceptance.Providers) → Nat → IO.Ref (Array Json) →
      NU8Acceptance.ExchangeMap → Zcash.Experimental.NU8.Acceptance.Retained.Checker IO := NU8Acceptance.attempt)
    (actions : Option BranchProbe.ActionPolicy := none) :
    Validators IO :=
  { historical := fun session c x => do
      let observe (outcome : Except Branch.Failure (Branch.Checked c x)) (extra : NU8Acceptance.Fields) : IO Unit := do
        let code := match outcome with | .ok _ => "ok" | .error e => BranchProbe.code e
        let saplingFields := if modern.localSapling.isSome then
          ("saplingProofMode",.str "local-sapling") :: extra else extra
        let authorizationFields := match actions with
          | none => saplingFields
          | some policy => ("ironwoodProofMode",.str policy.mode.name) :: saplingFields
        let exchange := if old.script.enabled then ("scriptMode",.str old.script.name) :: authorizationFields
          else authorizationFields
        traces.modify (·.push (.mkObj ([("session",toJson session),("generation",toJson c.generation),
          ("parent",.str c.active.state.tip.displayHex),("height",toJson (c.active.state.height + 1)),
          ("receivedAt",toJson x.source.receivedAt),("profile",.str c.active.state.profile.profileSha256),
          ("raw",.str (NU8Prefix.sourceDigest x.source.raw)),("phase",.str "historical"),
          ("cause",match outcome with | .error e => historicalCause e | .ok _ => .null),
          ("status",.str code)] ++ exchange)))
      if old.execution.isSome then
        let outcome ← historicalLocal old actions budget c x
        let inventory := match outcome with
          | .ok checked =>
            let jobs := checked.result.receipts.map (·.job)
            [("externalJobs",toJson ((historicalResidual old actions checked.result.checked.scope).map NU8Prefix.externalJobOccurrence)),
              ("receiptKinds",jobKinds jobs),("receiptJobs",toJson (jobs.map NU8Prefix.jobOccurrence)),
              ("block",toJson checked.result.after.tip.displayHex)]
          | .error _ => []
        observe outcome (NU8Prefix.attemptFields old.execution ++ inventory)
        return outcome
      withTree old.sapling tree c.generation traces fun sapling => do
        let action ← if memo.isSome then some <$> IO.mkRef #[] else pure none
        let saplingTrace ← if modern.localPedersen then some <$> IO.mkRef #[] else pure none
        let actionBackend := (memo.map fun ref => NU8ProtocolSinsemilla.historical ref action).getD id
        let use := if modern.localPedersen then NU8ProtocolPedersen.historical saplingTrace ∘ actionBackend
          else actionBackend
        let outcome ← BranchProbe.attemptWith {old with sapling, localSapling := modern.localSapling}
          budget use (localSprout := false) (actions := actions) c x
        let exchange ← if let some action := action then
          pure [("actionMode", .str "local-sinsemilla"), ("action", .arr (← action.get))] else pure []
        let exchange ← if let some trace := saplingTrace then
          pure ([("saplingTreeMode", .str "local-pedersen"), ("sapling", .arr (← trace.get))] ++ exchange)
          else pure exchange
        observe outcome exchange
        return outcome
    modern := fun session q => do
      if q.input.job ≥ budget then return .error (Zcash.Experimental.NU8.Acceptance.attemptQuota q.input.job budget)
      if modern.scripts.pq.mode.localHash then return ← check modern session traces exchange q
      withTree modern.sapling tree q.input.job traces fun sapling =>
        check {modern with sapling} session traces exchange q }

/-- The same immutable Action choice applies to every rechecked historical
and modern occurrence, including the rewritten suffix of a publication. -/
def authorizedValidators (old : BranchProbe.Providers) (modern : NU8Acceptance.Providers)
    (action : Option NU8Acceptance.ActionCheck) (traces : IO.Ref (Array Json))
    (exchange : NU8Acceptance.ExchangeMap) (tree : TreeControl)
    (memo : Option (IO.Ref Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.Memo))
    (budget : Nat) : Validators IO :=
  validators old modern traces exchange tree memo budget
    (fun p session traces exchange => NU8Acceptance.attemptAuthorized p action session traces exchange)
    (action.map NU8Acceptance.historicalAction)

/-- The selected recorded attempt up to (but not including) the mandatory
append. Its result and diagnostic row always belong to the same attempt. -/
def observedModernPrepare (old : BranchProbe.Providers) (modern : NU8Acceptance.Providers)
    (action : Option NU8Acceptance.ActionCheck) (exchange : NU8Acceptance.ExchangeMap)
    (tree : TreeControl) (memo : Option (IO.Ref Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.Memo))
    (budget session : Nat) (q : Zcash.Experimental.NU8.Acceptance.Scope) :
    IO (Except Zcash.Experimental.NU8.Acceptance.Failure (Zcash.Experimental.NU8.Acceptance.Ready q) ×
      Report.AttemptRecord) := do
  let traces ← IO.mkRef #[]
  let extra ← IO.mkRef []
  let check := fun p session log exchange =>
    NU8Acceptance.attemptRecordAuthorized p action session log (fun record => do
      extra.set record.extra
      log.modify (·.push record.fields)) exchange
  let result ← (validators old modern traces exchange tree memo budget check
    (action.map NU8Acceptance.historicalAction)).modern session q
  let rows ← traces.get
  let row := match rows.back? with
    | some row => row
    | none =>
      let raw := NU8Prefix.sourceDigest q.input.cursor.bytes
      .mkObj [("session",toJson session),("generation",toJson q.input.job),
        ("height",toJson (q.before.height + 1)),("parent",toJson q.before.tip.displayHex),
        ("receivedAt",toJson q.receivedAt),("profile",toJson q.before.profile.profileSha256),
        ("phase",toJson "modern"),("raw",toJson raw),("earlySource",toJson raw),
        ("cause",match result with | .error e => NU8Acceptance.modernCause e | .ok _ => .null),
        ("status",toJson (match result with | .ok _ => "ok" | .error e => (NU8Acceptance.failure e).1))]
  return (result, NU8Prefix.withAttemptFields old.execution ⟨row,← extra.get⟩)

/-- Historical preparation returns the exact row for this invocation. The
separate append still decides whether the result can leave the selector. -/
def observedHistoricalPrepare (old : BranchProbe.Providers) (modern : NU8Acceptance.Providers)
    (action : Option NU8Acceptance.ActionCheck) (exchange : NU8Acceptance.ExchangeMap)
    (tree : TreeControl) (memo : Option (IO.Ref Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.Memo))
    (budget session : Nat) (c : Branch.Controller) (x : Branch.Candidate) :
    IO (Except Branch.Failure (Branch.Checked c x) × Report.AttemptRecord) := do
  let traces ← IO.mkRef #[]
  let result ← (authorizedValidators old modern action traces exchange tree memo budget).historical session c x
  let rows ← traces.get
  let row := match rows.back? with
    | some row => row
    | none =>
      let raw := NU8Prefix.sourceDigest x.source.raw
      .mkObj [("session",toJson session),("generation",toJson c.generation),
        ("height",toJson (c.active.state.height + 1)),("parent",toJson c.active.state.tip.displayHex),
        ("receivedAt",toJson x.source.receivedAt),("profile",toJson c.active.state.profile.profileSha256),
        ("phase",toJson "historical"),("raw",toJson raw),
        ("cause",match result with | .error e => historicalCause e | .ok _ => .null),
        ("status",toJson (match result with | .ok _ => "ok" | .error e => BranchProbe.code e))]
  return (result,⟨row,[]⟩)

def observedValidators (old : BranchProbe.Providers) (modern : NU8Acceptance.Providers)
    (action : Option NU8Acceptance.ActionCheck) (attempts : Report.Attempts)
    (exchange : NU8Acceptance.ExchangeMap) (tree : TreeControl)
    (memo : Option (IO.Ref Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.Memo))
    (budget : Nat) : Validators IO :=
  { historical := fun session c x => do
      let (result,row) ← observedHistoricalPrepare old modern action exchange tree memo budget session c x
      if ← attempts.record row then return result
      return .error .spool
    modern := fun session q => do
      -- A budget refusal retires the owner, but reaches no validator.
      -- Do not turn that preflight into a synthetic provider attempt.
      if q.input.job ≥ budget then return .error (Zcash.Experimental.NU8.Acceptance.attemptQuota q.input.job budget)
      let (result,row) ← observedModernPrepare old modern action exchange tree memo budget session q
      if ← attempts.record row then return result
      NU8Acceptance.close modern
      return .error (.operation .spool "attempt spool") }

/-- Stable, streaming identity of exactly the reached publication inputs.
The report and its measured demand use this same plan. -/
def publicationPlan (execution : Option ExecutionConfig) (s : Book) (saved : Ticket)
    (budget : Nat) (result : Zcash.Experimental.NU8.Selection.Result) : Option Document :=
  let key := owner s
  if execution.isNone || result.book.current.generation == key.generation then none else
    (findTip s saved.rank).map fun target =>
      let count := saved.required
      let first := (target.path.frames.drop (count - 1)).head?
      let baseTip := if count == 0 then tip target.path.image else
        (first.map fun frame => tip frame.before).getD (tip target.path.image)
      let reached := min count (result.progress + 1)
      let inputs := array fun emit =>
        -- Skip the unreached newest suffix, then stream the reached prefix.
        Report.chronologicalPrefix (target.path.frames.drop (count - reached)) reached fun frame =>
          emit (NU8Prefix.attemptInput frame.request.block.source (some (tip frame.before)))
      NU8Prefix.attemptPlan [key.session,key.generation,key.revision] "publish" saved.height baseTip count inputs (some budget)

private def operate (r : NU8Prefix.Replay) (session : Session) (line : String)
    (old : BranchProbe.Providers) (modern : NU8Acceptance.Providers)
    (attempts : Report.Attempts) (exchange : NU8Acceptance.ExchangeMap) (tree : TreeControl)
    (memo : Option (IO.Ref Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.Memo))
    (action : Option NU8Acceptance.ActionCheck := none) : IO (Session × Response) := do
  let s := session.book
  let immediate := fun (e : Status) => (session, {status := e})
  let .ok j := Json.parse line | return immediate .blocked
  unless j.compress == line do return immediate .blocked
  let .ok obj := j.getObj? | return immediate .blocked
  let .ok key := j.getObjVal? "owner" >>= readOwner | return immediate .blocked
  let .ok op := j.getObjValAs? String "op" | return immediate .blocked
  let .ok full := j.getObjValAs? Bool "observe" | return immediate .blocked
  let replyWith := fun (next : Session) (status : Status) (rank : Option Nat) (progress : Nat)
      (detail : Document) (detailMonetary : Option Document) =>
    (next, {status, rank, progress, full, detail, detailMonetary, publication := refusedPublication op})
  let reply := fun next status rank progress extra => replyWith next status rank progress (json extra) none
  let refuse := fun st => reply session st none 0 .null
  unless key = owner s do return refuse .stale
  if op == "detach" && obj.size == 4 then
    let .ok rank := j.getObjValAs? Nat "rank" | return refuse .blocked
    return detachResponse session rank full
  if op == "observe" && obj.size == 3 then return reply session .checked none 0 .null
  if op == "cancel" && obj.size == 3 then
    let some saved := session.saved | return refuse .stale
    unless saved.owner = key do return refuse .stale
    return reply {session with book := attempted s, saved := none} .checked (some saved.rank) 0 (.str "cancelled")
  if op == "batchMode" && obj.size == 4 then
    let some h := session.batch | return refuse .blocked
    let .ok mode := NU8Acceptance.batchMode j | return refuse .blocked
    NU8BatchOwner.setMode h mode
    return reply {session with book := attempted s, saved := none} .checked none 0 .null
  if op == "announce" && obj.size == 4 && (j.getObjValAs? Nat "advertised").isOk then
    return refuse .announced
  if op == "policy" && obj.size == 4 then
    let .ok l := j.getObjVal? "limits" >>= policy | return refuse .blocked
    return reply {session with book := configure s l} .checked none 0 .null
  if op == "receive" && obj.size == 5 then
    let .ok parent := j.getObjValAs? Nat "parent" | return refuse .blocked
    let .ok source := j.getObjVal? "notice" >>= NU8Prefix.rawInput | return refuse .blocked
    match receive s ⟨parent,source⟩ with
    | .error e => return refuse e
    | .ok (next,rank) =>
      let st := if next.journal.revision == s.journal.revision then Status.duplicate else .pending
      return reply {session with book := next} st (some rank) 0 .null
  if op == "capacity" && obj.size == 4 then
    let .ok edges := j.getObjValAs? Nat "edges" | return refuse .blocked
    return reply {session with capacity := some edges} .checked none 0 (toJson edges)
  if op == "plan" && obj.size == 3 then
    match plan s with
    | .error e => return reply {session with saved := none} e none 0 .null
    | .ok t => return reply {session with saved := some t} .checked (some t.rank) 0 (cost t (session.capacityFor t))
  if op == "audit" && obj.size == 4 then
    let .ok k := j.getObjValAs? Nat "checkpoint" | return refuse .blocked
    let (book,a) := audit s k
    let detail := Json.mkObj [("historicalHeight",toJson book.current.active.image.past.state.height),
      ("checkpoint",toJson k),("backed",toJson a.backed),("lossTotal",toJson a.lossTotal),
      ("stored",toJson a.stored),("logical",toJson a.logical),("issued",toJson a.issued)]
    return reply {session with book} .checked none 0 detail
  if op == "inspect" && obj.size == 4 then
    let .ok rank := j.getObjValAs? Nat "rank" | return refuse .blocked
    let some t := findTip s rank | return refuse .unknownParent
    let observed := NU8Prefix.observe r t.path.image.phase
    return replyWith session .checked (some rank) 0 observed
      (some (NU8MonetaryReadback.image r.controller.active t.path.image))
  let .ok budget := j.getObjValAs? Nat "budget" | return refuse .blocked
  let v := observedValidators old modern action attempts exchange tree memo (s.current.generation + budget)
  if op == "check" && obj.size == 6 then
    let .ok rank := j.getObjValAs? Nat "rank" | return refuse .blocked
    let .ok x := j.getObjVal? "block" >>= candidate old | return refuse .blocked
    let request := ⟨rank,x⟩
    let parent := (checkedAt s key request).toOption
    let (next,result) ← completeM v s key request
    let (state,response) := reply {session with book := next} result (some rank) 0 .null
    let plan := if old.execution.isNone then none else parent.map fun p =>
      let base := p.path.image
      NU8Prefix.attemptPlan [key.session,key.generation,key.revision] op base.height (tip base) 1
        (array fun emit => emit (NU8Prefix.attemptInput x.source (some (tip base)))) (some budget)
    return (state,{response with attemptPlan := plan})
  if op == "publish" && obj.size == 5 then
    let some saved := session.saved | return refuse .stale
    let .ok claimed := j.getObjVal? "ticket" >>= readOwner | return refuse .blocked
    unless claimed = saved.owner do return refuse .stale
    -- A stale plan never authorizes preflight. The capacity gate does not
    -- enter a checker or consume the ticket. publishM still rechecks all fields.
    if session.capacityRefused saved then
      return reply session .blocked (some saved.rank) 0 (cost saved (session.capacityFor saved))
    let result ← publishM v s saved
    return publishResponse session saved.rank full result (publicationPlan old.execution s saved budget result)
  return refuse .blocked

/-- Seal and install the command result, then deliver that result's report. -/
def serveLine (replay : NU8Prefix.Replay) (installed : IO.Ref Session) (state : Session)
    (old : BranchProbe.Providers) (modern : NU8Acceptance.Providers)
    (action : Option NU8Acceptance.ActionCheck) (exchange : NU8Acceptance.ExchangeMap)
    (tree : TreeControl) (memo : Option (IO.Ref Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.Memo))
    (invocation width : Nat) (body : String) : IO Unit :=
  Report.withAttempts fun attempts =>
    discard <| Report.publishThenReport (do
      let result ← operate replay state body old modern attempts exchange tree memo action
      installed.set result.1
      return result) fun (next,response) =>
        report replay next response invocation width (some attempts)

def serveIteration (replay : NU8Prefix.Replay) (installed : IO.Ref Session)
    (old : BranchProbe.Providers) (modern : NU8Acceptance.Providers)
    (action : Option NU8Acceptance.ActionCheck) (exchange : NU8Acceptance.ExchangeMap)
    (tree : TreeControl) (memo : Option (IO.Ref Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.Memo))
    (reader : Frames.Reader) (invocation : Nat) : IO (Option Nat) := do
  let state ← installed.get
  match ← reader.readMeasured with
  | .eof => return none
  | .malformed _ bytes | .oversize bytes => report replay state {status := .blocked} invocation bytes
  | .line body bytes => serveLine replay installed state old modern action exchange tree memo invocation bytes body
  return some (invocation + 1)

/-- Return the installed book (including its live batch owner), not an
output-only replay or a separately reconstructed snapshot. -/
def serve (replay : NU8Prefix.Replay) (initial : Session) (old : BranchProbe.Providers)
    (modern : NU8Acceptance.Providers) (action : Option NU8Acceptance.ActionCheck)
    (exchange : NU8Acceptance.ExchangeMap) (tree : TreeControl)
    (memo : Option (IO.Ref Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.Memo))
    (reader : Frames.Reader) : IO Session := do
  report replay initial {status := .checked, rank := some 0, full := true} 0 0 (execution := old.execution)
  let installed ← IO.mkRef initial
  let mut invocation := 1
  repeat
    let some next ← serveIteration replay installed old modern action exchange tree memo reader invocation | break
    invocation := next
  return ← installed.get

def setupSelectionProviders (options : NU8Acceptance.WorkerOptions) (paths : NU8Acceptance.WorkerPaths)
    (old : BranchProbe.Providers) (monitor : NoteTree.Supervision) (batch : Option NU8BatchOwner.Handle) :
    IO NU8Acceptance.Providers :=
  NU8Acceptance.setupProviders options paths old.localSapling (some monitor) batch
    #["python3","-I","-S","-B","tools/nu8_header_provider.py"] 60000
    NU8MixedShieldedWire.productionLimits NU8OldScript.maxTranscriptBytes

/-- Production and the exchange controls share both the original replay
and the actual selector. Local replacement keeps the exact historical
backend used at startup. Native controls keep a fresh stream lifetime. -/
def runWorker (options : NU8Acceptance.WorkerOptions) (paths : NU8Acceptance.WorkerPaths)
    (height : Nat) (exchange : NU8Acceptance.ExchangeMap) (tree : TreeControl := fun _ => none) :
    IO Session := do
  let monitor : NoteTree.Supervision := {broken := ← IO.mkRef false}
  let setup ← NU8Acceptance.prepareWorkerReplay options paths (some height) (some monitor)
  let replay ← try NU8Acceptance.replayPrepared options paths setup finally
    NU8Prefix.stopReplay setup.providers (some monitor)
  let old ← if options.startup.isSome then pure setup.providers else do
    let native := paths.historical.native
    let blake := paths.historical.blake
    pure { setup.providers with
      history := ← History.Backend.create blake
      note := (← NoteTree.Backend.create native).supervise monitor
      sapling := (← NoteTree.Backend.createSapling native).supervise monitor
      sequence := ← IO.mkRef replay.controller.generation }
  try
    let session := (← IO.getRandomBytes 8).toUInt64LE!.toNat
    let batch ← options.spendBatch.mapM (NU8BatchOwner.create session)
    let initial : Session := {book := start replay.controller session ⟨.missing,0,none⟩, batch}
    let modern ← setupSelectionProviders options paths old monitor batch
    let memo ← if options.startup.isNone && options.localSinsemilla then
      some <$> IO.mkRef .empty else pure none
    try
      serve replay initial old modern options.authorization.action exchange tree memo
        (← Frames.Reader.ofStream (← IO.getStdin) (options.frameBytes - 1))
    finally NU8Acceptance.close modern
  finally NU8Prefix.stopReplay old (some monitor)

def runWith (args : List String) (exchange : NU8Acceptance.ExchangeMap)
    (tree : TreeControl := fun _ => none)
    (localCheck : Option NU8Acceptance.LocalCheck := none)
    (actionCheck : Option NU8Acceptance.ActionCheck := none) : IO Unit := do
  let (options,args) ← IO.ofExcept (NU8Acceptance.workerOptions args localCheck actionCheck)
  let root :: rest := args.reverse | throw (IO.userError "expected historical observation height")
  let some height := root.toNat? | throw (IO.userError "expected historical observation height")
  let paths ← IO.ofExcept (NU8Acceptance.workerPaths options rest.reverse)
  discard <| runWorker options paths height exchange tree

def run (args : List String) (localCheck : Option NU8Acceptance.LocalCheck := none)
    (actionCheck : Option NU8Acceptance.ActionCheck := none) : IO Unit :=
  runWith args id (localCheck := localCheck) (actionCheck := actionCheck)

end Zcash.Runtime.NU8Selection
