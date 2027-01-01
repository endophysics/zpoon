module

public import Zcash.Runtime.NU8ServeProof
import all Zcash.Runtime.NU8ServeProof
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8RouteCapacity
import all Zcash.Runtime.NU8WorkerCapacity
import all Zcash.Runtime.Report
import all Init.System.IO
import all Init.System.ST

public section

namespace Zcash.Runtime.NU8Capacity.Selection

open Lean Zcash.Chain.Historical Zcash.Experimental.NU8.Selection
open Zcash.Chain.Historical.Selection (Limits Notice Status)
open Zcash.Experimental.NU8.Parallel.SpendBatch (Mode)
open Zcash.Runtime.Historical

/-- Source command payloads. A checked request carries the original bytes
and check clock, not a decoded block, child state, or receipt vector. -/
inductive SelectorCommand where
  | observe | announce (height : Nat) | policy (limits : Limits)
  | receive (notice : Notice) | capacity (edges : Nat) | plan | cancel
  | inspect (rank : Nat) | audit (checkpoint : Nat) | detach (rank : Nat)
  | batchMode (mode : Option Mode)
  | check (rank : Nat) (source : Branch.Input) (budget : Nat)
  | publish (claim : Owner) (budget : Nat)

@[expose] def SelectorCommand.op : SelectorCommand → String
  | .observe => "observe" | .announce _ => "announce" | .policy _ => "policy"
  | .receive _ => "receive" | .capacity _ => "capacity" | .plan => "plan" | .cancel => "cancel"
  | .inspect _ => "inspect" | .audit _ => "audit" | .detach _ => "detach"
  | .batchMode _ => "batchMode" | .check .. => "check" | .publish .. => "publish"

@[expose] def SelectorCommand.fields : SelectorCommand → Nat
  | .observe | .plan | .cancel => 3
  | .check .. => 6
  | .receive _ | .publish .. => 5
  | _ => 4

/-- The measured source representation uses the real protocol's field
syntax. `rawInput` is only a transport representation, not a block decoder.
A local check accepts the existing capture syntax as well as a raw frame,
without acquiring any supplied provider result. -/
@[no_expose] def SelectorCommand.Payload (config : ExecutionConfig) (j : Json) : SelectorCommand → Prop
  | .observe | .plan | .cancel => True
  | .announce h => j.getObjValAs? Nat "advertised" = .ok h
  | .policy limits => (j.getObjVal? "limits" >>= NU8Selection.policy) = .ok limits
  | .receive notice => j.getObjValAs? Nat "parent" = .ok notice.parent ∧
      (j.getObjVal? "notice" >>= NU8Prefix.rawInput) = .ok notice.source
  | .capacity n => j.getObjValAs? Nat "edges" = .ok n
  | .inspect rank | .detach rank => j.getObjValAs? Nat "rank" = .ok rank
  | .audit n => j.getObjValAs? Nat "checkpoint" = .ok n
  | .batchMode mode => NU8Acceptance.batchMode j = .ok mode
  | .check rank source budget => j.getObjValAs? Nat "rank" = .ok rank ∧
      (j.getObjVal? "block" >>= NU8Prefix.selectedCandidate config) = .ok ⟨source,[]⟩ ∧
      j.getObjValAs? Nat "budget" = .ok budget
  | .publish claim budget => (j.getObjVal? "ticket" >>= decodeOwner) = .ok claim ∧
      j.getObjValAs? Nat "budget" = .ok budget

structure SelectorLine (config : ExecutionConfig) (line : String) (key : Owner) (full : Bool)
    (command : SelectorCommand) where
  value : Json
  parsed : Json.parse line = .ok value
  canonical : value.compress = line
  shape : value.getObj?.toOption.map (·.size) = some command.fields
  ownerField : (value.getObjVal? "owner" >>= decodeOwner) = .ok key
  opField : value.getObjValAs? String "op" = .ok command.op
  observeField : value.getObjValAs? Bool "observe" = .ok full
  payload : command.Payload config value

/-- The public effect of the command's immutable response. Delivery is
separate and cannot modify these fields. -/
structure SelectorNotice where
  status : Status
  rank : Option Nat
  progress : Nat
  committed : Bool

private def SelectorNotice.ofResponse (response : NU8Selection.Response) : SelectorNotice :=
  ⟨response.status,response.rank,response.progress,response.publication.committed⟩

/-- Both IO equations mention the same immutable internal response. -/
@[no_expose] def SelectorReplied (e : Endpoint) (replay : NU8Prefix.Replay)
    (invocation width : Nat) (state : NU8Selection.Session) (line : String) (s : World)
    (next : NU8Selection.Session) (notice : SelectorNotice) (t written delivered : World) : Prop :=
  ∃ response : NU8Selection.Response, SelectorNotice.ofResponse response = notice ∧
    NU8Selection.operate replay state line e.historical e.providers e.attempts id
      (fun _ => none) e.memo e.action s = .ok (next,response) t ∧
    (NU8Selection.report replay next response invocation width (some e.attempts)) written = .ok () delivered

/-- The continuation is allowed to provide the reference write and the
actual report sink on this immutable operation result. It cannot provide
an `operate`/`serveLine` return or choose its response. -/
@[no_expose] def SelectorReportEffects (e : Endpoint) (replay : NU8Prefix.Replay)
    (installed : IO.Ref NU8Selection.Session) (invocation width : Nat) (live : World → Prop)
    (state : NU8Selection.Session) (line : String) (entry : World)
    (post : NU8Selection.Session → World → Prop) : Prop :=
  ∀ (next : NU8Selection.Session) (response : NU8Selection.Response) t,
    NU8Selection.operate replay state line e.historical e.providers e.attempts id
      (fun _ => none) e.memo e.action entry = .ok (next,response) t → live t →
    At (installed.set next : IO Unit) t fun _ u =>
      At (NU8Selection.report replay next response invocation width (some e.attempts)) u fun _ v =>
        post next v

private def reply (command : SelectorCommand) (full : Bool) (state : NU8Selection.Session)
    (status : Status) (rank : Option Nat := none) (detail : Report.Document := Report.json .null)
    (money : Option Report.Document := none) : NU8Selection.Session × NU8Selection.Response :=
  (state, {
    status, rank, full, detail, detailMonetary := money
    publication := NU8Selection.refusedPublication command.op })

/-- The dispatch boundary of the concrete line adapter. It contains only
the existing book operations; `completeM` and `publishM` remain the sole
calls that can check source or issue a replacement. -/
@[no_expose] private def stepCommand (e : Endpoint) (replay : NU8Prefix.Replay) (ss : NU8Selection.Session)
    (key : Owner) (full : Bool) (command : SelectorCommand) :
    IO (NU8Selection.Session × NU8Selection.Response) := do
  let book := ss.book
  let plain := fun state status rank detail money => reply command full state status rank detail money
  let say := fun state status => plain state status none (Report.json .null) none
  let detail := fun state status rank body => plain state status rank (Report.json body) none
  if key ≠ owner book then return say ss .stale
  match command with
  | .observe => return say ss .checked
  | .announce _ => return say ss .announced
  | .policy limits => return say {ss with book := configure book limits} .checked
  | .receive n =>
    match receive book n with
    | .error status => return say ss status
    | .ok (next,rank) =>
      return detail {ss with book := next}
        (if next.journal.revision == book.journal.revision then .duplicate else .pending) (some rank) .null
  | .capacity n => return detail {ss with capacity := some n} .checked none (toJson n)
  | .plan =>
    match plan book with
    | .error status => return say {ss with saved := none} status
    | .ok ticket =>
      return detail {ss with saved := some ticket} .checked (some ticket.rank)
        (NU8Selection.cost ticket (ss.capacityFor ticket))
  | .cancel =>
    let some saved := ss.saved | return say ss .stale
    if saved.owner ≠ key then return say ss .stale
    return detail {ss with book := attempted book, saved := none} .checked (some saved.rank) (.str "cancelled")
  | .inspect rank =>
    let some t := findTip book rank | return say ss .unknownParent
    return plain ss .checked (some rank) (NU8Prefix.observe replay t.path.image.phase)
      (some (NU8MonetaryReadback.image replay.controller.active t.path.image))
  | .audit n =>
    let (book,a) := audit book n
    let body := Json.mkObj [("historicalHeight",toJson book.current.active.image.past.state.height),
      ("checkpoint",toJson n),("backed",toJson a.backed),("lossTotal",toJson a.lossTotal),
      ("stored",toJson a.stored),("logical",toJson a.logical),("issued",toJson a.issued)]
    return detail {ss with book} .checked none body
  | .detach rank => return NU8Selection.detachResponse ss rank full
  | .batchMode mode =>
    let some handle := ss.batch | return say ss .blocked
    NU8BatchOwner.setMode handle mode
    return say {ss with book := attempted book, saved := none} .checked
  | .check rank source budget =>
    let x : Branch.Candidate := ⟨source,[]⟩
    let request : Request := ⟨rank,x⟩
    let parent := (checkedAt book key request).toOption
    let (next,status) ← completeM (e.validators (book.current.generation + budget)) book key request
    let (state,response) := detail {ss with book := next} status (some rank) .null
    let plan := if e.historical.execution.isNone then none else parent.map fun p =>
      let base := p.path.image
      NU8Prefix.attemptPlan [key.session,key.generation,key.revision] "check" base.height
        (NU8Selection.tip base) 1
        (Report.array fun emit => emit (NU8Prefix.attemptInput source (some (NU8Selection.tip base)))) (some budget)
    return (state,{response with attemptPlan := plan})
  | .publish claim budget =>
    let some saved := ss.saved | return say ss .stale
    if claim ≠ saved.owner then return say ss .stale
    if ss.capacityRefused saved then
      return detail ss .blocked (some saved.rank) (NU8Selection.cost saved (ss.capacityFor saved))
    let result ← publishM (e.validators (book.current.generation + budget)) book saved
    return NU8Selection.publishResponse ss saved.rank full result
      (NU8Selection.publicationPlan e.historical.execution book saved budget result)

private theorem operate_command {e : Endpoint} {replay ss line key full command config}
    (execution : e.historical.execution = some config) (wire : SelectorLine config line key full command) :
    NU8Selection.operate replay ss line e.historical e.providers e.attempts id (fun _ => none) e.memo e.action =
      stepCommand e replay ss key full command := by
  obtain ⟨value,parsed,canonical,shape,ownerField,opField,observeField,payload⟩ := wire
  unfold decodeOwner at ownerField
  cases h : value.getObj? with
  | error reason => simp [h,Except.toOption] at shape
  | ok object =>
    have count : object.size = command.fields := by simpa [h,Except.toOption] using shape
    by_cases issued : key = owner ss.book
    · cases command <;>
        simp only [SelectorCommand.op,SelectorCommand.fields,SelectorCommand.Payload] at count opField payload
      all_goals
        simp (config := {zeta := true}) [NU8Selection.operate, parsed, canonical,h,count,ownerField,opField,
          observeField,issued,stepCommand,reply,SelectorCommand.op,NU8Selection.refusedPublication]
          at ⊢
      case announce => simp [payload,Except.isOk,Except.toBool]
      case policy => simp [payload]
      case capacity => simp [payload]
      case audit => simp [payload]
      case detach => simp [payload]
      case receive notice =>
        obtain ⟨h₁,h₂⟩ := payload
        cases notice with
        | mk n src => cases h : receive ss.book ⟨n,src⟩ with
          | error status => simp [h₁,h₂,h]
          | ok pair => rcases pair with ⟨next,rank⟩; simp [h₁,h₂,h]
      case plan => cases h : plan ss.book <;> simp [h]
      case cancel => cases ss.saved <;> rfl
      case inspect rank => cases h : findTip ss.book rank <;> simp [payload,h]
      case batchMode => cases ss.batch <;> simp [payload]
      case check =>
        obtain ⟨rank,block,budget⟩ := payload
        have candidate : NU8Selection.candidate e.historical = NU8Prefix.selectedCandidate config := by
          funext j
          simp [NU8Selection.candidate,execution]
        simp [rank,budget,candidate,block,Endpoint.validators,recordedValidators]
      case publish =>
        obtain ⟨claim,budget⟩ := payload
        unfold decodeOwner at claim
        cases ss.saved <;> simp [claim,budget,execution,Endpoint.validators,recordedValidators]
    · simp [NU8Selection.operate, parsed, canonical,h,ownerField,opField,observeField,issued,stepCommand,reply]

/-- The state-changing operation underlying one response. Worlds exclude
wire reads, spool allocation/delivery and cleanup. Attempt constructors
record genuine returns even on a refusal. -/
inductive SelectorDelta (e : Endpoint) (book : Book) : Book → World → World → Type where
  | unchanged : SelectorDelta e book book s s
  | configure (limits : Limits) : SelectorDelta e book (configure book limits) s s
  | cancel : SelectorDelta e book (attempted book) s s
  | mode (handle : NU8BatchOwner.Handle) (mode : Option Mode)
      (ran : NU8BatchOwner.setMode handle mode s = .ok () t) :
      SelectorDelta e book (attempted book) s t
  | receive (notice : Notice) (rank : Nat) (ran : receive book notice = .ok (next,rank)) :
      SelectorDelta e book next s s
  | detach (rank : Nat) (ran : detach book rank = .ok next) : SelectorDelta e book next s s
  | check (key : Owner) (x : Request) (budget : Nat) (status : Status)
      (ran : completeM (e.validators (book.current.generation + budget)) book key x s = .ok (next,status) t) :
      SelectorDelta e book next s t
  | publish (saved : Ticket) (budget : Nat) (result : Result)
      (ran : publishM (e.validators (book.current.generation + budget)) book saved s = .ok result t) :
      SelectorDelta e book result.book s t

/-- Source observations emitted by the selected worker on the exact call,
not inferred from a later book with the same active path. -/
structure SelectorObservations where
  check : Endpoint → NU8Selection.Session → Owner → Request → Nat → World → (Book × Status) → World → Prop
  publish : Endpoint → NU8Selection.Session → Ticket → Nat → World → Result → World → Prop

@[expose] def SelectorObservations.trivial : SelectorObservations :=
  ⟨fun _ _ _ _ _ _ _ _ => True, fun _ _ _ _ _ _ _ => True⟩

/-- An inactive arm cannot substitute for an entered validator or owner call:
even a noninstalling operation with equal book indices has a distinct tag. -/
@[no_expose] def SelectorCommand.passive (ss : NU8Selection.Session) (key : Owner) : SelectorCommand → Prop
  | .observe | .announce _ | .capacity _ | .plan | .inspect _ | .audit _ => True
  | .policy _ | .check .. => False
  | .receive n => ∃ status, Zcash.Experimental.NU8.Selection.receive ss.book n = .error status
  | .detach rank => ∃ status, Zcash.Experimental.NU8.Selection.detach ss.book rank = .error status
  | .cancel => ss.saved = none ∨ ∃ saved, ss.saved = some saved ∧ saved.owner ≠ key
  | .batchMode _ => ss.batch = none
  | .publish claim _ => ss.saved = none ∨
      ∃ saved, ss.saved = some saved ∧ (claim ≠ saved.owner ∨ ss.capacityRefused saved)

@[no_expose] def SelectorDelta.selected {e : Endpoint} {ss : NU8Selection.Session} {book : Book} {s t : World}
    (delta : SelectorDelta e ss.book book s t) (observations : SelectorObservations)
    (key : Owner) (command : SelectorCommand) (next : NU8Selection.Session) (notice : SelectorNotice) : Prop :=
  match delta with
  | .unchanged => key ≠ owner ss.book ∨ command.passive ss key
  | .configure limits => key = owner ss.book ∧ command = .policy limits
  | .cancel => key = owner ss.book ∧ command = .cancel ∧
      ∃ saved, ss.saved = some saved ∧ saved.owner = key
  | .mode handle setting _ => key = owner ss.book ∧ command = .batchMode setting ∧ ss.batch = some handle
  | .receive notice _ _ => key = owner ss.book ∧ command = .receive notice
  | .detach rank _ => key = owner ss.book ∧ command = .detach rank
  | .check k x budget status _ => key = owner ss.book ∧ k = key ∧
      command = .check x.rank x.block.source budget ∧ x.block = ⟨x.block.source,[]⟩ ∧
      next.saved = ss.saved ∧ notice.status = status ∧ notice.rank = some x.rank ∧
      observations.check e ss k x budget s (next.book,status) t
  | .publish saved budget result _ => key = owner ss.book ∧
      command = .publish saved.owner budget ∧ ss.saved = some saved ∧ ¬ ss.capacityRefused saved ∧
      next = {ss with book := result.book, saved := none} ∧
      notice.status = result.status ∧ notice.rank = some saved.rank ∧ notice.progress = result.progress ∧
      notice.committed = decide (result.status = .published) ∧
      observations.publish e ss saved budget s result t

/-- Only the three effectful arms request services; the session theorem
produces the check and replay dispatches from original-source contracts. -/
structure SelectorDispatch (e : Endpoint) (ss : NU8Selection.Session) (key : Owner)
    (s : World) (live : World → Prop) (command : SelectorCommand)
    (keep : Book → Prop := fun _ => True) (observations : SelectorObservations := .trivial) : Prop where
  before : keep ss.book
  configure : ∀ limits, keep (configure ss.book limits)
  attempted : keep (attempted ss.book)
  receive : ∀ notice next rank, receive ss.book notice = .ok (next,rank) → keep next
  detach : ∀ rank next, detach ss.book rank = .ok next → keep next
  check : ∀ rank source budget, command = .check rank source budget → key = owner ss.book →
    At (completeM (e.validators (ss.book.current.generation + budget)) ss.book key ⟨rank,⟨source,[]⟩⟩) s
      (fun r t => live t ∧ keep r.1 ∧ observations.check e ss key ⟨rank,⟨source,[]⟩⟩ budget s r t)
  publish : ∀ claim budget saved, command = .publish claim budget → key = owner ss.book →
    ss.saved = some saved → claim = saved.owner →
    ¬ ss.capacityRefused saved →
    At (publishM (e.validators (ss.book.current.generation + budget)) ss.book saved) s
      (fun r t => live t ∧ keep r.book ∧ observations.publish e ss saved budget s r t)
  mode : ∀ mode handle, command = .batchMode mode → key = owner ss.book → ss.batch = some handle →
    At (NU8BatchOwner.setMode handle mode) s (fun _ t => live t)

private theorem stepCommand_returns {e replay ss key full command s live keep observations}
    (initial : live s) (supply : SelectorDispatch e ss key s live command keep observations) :
    At (stepCommand e replay ss key full command) s
      (fun pair t => live t ∧ keep pair.1.book ∧
        ∃ delta : SelectorDelta e ss.book pair.1.book s t,
          delta.selected observations key command pair.1 (.ofResponse pair.2)) := by
  by_cases owned : key = owner ss.book
  · have notStale : ¬ key ≠ owner ss.book := fun h => h owned
    simp only [stepCommand,if_neg notStale]
    cases command with
    | observe | announce | capacity => apply At.pure; exact ⟨initial,supply.before,.unchanged,.inr trivial⟩
    | policy limits => apply At.pure; exact ⟨initial,supply.configure limits,.configure limits,owned,rfl⟩
    | receive notice =>
      cases ran : receive ss.book notice with
      | error status =>
        simp only [ran]; apply At.pure
        exact ⟨initial,supply.before,.unchanged,.inr ⟨status,ran⟩⟩
      | ok pair =>
        obtain ⟨next,rank⟩ := pair
        simp only [ran]; apply At.pure
        exact ⟨initial,supply.receive notice next rank ran,.receive notice rank ran,owned,rfl⟩
    | plan =>
      cases h : plan ss.book <;> (try simp only [h]) <;> apply At.pure <;>
        exact ⟨initial,supply.before,.unchanged,.inr trivial⟩
    | inspect rank =>
      cases h : findTip ss.book rank <;> (try simp only [h]) <;> apply At.pure <;>
        exact ⟨initial,supply.before,.unchanged,.inr trivial⟩
    | audit n => apply At.pure; exact ⟨initial,supply.before,.unchanged,.inr trivial⟩
    | detach rank =>
      unfold NU8Selection.detachResponse
      cases ran : detach ss.book rank with
      | error status =>
        simp only [ran]; apply At.pure
        exact ⟨initial,supply.before,.unchanged,.inr ⟨status,ran⟩⟩
      | ok next =>
        simp only [ran]; apply At.pure
        exact ⟨initial,supply.detach rank next ran,.detach rank ran,owned,rfl⟩
    | cancel =>
      cases found : ss.saved with
      | none =>
        simp only [found]; apply At.pure
        exact ⟨initial,supply.before,.unchanged,.inr (.inl found)⟩
      | some saved =>
        by_cases same : saved.owner = key
        · simp only [ite_eq_right (fun (h : saved.owner ≠ key) => h same)]
          apply At.pure; exact ⟨initial,supply.attempted,.cancel,owned,rfl,saved,found,same⟩
        · simp only [ite_eq_left same]; apply At.pure
          exact ⟨initial,supply.before,.unchanged,.inr (.inr ⟨saved,found,same⟩)⟩
    | batchMode mode =>
      cases handle : ss.batch with
      | none => apply At.pure; exact ⟨initial,supply.before,.unchanged,.inr handle⟩
      | some h =>
        simp only [handle]
        obtain ⟨⟨⟩,t,ran,alive⟩ := supply.mode mode h rfl owned handle
        exact ⟨reply (.batchMode mode) full {ss with book := attempted ss.book, saved := none, batch := some h}
          .checked,t,bind_run ran rfl,alive,supply.attempted,.mode h mode ran,owned,rfl,handle⟩
    | check rank source budget =>
      obtain ⟨⟨next,status⟩,t,ran,alive,kept,seen⟩ := supply.check rank source budget rfl owned
      apply (At.bind (p := fun pair w => pair = (next,status) ∧ w = t) ⟨_,t,ran,rfl,rfl⟩)
      rintro pair w ⟨rfl,rfl⟩
      apply At.pure
      exact ⟨alive,kept,.check key ⟨rank,⟨source,[]⟩⟩ budget status ran,owned,rfl,rfl,rfl,rfl,rfl,rfl,seen⟩
    | publish claim budget =>
      cases found : ss.saved with
      | none =>
        simp only [found]; apply At.pure
        exact ⟨initial,supply.before,.unchanged,.inr (.inl found)⟩
      | some saved =>
        by_cases same : claim = saved.owner
        · simp only [ite_eq_right (fun (h : claim ≠ saved.owner) => h same)]
          by_cases room : ss.capacityRefused saved
          · rw [ite_eq_left room]; apply At.pure
            exact ⟨initial,supply.before,.unchanged,.inr (.inr ⟨saved,found,.inr room⟩)⟩
          · rw [ite_eq_right room]
            obtain ⟨result,t,ran,alive,kept,seen⟩ := supply.publish claim budget saved rfl owned found same room
            exact ⟨NU8Selection.publishResponse ss saved.rank full result
              (NU8Selection.publicationPlan e.historical.execution ss.book saved budget result),
              t,bind_run ran rfl,alive,kept,.publish saved budget result ran,owned,
              congrArg (fun claim => SelectorCommand.publish claim budget) same,found,room,rfl,rfl,rfl,rfl,rfl,seen⟩
        · simp only [ite_eq_left same]; apply At.pure
          exact ⟨initial,supply.before,.unchanged,.inr (.inr ⟨saved,found,.inl same⟩)⟩
  · simp only [stepCommand,ite_eq_left owned]
    apply At.pure
    exact ⟨initial,supply.before,.unchanged,.inl owned⟩

/-- Exact world cuts of one completed line adapter invocation. The notice
is projected from the same internal reply returned by `operate` and
passed to `report`. -/
structure SelectorLineRun (e : Endpoint) (replay : NU8Prefix.Replay)
    (installed : IO.Ref NU8Selection.Session) (invocation width : Nat) (line : String)
    (key : Owner) (full : Bool) (command : SelectorCommand) (state : NU8Selection.Session)
    (s : World) (next : NU8Selection.Session) (z : World) (observations : SelectorObservations) where
  config : ExecutionConfig
  execution : e.historical.execution = some config
  wire : SelectorLine config line key full command
  entry : World
  spool : AttemptSpoolOpened e.attempts s entry
  terminal : World
  notice : SelectorNotice
  delta : SelectorDelta e state.book next.book entry terminal
  selected : delta.selected observations key command next notice
  installedAt : World
  written : (installed.set next : IO Unit) terminal = .ok () installedAt
  deliveredAt : World
  replied : SelectorReplied e replay invocation width state line entry next notice terminal installedAt deliveredAt
  closed : discardSpool e.attempts deliveredAt = .ok () z

private theorem SelectorLineRun.stepped {e replay installed invocation width line key full command state s next z observations}
    (run : SelectorLineRun e replay installed invocation width line key full command state s next z observations) :
    ∃ response : NU8Selection.Response, SelectorNotice.ofResponse response = run.notice ∧
      stepCommand e replay state key full command run.entry = .ok (next,response) run.terminal := by
  obtain ⟨response,notice,operated,_⟩ := run.replied
  exact ⟨response,notice,(operate_command run.execution run.wire) ▸ operated⟩

theorem SelectorLineRun.staleOwner {e replay installed invocation width line key full command state s next z observations}
    (run : SelectorLineRun e replay installed invocation width line key full command state s next z observations)
    (stale : key ≠ owner state.book) :
    next = state ∧ run.notice.status = .stale ∧ run.entry = run.terminal := by
  obtain ⟨response,notice,ran⟩ := run.stepped
  simp only [stepCommand,ite_eq_left stale] at ran
  obtain ⟨pair,sameWorld⟩ := EST.Out.ok.inj ran
  have same := Prod.mk.inj pair
  exact ⟨same.1.symm, (congrArg SelectorNotice.status notice).symm.trans (congrArg
    (fun r => (SelectorNotice.ofResponse r).status) same.2.symm),sameWorld⟩

theorem SelectorLineRun.staleTicket {e replay installed invocation width line key full claim budget state s next z observations}
    (run : SelectorLineRun e replay installed invocation width line key full (.publish claim budget) state s next z observations)
    (stale : state.saved = none ∨ ∃ saved, state.saved = some saved ∧ claim ≠ saved.owner) :
    next = state ∧ run.notice.status = .stale ∧ run.entry = run.terminal := by
  by_cases owned : key = owner state.book
  · obtain ⟨response,notice,ran⟩ := run.stepped
    have returned : (pure (reply (.publish claim budget) full state .stale) : IO _) run.entry =
        .ok (next,response) run.terminal := by
      rcases stale with missing | ⟨saved,found,wrong⟩
      · simpa only [stepCommand,ite_eq_right (not_not_intro owned),missing] using ran
      · simpa only [stepCommand,ite_eq_right (not_not_intro owned),found,ite_eq_left wrong] using ran
    obtain ⟨pair,sameWorld⟩ := EST.Out.ok.inj returned
    have same := Prod.mk.inj pair
    exact ⟨same.1.symm, (congrArg SelectorNotice.status notice).symm.trans (congrArg
      (fun r => (SelectorNotice.ofResponse r).status) same.2.symm),sameWorld⟩
  · exact run.staleOwner owned

theorem SelectorLineRun.planned {e replay installed invocation width line key full state s next z observations}
    (run : SelectorLineRun e replay installed invocation width line key full .plan state s next z observations)
    (owned : key = owner state.book) {saved : Ticket} (planned : plan state.book = .ok saved) :
    next = {state with saved := some saved} ∧ run.notice.status = .checked ∧
      run.notice.rank = some saved.rank ∧ run.entry = run.terminal := by
  obtain ⟨response,notice,ran⟩ := run.stepped
  simp only [stepCommand,ite_eq_right (not_not_intro owned),planned] at ran
  obtain ⟨pair,sameWorld⟩ := EST.Out.ok.inj ran
  have same := Prod.mk.inj pair
  exact ⟨same.1.symm, by simp only [← notice,← same.2]; rfl,
    by simp only [← notice,← same.2]; rfl,sameWorld⟩

private theorem SelectorDelta.enteredCheck {e : Endpoint} {state next : NU8Selection.Session} {book entry terminal}
    (delta : SelectorDelta e state.book book entry terminal) {observations key rank original budget notice}
    (selected : delta.selected observations key (.check rank original budget) next notice)
    (owned : key = owner state.book) :
    ∃ status, completeM (e.validators (state.book.current.generation + budget)) state.book key
      ⟨rank,⟨original,[]⟩⟩ entry = .ok (book,status) terminal ∧
      next.saved = state.saved ∧ notice.status = status ∧ notice.rank = some rank ∧
      observations.check e state key ⟨rank,⟨original,[]⟩⟩ budget entry (next.book,status) terminal := by
  cases delta with
  | unchanged =>
    exact (selected.elim (fun wrong => wrong owned) id).elim
  | check k x allowance status ran =>
    obtain ⟨_,rfl,command,candidate,saved,reported,reportedRank,seen⟩ := selected
    obtain ⟨sameRank,sameSource,rfl⟩ := SelectorCommand.check.inj command
    obtain ⟨xRank,block⟩ := x
    dsimp only at sameRank sameSource candidate ran reportedRank seen
    subst xRank
    rw [candidate,← sameSource] at ran seen
    exact ⟨status,ran,saved,reported,reportedRank,seen⟩
  | configure | cancel | mode | receive | detach | publish =>
    simp [SelectorDelta.selected] at selected

theorem SelectorLineRun.enteredCheck {e replay installed invocation width line key full rank original budget state s next z observations}
    (run : SelectorLineRun e replay installed invocation width line key full (.check rank original budget) state s next z observations)
    (owned : key = owner state.book) :
    ∃ status, completeM (e.validators (state.book.current.generation + budget)) state.book key
      ⟨rank,⟨original,[]⟩⟩ run.entry = .ok (next.book,status) run.terminal ∧
      next.saved = state.saved ∧ run.notice.status = status ∧ run.notice.rank = some rank ∧
      observations.check e state key ⟨rank,⟨original,[]⟩⟩ budget run.entry (next.book,status) run.terminal :=
  run.delta.enteredCheck run.selected owned

private theorem SelectorDelta.enteredPublish {e : Endpoint} {state next : NU8Selection.Session} {book entry terminal}
    (delta : SelectorDelta e state.book book entry terminal) {observations key claim budget notice}
    (selected : delta.selected observations key (.publish claim budget) next notice)
    {saved : Ticket} (owned : key = owner state.book) (found : state.saved = some saved)
    (matching : claim = saved.owner) (room : ¬ state.capacityRefused saved) :
    ∃ result, publishM (e.validators (state.book.current.generation + budget)) state.book saved entry = .ok result terminal ∧
      next = {state with book := result.book, saved := none} ∧
      notice.status = result.status ∧ notice.rank = some saved.rank ∧
      notice.progress = result.progress ∧ notice.committed = decide (result.status = .published) ∧
      observations.publish e state saved budget entry result terminal := by
  cases delta with
  | unchanged =>
    rcases selected with wrong | missing | ⟨other,known,wrong | refused⟩
    · exact (wrong owned).elim
    · simp [found] at missing
    · cases Option.some.inj (found.symm.trans known)
      exact (wrong matching).elim
    · cases Option.some.inj (found.symm.trans known)
      exact (room refused).elim
  | publish other allowance result ran =>
    obtain ⟨_,command,known,_,seen⟩ := selected
    cases Option.some.inj (found.symm.trans known)
    have same := (SelectorCommand.publish.inj command).2
    subst allowance
    exact ⟨result,ran,seen⟩
  | configure | cancel | mode | receive | detach | check =>
    simp [SelectorDelta.selected] at selected

/-- An entered publication carries its actual result, immutable report
and saved-ticket transition, with the selected source observation at the
same dispatch worlds. This includes a stopped private suffix. -/
theorem SelectorLineRun.enteredPublish {e replay installed invocation width line key full claim budget state s next z observations}
    (run : SelectorLineRun e replay installed invocation width line key full (.publish claim budget) state s next z observations)
    {saved : Ticket} (owned : key = owner state.book) (found : state.saved = some saved)
    (matching : claim = saved.owner) (room : ¬ state.capacityRefused saved) :
    ∃ result, publishM (e.validators (state.book.current.generation + budget)) state.book saved run.entry =
      .ok result run.terminal ∧
      next = {state with book := result.book, saved := none} ∧
      run.notice.status = result.status ∧ run.notice.rank = some saved.rank ∧
      run.notice.progress = result.progress ∧ run.notice.committed = decide (result.status = .published) ∧
      observations.publish e state saved budget run.entry result run.terminal :=
  run.delta.enteredPublish run.selected owned found matching room

/-- The current wire owner may resubmit a saved ticket from an older
nomination. The adapter clears that ticket, but `publishM` does no replay. -/
theorem SelectorLineRun.stalePlan {e replay installed invocation width line key full claim budget state s next z observations}
    (run : SelectorLineRun e replay installed invocation width line key full (.publish claim budget) state s next z observations)
    {saved : Ticket} (owned : key = owner state.book) (found : state.saved = some saved)
    (matching : claim = saved.owner) (room : ¬ state.capacityRefused saved)
    (stale : plan state.book ≠ .ok saved) :
    next = {state with saved := none} ∧ run.notice.status = .stale ∧ run.entry = run.terminal := by
  obtain ⟨result,ran,installed,status,_,_,_,_⟩ := run.enteredPublish owned found matching room
  have refused : publishM (e.validators (state.book.current.generation + budget)) state.book saved run.entry =
      .ok ⟨state.book,.stale,0⟩ run.entry := by
    unfold publishM
    cases chosen : nominate state.book with
    | error => rfl
    | ok tip =>
      have wrong : saved ≠ ticket state.book tip := by
        intro same
        exact stale (by simp [plan,chosen,same,Except.map])
      simp only [wrong,↓reduceIte]
      rfl
  obtain ⟨rfl,sameWorld⟩ := EST.Out.ok.inj (refused.symm.trans ran)
  exact ⟨installed,status,sameWorld⟩

/-- A stale original check context fails before entering a validator. -/
theorem SelectorLineRun.staleCheck {e replay installed invocation width line key full rank original budget state s next z observations}
    (run : SelectorLineRun e replay installed invocation width line key full (.check rank original budget) state s next z observations)
    (owned : key = owner state.book)
    (stale : checkedAt state.book key ⟨rank,⟨original,[]⟩⟩ = .error .stale) :
    next.book = state.book ∧ next.saved = state.saved ∧ run.notice.status = .stale ∧
      run.entry = run.terminal := by
  obtain ⟨status,ran,saved,reported,_,_⟩ := run.enteredCheck owned
  simp only [completeM,stale] at ran
  obtain ⟨pair,sameWorld⟩ := EST.Out.ok.inj ran
  have same := Prod.mk.inj pair
  exact ⟨same.1.symm,saved,reported.trans same.2.symm,sameWorld⟩

/-- The selected line runs at the actual spool allocation, installs only its
derived command result, delivers its measured report, then closes the spool. -/
theorem selector_serveLine {old modern action memo replay installed state invocation line width s config key full command}
    {live : World → Prop} {keep : Book → Prop} {observations : SelectorObservations}
    {post : NU8Selection.Session → World → Prop}
    (execution : old.execution = some config) (wire : SelectorLine config line key full command)
    (refs : NU8AttemptCapacity.References live) (initial : live s)
    (dispatch : ∀ attempts u, AttemptSpoolOpened attempts s u → live u →
      SelectorDispatch ⟨old,modern,action,attempts,memo⟩ state key u live command keep observations)
    (effects : ∀ attempts u, AttemptSpoolOpened attempts s u → live u →
      SelectorReportEffects ⟨old,modern,action,attempts,memo⟩ replay installed invocation width live
        state line u
        (fun next v => At (discardSpool attempts) v (fun _ z => post next z))) :
    At (NU8Selection.serveLine replay installed state old modern action id (fun _ => none) memo
      invocation width line) s (fun _ z => ∃ attempts next,
        Nonempty (SelectorLineRun ⟨old,modern,action,attempts,memo⟩ replay installed invocation width line
          key full command state s next z observations) ∧ keep next.book ∧ post next z) := by
  obtain ⟨file,t,opened,ht⟩ := refs.alloc (none : Option (Except IO.Error (IO.FS.Handle × System.FilePath))) s initial
  obtain ⟨stats,u,allocated,hu⟩ := refs.alloc ({} : Report.AttemptStats) t ht
  let attempts : Report.Attempts := ⟨file,stats,16 * 1024 * 1024⟩
  let e : Endpoint := ⟨old,modern,action,attempts,memo⟩
  have spool : AttemptSpoolOpened attempts s u := ⟨file,stats,t,opened,allocated,rfl⟩
  obtain ⟨⟨next,response⟩,v,operated,hv,kept,delta,selected⟩ := stepCommand_returns hu (dispatch attempts u spool hu)
  have didOperate := (operate_command (e := e) (replay := replay) execution wire) ▸ operated
  obtain ⟨⟨⟩,w,written,reported⟩ := effects attempts u spool hu next response v didOperate hv
  obtain ⟨⟨⟩,x,printed,dispose⟩ := reported
  obtain ⟨⟨⟩,z,clean,done⟩ := dispose
  refine ⟨(),z,?_,attempts,next,⟨⟨config,execution,wire,u,spool,v,.ofResponse response,delta,selected,
    w,written,x,⟨response,rfl,didOperate,printed⟩,clean⟩⟩,kept,done⟩
  unfold NU8Selection.serveLine Report.withAttempts
  apply bind_run opened
  change EST.bind (instMonadFinallyEIO._aux_1 _ (fun _ => discardSpool attempts)) _ t = _
  have finishCore : (do
      let fresh ← (IO.mkRef ({} : Report.AttemptStats) : IO _)
      discard <| Report.publishThenReport (do
        let result ← NU8Selection.operate replay state line old modern
          ⟨file,fresh,16 * 1024 * 1024⟩ id (fun _ => none) memo action
        installed.set result.1
        return result) fun (next,response) =>
          NU8Selection.report replay next response invocation width (some ⟨file,fresh,16 * 1024 * 1024⟩)
        : IO Unit) t = .ok () x := by
    refine bind_run allocated ?_
    unfold Report.publishThenReport
    have sealed : (do
        let pair ← NU8Selection.operate replay state line old modern attempts id (fun _ => none) memo action
        installed.set pair.1
        return pair : IO (NU8Selection.Session × NU8Selection.Response)) u = .ok (next,response) w := by
      exact bind_run didOperate (bind_run written rfl)
    apply bind_run
    · exact bind_run sealed (bind_run printed rfl)
    · rfl
  simp only [instMonadFinallyEIO._aux_1,EST.bind,finishCore,clean]
  rfl
open Zcash.Experimental.NU8.Acceptance in
/-- The selected local wrapper allocates its diagnostic cells even when a
pure source check rejects. No compatible-tree confirmation or selected
checker success is required on this early-return path. -/
theorem selector_prepare_local {old p action memo limit session q s live}
    {post : Except Failure (Ready q) → Prop}
    (room : q.input.job < limit) (localHash : p.scripts.pq.mode.localHash = true)
    (refs : NU8AttemptCapacity.References live)
    (run : ∀ (rows : IO.Ref (Array Json)) (extra : IO.Ref (List (String × Report.Document))) t,
      ModernStart s t → live t →
      NU8AttemptCapacity.RecordOutput live rows (some (modernRecorder rows extra)) →
      At (NU8AttemptCapacity.selectedWorker p action session rows (some (modernRecorder rows extra)) q)
        t (fun out u => live u ∧ post out))
    (initial : live s) :
    At (modernPreparation old p action memo limit session q) s (fun paired t => live t ∧ post paired.1) := by
  unfold modernPreparation NU8Selection.observedModernPrepare
  apply (captured (refs.allocOwned (#[] : Array Json) s initial)).bind
  intro rows s₁ ⟨first,ownsRows,live₁⟩
  apply (captured (refs.allocOwned ([] : List (String × Report.Document)) s₁ live₁)).bind
  intro extra s₂ ⟨second,ownsExtra,live₂⟩
  have cells : ModernCells s rows extra s₂ := ⟨s₁,first,second⟩
  have emit : NU8AttemptCapacity.RecordOutput live rows (some (modernRecorder rows extra)) := by
    intro row t ht
    exact (refs.write extra row.extra ownsExtra t ht).bind fun _ u hu =>
      refs.modify rows (·.push row.fields) ownsRows u hu
  apply At.bind (p := fun out t => live t ∧ post out)
  · simp only [NU8Selection.validators,Nat.not_le_of_lt room,↓reduceIte,localHash]
    exact run rows extra s₂ ⟨rows,extra,cells⟩ live₂ emit
  · intro result s₃ ⟨live₃,selected⟩
    apply (refs.read rows s₃ live₃).bind
    intro seen s₄ live₄
    apply (refs.read extra s₄ live₄).bind
    intro detail s₅ live₅
    exact At.pure ⟨live₅,selected⟩
end Zcash.Runtime.NU8Capacity.Selection
