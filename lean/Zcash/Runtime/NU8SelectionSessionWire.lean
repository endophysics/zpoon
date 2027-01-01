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

/-- The continuation is allowed to provide the reference write and the
actual report sink on this immutable operation result. It cannot provide
an `operate`/`serveLine` return or choose its response. -/
@[no_expose] def SelectorReportEffects (e : Endpoint) (replay : NU8Prefix.Replay)
    (installed : IO.Ref NU8Selection.Session) (invocation width : Nat) (live : World → Prop)
    (post : NU8Selection.Session → SelectorNotice → World → World → Prop) : Prop :=
  ∀ (next : NU8Selection.Session) (response : NU8Selection.Response) t, live t →
    At (installed.set next : IO Unit) t fun _ u =>
      At (NU8Selection.report replay next response invocation width (some e.attempts)) u fun _ v =>
        post next (.ofResponse response) t v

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
inductive SelectorDelta (e : Endpoint) (book : Book) : Book → World → World → Prop where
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

/-- Only the three effectful arms request services; the session theorem
produces the check and replay dispatches from original-source contracts. -/
structure SelectorDispatch (e : Endpoint) (ss : NU8Selection.Session) (key : Owner)
    (s : World) (live : World → Prop) (command : SelectorCommand)
    (keep : Book → Prop := fun _ => True) : Prop where
  before : keep ss.book
  configure : ∀ limits, keep (configure ss.book limits)
  attempted : keep (attempted ss.book)
  receive : ∀ notice next rank, receive ss.book notice = .ok (next,rank) → keep next
  detach : ∀ rank next, detach ss.book rank = .ok next → keep next
  check : ∀ rank source budget, command = .check rank source budget → key = owner ss.book →
    At (completeM (e.validators (ss.book.current.generation + budget)) ss.book key ⟨rank,⟨source,[]⟩⟩) s
      (fun r t => live t ∧ keep r.1)
  publish : ∀ claim budget saved, command = .publish claim budget → key = owner ss.book →
    ss.saved = some saved → claim = saved.owner →
    ¬ ss.capacityRefused saved →
    At (publishM (e.validators (ss.book.current.generation + budget)) ss.book saved) s
      (fun r t => live t ∧ keep r.book)
  mode : ∀ mode handle, command = .batchMode mode → key = owner ss.book → ss.batch = some handle →
    At (NU8BatchOwner.setMode handle mode) s (fun _ t => live t)

private theorem stepCommand_returns {e replay ss key full command s live keep}
    (initial : live s) (supply : SelectorDispatch e ss key s live command keep) :
    At (stepCommand e replay ss key full command) s
      (fun pair t => live t ∧ SelectorDelta e ss.book pair.1.book s t ∧ keep pair.1.book) := by
  by_cases owned : key = owner ss.book
  · have notStale : ¬ key ≠ owner ss.book := fun h => h owned
    simp only [stepCommand,if_neg notStale]
    cases command with
    | observe | announce | capacity => apply At.pure; exact ⟨initial,.unchanged,supply.before⟩
    | policy limits => apply At.pure; exact ⟨initial,.configure limits,supply.configure limits⟩
    | receive notice =>
      cases ran : receive ss.book notice with
      | error status => simp only [ran]; apply At.pure; exact ⟨initial,.unchanged,supply.before⟩
      | ok pair =>
        obtain ⟨next,rank⟩ := pair
        simp only [ran]
        apply At.pure
        exact ⟨initial,.receive notice rank ran,supply.receive notice next rank ran⟩
    | plan =>
      cases h : plan ss.book <;> (try simp only [h]) <;> apply At.pure <;> exact ⟨initial,.unchanged,supply.before⟩
    | inspect rank =>
      cases h : findTip ss.book rank <;> (try simp only [h]) <;> apply At.pure <;> exact ⟨initial,.unchanged,supply.before⟩
    | audit n => apply At.pure; exact ⟨initial,.unchanged,supply.before⟩
    | detach rank =>
      unfold NU8Selection.detachResponse
      cases ran : detach ss.book rank with
      | error status => simp only [ran]; apply At.pure; exact ⟨initial,.unchanged,supply.before⟩
      | ok next => simp only [ran]; apply At.pure; exact ⟨initial,.detach rank ran,supply.detach rank next ran⟩
    | cancel =>
      cases found : ss.saved with
      | none => simp only [found]; apply At.pure; exact ⟨initial,.unchanged,supply.before⟩
      | some saved =>
        by_cases same : saved.owner = key
        · simp only [ite_eq_right (fun (h : saved.owner ≠ key) => h same)]
          apply At.pure; exact ⟨initial,.cancel,supply.attempted⟩
        · simp only [ite_eq_left same]; apply At.pure; exact ⟨initial,.unchanged,supply.before⟩
    | batchMode mode =>
      cases handle : ss.batch with
      | none => apply At.pure; exact ⟨initial,.unchanged,supply.before⟩
      | some h =>
        simp only [handle]
        obtain ⟨⟨⟩,t,ran,alive⟩ := supply.mode mode h rfl owned handle
        exact ⟨reply (.batchMode mode) full {ss with book := attempted ss.book, saved := none, batch := some h}
          .checked,t,bind_run ran rfl,alive,.mode h mode ran,supply.attempted⟩
    | check rank source budget =>
      obtain ⟨⟨next,status⟩,t,ran,alive,kept⟩ := supply.check rank source budget rfl owned
      apply (At.bind (p := fun pair w => pair = (next,status) ∧ w = t) ⟨_,t,ran,rfl,rfl⟩)
      rintro pair w ⟨rfl,rfl⟩
      apply At.pure
      exact ⟨alive,.check key ⟨rank,⟨source,[]⟩⟩ budget status ran,kept⟩
    | publish claim budget =>
      cases found : ss.saved with
      | none => simp only [found]; apply At.pure; exact ⟨initial,.unchanged,supply.before⟩
      | some saved =>
        by_cases same : claim = saved.owner
        · simp only [ite_eq_right (fun (h : claim ≠ saved.owner) => h same)]
          by_cases room : ss.capacityRefused saved
          · rw [ite_eq_left room]; apply At.pure; exact ⟨initial,.unchanged,supply.before⟩
          · rw [ite_eq_right room]
            obtain ⟨result,t,ran,alive,kept⟩ := supply.publish claim budget saved rfl owned found same room
            exact ⟨NU8Selection.publishResponse ss saved.rank full result
              (NU8Selection.publicationPlan e.historical.execution ss.book saved budget result),
              t,bind_run ran rfl,alive,.publish saved budget result ran,kept⟩
        · simp only [ite_eq_left same]; apply At.pure; exact ⟨initial,.unchanged,supply.before⟩
  · simp only [stepCommand,ite_eq_left owned]
    apply At.pure
    exact ⟨initial,.unchanged,supply.before⟩

/-- The selected line runs at the actual spool allocation, installs only its
derived command result, delivers its measured report, then closes the
spool. The last callback is indexed by actual command and report returns. -/
theorem selector_serveLine {old modern action memo replay installed state invocation line width s config key full command}
    {live : World → Prop} {keep : Book → Prop}
    {post : Endpoint → World → NU8Selection.Session → SelectorNotice → World → World → Prop}
    (execution : old.execution = some config) (wire : SelectorLine config line key full command)
    (refs : NU8AttemptCapacity.References live) (initial : live s)
    (dispatch : ∀ attempts u, AttemptSpoolOpened attempts s u → live u →
      SelectorDispatch ⟨old,modern,action,attempts,memo⟩ state key u live command keep)
    (effects : ∀ attempts u, AttemptSpoolOpened attempts s u → live u →
      SelectorReportEffects ⟨old,modern,action,attempts,memo⟩ replay installed invocation width live
        (fun next response t v => SelectorDelta ⟨old,modern,action,attempts,memo⟩ state.book next.book u t →
          At (discardSpool attempts) v (fun _ z =>
            post ⟨old,modern,action,attempts,memo⟩ u next response t z))) :
    At (NU8Selection.serveLine replay installed state old modern action id (fun _ => none) memo
      invocation width line) s (fun _ z => ∃ attempts u next response t, AttemptSpoolOpened attempts s u ∧
        SelectorDelta ⟨old,modern,action,attempts,memo⟩ state.book next.book u t ∧
        keep next.book ∧ post ⟨old,modern,action,attempts,memo⟩ u next response t z) := by
  obtain ⟨file,t,opened,ht⟩ := refs.alloc (none : Option (Except IO.Error (IO.FS.Handle × System.FilePath))) s initial
  obtain ⟨stats,u,allocated,hu⟩ := refs.alloc ({} : Report.AttemptStats) t ht
  let attempts : Report.Attempts := ⟨file,stats,16 * 1024 * 1024⟩
  let e : Endpoint := ⟨old,modern,action,attempts,memo⟩
  have spool : AttemptSpoolOpened attempts s u := ⟨file,stats,t,opened,allocated,rfl⟩
  obtain ⟨⟨next,response⟩,v,operated,hv,delta,kept⟩ := stepCommand_returns hu (dispatch attempts u spool hu)
  have didOperate := (operate_command (e := e) (replay := replay) execution wire) ▸ operated
  obtain ⟨_,w,written,reported⟩ := effects attempts u spool hu next response v hv
  obtain ⟨_,x,printed,dispose⟩ := reported
  obtain ⟨⟨⟩,z,clean,done⟩ := dispose delta
  refine ⟨(),z,?_,attempts,u,next,_,v,spool,delta,kept,done⟩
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
