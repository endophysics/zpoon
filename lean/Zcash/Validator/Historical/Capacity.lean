import Zcash.Validator.Historical.AttemptStorage
import Zcash.Validator.Historical.DecisionDomain

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical
open WorkerReplay WorkerPublication WorkerAttempt WorkerDocument WorkerAuthorization
open Zcash.Runtime.Report
open Zcash.Runtime.ReportRefinement (fragmentBytes)

local macro "historical%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
local macro "unfoldHistorical " n:ident : tactic => do
  let id := Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
  `(tactic| unfold $id:ident)
local macro "sessionPrivate%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical.FacadeSession 0) ++
    `Zcash.Validator.Historical.Proofs ++ n.getId)
local notation "handleCell" => (historical% Handle.cell)
local notation "handleKey" => (historical% Handle.key)
local macro "original " x:term:max : term =>
  `(BranchProbe.LocalSource.candidate ($x).source)

private abbrev checker (i : Index) (budget : Nat) :=
  attemptWith i.provider (i.generation + budget) (configured i.provider false false)

private abbrev CheckAnswer (i : Index) (x : Submission) (path : Path) :=
  Except Failure (Checked (parentController i path) (original x))

private abbrev CheckStart (i : Index) (x : Submission) (budget : Nat) :=
  fun s spool failed ctx t =>
    Started s i.provider i.invocation [i.generation,i.revision] (checkWith x budget) spool failed ctx t

private abbrev checkAnswer (h : Handle) (x : Submission) (budget : Nat)
    (next : SelectionProbe.Session) (step : SelectionProbe.Transition) (saved : Bool) : Except Error Retained :=
  if saved then (historical% checkResult) h x budget next step
  else .error (.operational .spool "mandatory spool")

/-- Lift the concrete check and its chosen book through the actual handle,
spool cleanup and optional delivery. Only the branch-specific registry and
footprint need to be established at the sealed cut. -/
private theorem validateAt {memory sdk root h i s x path budget}
    {post : Except Error Retained → Index → Prop}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (finalize : Finalize memory s h i (checkWith x budget))
    (reached : ∀ live, SelectedAt i live →
      ∀ start spool failed ctx t, CommandLock memory h s start → CheckStart i x budget start spool failed ctx t →
      At (TypedSelection.runSealed i.provider ctx spool failed i.run (checkWith x budget)) t
        (fun sealed _ => ∃ next,
          (selectedInstall i.book.current (some i.run) sealed.1 sealed.2).selection = some next ∧
          ∀ output, let j := indexOf (finishCommand live (checkWith x budget) ctx sealed.1 sealed.2 output) next
            Registry sdk root j ∧ post (checkAnswer h x budget next sealed.1 sealed.2) j)) :
    At (validate h x budget) s (fun out t => ∃ j, LiveAt memory sdk root h j t ∧ post out j) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  have old : SelectedAt i live := ⟨coordinates,session,controller⟩
  have provider : i.provider = RawLive.provider live := congrArg Index.provider coordinates
  have invocation : i.invocation = RawLive.invocation live := congrArg Index.invocation coordinates
  unfold validate
  unfoldHistorical checkInput
  refine (withLive_entry (post := fun out _ t => ∃ j, LiveAt memory sdk root h j t ∧ post out j)
    cell session ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u locked ready
  obtain ⟨v,key,transfer⟩ := memory.sameKey (handleKey h) ready
  have owned : (historical% owns) h i.book x u = .ok true v := by
    unfoldHistorical owns
    have ptr : ((handleKey h).ptrEq ((historical% Submission.key) x) : IO Bool) u = .ok true v := by
      rw [received.key]; exact lifted key
    simp only [received.generation,received.revision,bindIO,EST.bind,ptr,beq_self_eq_true,
      Index.generation,Index.revision,pureIO,Bool.and_self]
  apply bind_at owned
  simp only [↓reduceIte,List.isEmpty_nil,Bool.not_true]
  unfoldHistorical checked
  let meaning := fun (pair : RawLive × Except Error Retained) => ∃ j,
    SelectedAt j pair.1 ∧ j.provider = i.provider ∧ Registry sdk root j ∧ post pair.2 j
  refine (perform_at (m := (handleCell h).mutex) (post := meaning) (memory.available_of transfer ready)
    controller (command := checkWith x budget)
    (answer := fun _ next step saved _ => checkAnswer h x budget next step saved) ?_).weaken ?_
  · intro spool failed ctx t started
    have physical : CheckStart i x budget v spool failed ctx t := by
      simpa only [CheckStart,provider,invocation] using started
    have held := locked.compared key transfer
    obtain ⟨sealed,w,ran,next,chosen,result⟩ := reached live old v spool failed ctx t held physical
    obtain ⟨output,service⟩ := finalize v spool failed ctx t
      (SelectedLock.compared cell old locked key transfer) physical sealed w ran
    have side := chosen
    rw [← controller,← session] at side
    exact ⟨sealed,w,by simpa only [provider] using ran,output,service,next,side,_,
      finishCoordinates (command := checkWith x budget) (context := ctx) (output := output) side,
      provider.symm,result output⟩
  · rintro ⟨after,out⟩ _ ⟨held,j,selected,same,registry,cert⟩
    exact ⟨held,fun _ stored _ => ⟨j,(sessionPrivate% LiveAt.mk) ⟨after,stored,selected⟩
      (same.symm ▸ current.selection) registry,cert⟩⟩

private def checkDecision (i : Index) (x : Submission) (path : Path) (ctx : AttemptContext)
    (ok : Checked (parentController i path) (original x)) : List ByteArray :=
  (SelectionDecisionTrace.canonical i.book.current (historicalOutcome ctx.invocation ctx.owner ctx.operation)
    (TypedSelection.retained i.run x.rank ok)).fragments

/-- Adequate reservations for the original source check and primitive access
at its two ordered mandatory spool positions. The budget counts attempts,
not bytes; requiring a positive budget is separate from this host supply. -/
def BudgetCheckHost (memory : Memory) (entry : World) (sdk : Deployment) (h : Handle) (i : Index) (x : Submission)
    (path : Path) (child : State) (source : Valid sdk path.state x.source child) (budget : Nat) : Prop :=
  ∀ s spool failed ctx t, CommandLock memory h entry s → CheckStart i x budget s spool failed ctx t →
    ∀ selected : BranchProbe.LocalSource.StartupSelection sdk i.provider,
    let quote := LocalHistory.checkMeasurement (c := parentController i path) false selected source
    let rows := quote.rows ctx (checkDecision i x path ctx)
    let attempt := AttemptTrace.canonical ctx (parentController i path) (original x) (.ok quote.checked)
    ∃ (live : LocalPhase → ReplayState) (job : Nat) (capacity : LocalDelivery.Capacity)
      (_ : LocalDelivery.Host i.provider live),
      (quote.need ctx (checkDecision i x path ctx)).Covers capacity ∧
      LocalLive (LocalDelivery.TreeFunded i.provider live) capacity.spool .ready (parentController i path)
        [original x] job 0 t ∧
      ∀ u, LocalDelivery.TreeFunded i.provider live (.checked (original x)) (parentController i path) [] (job + 1) 0 u →
        (∃ cursor, RowHost spool failed u 0 (attemptDocumentBytes attempt) cursor) ∧
        ∀ v, persistPublication spool failed (attemptDocument ctx (parentController i path) (original x)
          (.ok quote.checked)) u = .ok true v →
          ∃ cursor, RowHost spool failed v (attemptDocumentBytes attempt) (fragmentBytes rows.decision) cursor

/-- The measured remainder of the same reservation, after accounting for
retained backing, mandatory rows and the exact single source occurrence. -/
def CheckBalance (i : Index) (x : Submission) (path : Path) {child : State}
    (sdk : Deployment) (source : Valid sdk path.state x.source child)
    (selected : BranchProbe.LocalSource.StartupSelection sdk i.provider) (ctx : AttemptContext)
    (capacity remainder : LocalDelivery.Capacity) : Prop :=
  let quote := LocalHistory.checkMeasurement (c := parentController i path) false selected source
  let rows := quote.rows ctx (checkDecision i x path ctx)
  LocalHistory.Debit [LocalDelivery.occurrenceCapacity quote.plan]
    (capacity.spend (LocalHistory.commandOverhead (LocalDelivery.pathBacking path) 0 (rows.quota 0)))
    1 [] remainder

/-- The successful call retains the exact original on its represented
parent, leaves the installed path unchanged, and consumes one occurrence
of its measured reservation regardless of the surplus attempt budget. -/
structure BudgetValidatedAt (sdk : Deployment) (h : Handle) (i j : Index) (x : Submission)
    (path : Path) (child : State) (budget : Nat) (r : Retained) : Prop where
  rank : r.rank = x.rank
  parent : r.parent = some x.parent
  bytes : r.source = some x.source
  state : r.state = child
  active : j.book.current.active = i.book.current.active
  provider : j.provider = i.provider
  activeRank : j.rank = i.rank
  notices : j.book.notices = i.book.notices
  limits : j.book.limits = i.book.limits
  refusals : j.book.refusals = i.book.refusals
  nomination : j.nomination = i.nomination
  saved : j.run.saved = i.run.saved
  generation : j.generation = i.generation + 1
  revision : j.revision = i.revision + 1
  source : Valid sdk path.state x.source child
  retained : ∃ edge nextPath,
    RetainedAt h j r nextPath ∧ nextPath.records = edge :: path.records ∧ edge.before = path.state ∧
    edge.source = x.source ∧ edge.after = child ∧ Evidence j.provider edge ∧
    j.provider.wireJobs (edge.result.receipts.map (·.job)) = [] ∧ j.book.tips = ⟨x.rank,nextPath⟩ :: i.book.tips ∧
    ∃ (selected : BranchProbe.LocalSource.StartupSelection sdk i.provider) (s t u w : World)
      (spool : Attempts) (failed : IO.Ref Bool) (ctx : AttemptContext) (capacity remainder : LocalDelivery.Capacity)
      (live : LocalPhase → ReplayState) (job : Nat),
      let quote := LocalHistory.checkMeasurement (c := parentController i path) false selected source
      CheckStart i x budget s spool failed ctx t ∧
      (quote.need ctx (checkDecision i x path ctx)).Covers capacity ∧
      LocalLive (LocalDelivery.TreeFunded i.provider live) capacity.spool .ready (parentController i path)
        [original x] job 0 t ∧
      checker i budget (parentController i path) (original x) t = .ok (.ok quote.checked) u ∧
      TypedSelection.runSealed i.provider ctx spool failed i.run (checkWith x budget) t =
        .ok (TypedSelection.retained i.run x.rank quote.checked,true) w ∧
      edge = recorded quote.checked ∧ CheckBalance i x path sdk source selected ctx capacity remainder
  delivery : ∃ delivery, ReportedAt i j (checkWith x budget) false 0 delivery

private theorem prependChecked {sdk root i j} {x : Submission} {path : Path} {child : State}
    {ok : Checked (parentController i path) (original x)} (registry : Registry sdk root i)
    (parent : Selection.findTip i.book x.parent = some ⟨x.parent,path⟩)
    (pending : Selection.findTip i.book x.rank = none) (position : x.rank ≤ i.book.notices.length)
    (provider : j.provider = i.provider) (active : j.book.current.active = i.book.current.active)
    (tips : j.book.tips = ⟨x.rank,(Branch.install ok).active⟩ :: i.book.tips)
    (notices : j.book.notices = i.book.notices) (source : Valid sdk path.state x.source child)
    (state : (Branch.install ok).active.state = child) (observed : Evidence i.provider (recorded ok)) :
    Registry sdk root j := by
  have before := registry.tips _ (findTip_member parent)
  have suffix : Suffix path [recorded ok] (Branch.install ok).active := Suffix.next .here
  have next : CheckedPath sdk i.provider root (Branch.install ok).active := by
    refine ⟨before.source.extend suffix ?_,?_⟩
    · intro e mem
      rcases List.mem_singleton.mp mem with rfl
      change Valid sdk path.state x.source (Branch.install ok).active.state
      rw [state]
      exact source
    · intro e mem
      change e ∈ recorded ok :: path.records at mem
      rcases List.mem_cons.mp mem with rfl | earlier
      · exact observed
      · exact before.observed e earlier
  have absent : ∀ t ∈ i.book.tips, t.rank ≠ x.rank := by
    intro tip mem eq
    exact (List.find?_eq_none.mp pending tip mem) (by simp [eq])
  refine ⟨registry.invariant,registry.work,?_,?_,?_,?_,?_⟩
  · rw [active,provider]; exact registry.active
  · rw [tips,provider]
    intro tip mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact next
    · exact registry.tips tip earlier
  · rw [tips,notices]
    intro tip mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact position
    · exact registry.bounded tip earlier
  · rw [tips]
    intro a ha b hb rankEq
    rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · exact False.elim (absent b hb rankEq.symm)
    · exact False.elim (absent a ha rankEq)
    · exact registry.unique a ha b hb rankEq
  · rw [notices]; exact registry.noticeRanks

/-- Source completeness of the real `validate h x budget` for any positive
attempt allowance, with the exact returned owner, token and measured balance. -/
theorem validate_positive_budget {memory sdk root h i s x path child budget}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (positive : 0 < budget) (source : Valid sdk path.state x.source child)
    (host : BudgetCheckHost memory s sdk h i x path child source budget)
    (finalize : Finalize memory s h i (checkWith x budget)) :
    At (validate h x budget) s (fun out t => ∃ r j,
      out = .ok r ∧ LiveAt memory sdk root h j t ∧ BudgetValidatedAt sdk h i j x path child budget r) := by
  obtain ⟨selected⟩ := current.selection
  refine (validateAt (post := fun out j => ∃ r, out = .ok r ∧ BudgetValidatedAt sdk h i j x path child budget r)
    current received finalize ?_).weaken ?_
  · intro live old v spool failed ctx t held started
    obtain ⟨liveTree,job,capacity,services,funded,initial,spooling⟩ := host v spool failed ctx t held started selected
    let quote := LocalHistory.checkMeasurement (c := parentController i path) false selected source
    have room : (parentController i path).generation < i.generation + budget := Nat.lt_add_of_pos_right positive
    obtain ⟨_,u,attempt,rfl,ready,state,_,wire,observed,fit,remainder,debit⟩ :=
      LocalHistory.one_attempt selected services quote funded initial room
    obtain ⟨⟨cursor,first⟩,second⟩ := spooling u ready
    let firstBytes := attemptDocumentBytes (AttemptTrace.canonical ctx (parentController i path) (original x) (.ok quote.checked))
    have firstCharge : charge 0 firstBytes = firstBytes := by simp [charge,separatorBytes]
    have fits : charge firstBytes (fragmentBytes (checkDecision i x path ctx quote.checked)) ≤ capacity.spool := by
      change charge (charge 0 firstBytes) _ ≤ capacity.spool at fit
      rwa [firstCharge] at fit
    have put : TypedSelection.CheckStorage ctx spool failed i.run x.rank quote.checked u capacity.spool := by
      refine ⟨⟨cursor,?_,first⟩,?_⟩
      · rw [firstCharge]
        exact (Nat.le_add_right _ _).trans fits
      · intro w stored
        obtain ⟨atCursor,physical⟩ := second w stored
        exact ⟨atCursor,fits,physical⟩
    obtain ⟨w,sealed⟩ := TypedSelection.checked_at (budget := some budget) (checkedContext received) attempt put
    let step := TypedSelection.retained i.run x.rank quote.checked
    let nextPath := (Branch.install quote.checked).active
    let next : SelectionProbe.Session := {i.run with book := {i.book with
      current := Branch.retire i.book.current, revision := i.revision + 1,
      tips := ⟨x.rank,nextPath⟩ :: i.book.tips}}
    refine ⟨(step,true),w,sealed,next,rfl,?_⟩
    intro output
    let j := indexOf (finishCommand live (checkWith x budget) ctx step true output) next
    have same : j.provider = i.provider := (congrArg Index.provider old.1).symm
    have hit : Selection.findTip j.book x.rank = some ⟨x.rank,nextPath⟩ := by
      simp [j,indexOf,next,Selection.findTip]
    have parentEq : (j.book.notices.lookup x.rank).map (·.parent) = some x.parent := by
      change (i.book.notices.lookup x.rank).map (·.parent) = _
      obtain ⟨_,registered,_⟩ := received.registered
      rw [registered]; rfl
    let r : Retained := (historical% Retained.mk) (handleKey h) x.rank nextPath.state (some x.source) (some x.parent)
    have readBack : (historical% atRank) h j.book x.rank = .ok r := by
      unfoldHistorical atRank
      simp [hit,parentEq,r,pure,Except.pure,nextPath,Branch.install,BranchProbe.LocalSource.candidate]
    have reg := prependChecked current.registry received.parent received.pending received.position
      same (show j.book.current.active = i.book.current.active from rfl)
      (show j.book.tips = ⟨x.rank,nextPath⟩ :: i.book.tips from rfl) rfl source state observed
    have chosen := finishCoordinates (command := checkWith x budget) (context := ctx) (output := output)
      (acknowledgedSelection (live := live) (show step.next = some next from rfl))
    obtain ⟨_,_,_,_,_,_,ctxEq⟩ := started.allocated
    have report := finishReported old chosen (congrArg AttemptContext.operation ctxEq) (congrArg AttemptContext.invocation ctxEq)
    refine ⟨reg,r,?_,⟨rfl,rfl,rfl,state,rfl,same,(congrArg Index.rank old.1).symm,rfl,rfl,rfl,
      (congrArg Index.nomination old.1).symm,rfl,rfl,rfl,source,?_,outputDelivery output,report⟩⟩
    · change (historical% checkResult) h x budget next step = .ok r
      unfoldHistorical checkResult
      exact readBack
    · exact ⟨recorded quote.checked,nextPath,(sessionPrivate% RetainedAt.mk) rfl hit rfl rfl parentEq.symm,
        rfl,rfl,rfl,state,same.symm ▸ observed,same.symm ▸ wire,rfl,
        selected,v,t,u,w,spool,failed,ctx,capacity,remainder,liveTree,job,
        started,funded,initial,attempt,sealed,rfl,debit⟩
  · rintro _ _ ⟨j,live,r,out,validated⟩
    exact ⟨r,j,out,live,validated⟩

private def attemptedStep (i : Index) (x : Submission) {path : Path} : CheckAnswer i x path → SelectionProbe.Transition
  | .ok ok => TypedSelection.retained i.run x.rank ok
  | .error f => TypedSelection.refused i.run x.rank f

private abbrev decisionRow (i : Index) (ctx : AttemptContext) :=
  selectionEvidence i.book.current (some i.run) ctx.operation
    (historicalOutcome ctx.invocation ctx.owner ctx.operation)

private theorem decisionRequired {i x ctx path} (answer : CheckAnswer i x path) :
    ∃ row, decisionRow i ctx (attemptedStep i x answer) = some row := by
  cases answer <;> simp [attemptedStep,decisionRow,selectionEvidence,TypedSelection.refused,
    TypedSelection.retained,Branch.retire,bne]

private theorem deniedSeal {i h x path budget stage ctx spool failed t u}
    (received : ReceivedAt h i x path) {answer : CheckAnswer i x path}
    (ran : checker i budget (parentController i path) (original x) t = .ok answer u)
    (classify : ∀ f, answer = .error f → Selection.classify f ≠ .stale ∧ Selection.classify f ≠ .checked)
    (rows : CheckDeniedRows stage i x path answer ctx spool failed u) :
    ∃ step w, TypedSelection.runSealed i.provider ctx spool failed i.run (checkWith x budget) t = .ok (step,false) w ∧
      step.progress = 0 ∧
      (step.next.map (·.book.current)).getD i.book.current = Branch.retire i.book.current ∧
      CheckStorageTrace stage i x path answer ctx spool failed u w := by
  have execute {v} {ans : CheckAnswer i x path}
      (kind : ∀ f, ans = .error f → Selection.classify f ≠ .stale ∧ Selection.classify f ≠ .checked)
      (stored : persistAttempt ctx spool failed (checker i budget) (parentController i path) (original x) t = .ok ans v) :
      TypedSelection.execute i.provider ctx spool failed i.run (checkWith x budget) t = .ok (attemptedStep i x ans) v := by
    cases ans with
    | ok ok => exact TypedSelection.execute_check (budget := some budget) (checkedContext received) stored
    | error f =>
      obtain ⟨notStale,notChecked⟩ := kind f rfl
      exact TypedSelection.execute_check_stopped (budget := some budget) (checkedContext received) notStale notChecked stored
  cases stage with
  | attempt =>
    obtain ⟨_,_,marked,diagnosed,w,read,append,mark,diagnose,flag⟩ := rows
    have wrote : persistPublication spool failed (attemptDocument ctx (parentController i path) (original x) answer) u =
        .ok false marked := by
      simp [persistPublication,bindIO,EST.bind,read,append,mark,pureIO]
    have stored : persistAttempt ctx spool failed (checker i budget) (parentController i path) (original x) t =
        .ok (.error .spool) diagnosed := by
      simp only [persistAttempt,bindIO,EST.bind,ran,wrote,Bool.false_eq_true,↓reduceIte,pureIO]
      change (match (ctx.failedAttempt.set (some (LocalHistory.deniedAttemptDocument ctx (parentController i path)
        (original x) answer)) : IO Unit) marked with
        | .ok _ w => EST.Out.ok (Except.error Failure.spool) w
        | .error e w => EST.Out.error e w) = _
      rw [diagnose]
    have executed := execute (fun _ eq => by cases eq; exact ⟨by decide,by decide⟩) stored
    obtain ⟨row,decision⟩ := decisionRequired (i := i) (x := x) (ctx := ctx) (path := path) (.error .spool)
    refine ⟨attemptedStep i x (path := path) (.error .spool),w,?_,rfl,rfl,marked,diagnosed,wrote,diagnose,flag⟩
    simp only [TypedSelection.runSealed, sealSelected, persistPublication, bindIO, EST.bind,
      executed, decision, flag, ↓reduceIte, pureIO]
  | decision =>
    let trace := AttemptTrace.canonical ctx (parentController i path) (original x) answer
    obtain ⟨⟨cursor,first⟩,second⟩ := rows
    obtain ⟨v,stored⟩ := (show RowPrimitives spool failed _ u 0 (attemptDocumentBytes trace) cursor from
      ⟨le_rfl,first⟩).record (fun z _ => attemptDocument_append (trace := trace) z)
    have executed := execute classify (persistAttempt_at ran stored)
    obtain ⟨row,decision⟩ := decisionRequired (ctx := ctx) answer
    have sameRow : ∀ row', decisionRow i ctx (attemptedStep i x answer) = some row' → DecisionDenied spool failed row' v :=
      second v stored
    obtain ⟨w,denied⟩ := (sameRow row decision).returned
    refine ⟨attemptedStep i x answer,w,?_,?_,?_,v,row,stored,?_,denied⟩
    · simp only [TypedSelection.runSealed, sealSelected, bindIO, EST.bind, executed, decision, denied, pureIO]
    · cases answer <;> rfl
    · cases answer <;> rfl
    · exact decision

/-- Storage loss after a reached checker result, including a zero-budget
result. The failed append stage and the private checker answer are kept
separate from the public operational error. -/
structure BudgetWithheldAt (i j : Index) (x : Submission) (path : Path) (budget : Nat)
    (stage : CheckSpoolStage) (answer : CheckAnswer i x path) : Prop where
  retained : Retains i j
  generation : j.generation = i.generation + 1
  revision : j.revision = i.revision
  refusals : j.book.refusals = i.book.refusals
  nomination : j.nomination = i.nomination
  noTicket : j.run.saved = none
  parent : Selection.findTip j.book x.parent = some ⟨x.parent,path⟩
  pending : Selection.findTip j.book x.rank = none
  reached : ∃ s spool failed ctx t u w step,
    CheckStart i x budget s spool failed ctx t ∧
    checker i budget (parentController i path) (original x) t = .ok answer u ∧
    CheckStorageTrace stage i x path answer ctx spool failed u w ∧
    TypedSelection.runSealed i.provider ctx spool failed i.run (checkWith x budget) t = .ok (step,false) w
  delivery : ∃ delivery, ReportedAt i j (checkWith x budget) false 0 delivery

private theorem validateDenied {memory sdk root h i s x path budget stage} {answer : CheckAnswer i x path}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (classify : ∀ f, answer = .error f → Selection.classify f ≠ .stale ∧ Selection.classify f ≠ .checked)
    (host : ∀ start spool failed ctx t, CommandLock memory h s start → CheckStart i x budget start spool failed ctx t →
      ∃ u, checker i budget (parentController i path) (original x) t = .ok answer u ∧
        CheckDeniedRows stage i x path answer ctx spool failed u)
    (finalize : Finalize memory s h i (checkWith x budget)) :
    At (validate h x budget) s (fun out t => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
      LiveAt memory sdk root h j t ∧ BudgetWithheldAt i j x path budget stage answer) := by
  refine (validateAt (post := fun out j => out = .error (.operational .spool "mandatory spool") ∧
    BudgetWithheldAt i j x path budget stage answer) current received finalize ?_).weaken ?_
  · intro live old v spool failed ctx t held started
    obtain ⟨u,ran,rows⟩ := host v spool failed ctx t held started
    obtain ⟨step,w,sealed,progress,proposed,trace⟩ := deniedSeal received ran classify rows
    let next : SelectionProbe.Session := ⟨{i.book with current := Branch.retire i.book.current},none⟩
    have side : (selectedInstall i.book.current (some i.run) step false).selection = some next := by
      simp only [selectedInstall,Bool.false_eq_true,↓reduceIte]
      rw [proposed]
      simp [next,rollback,Branch.retire]
    refine ⟨(step,false),w,sealed,next,side,?_⟩
    intro output
    let j := indexOf (finishCommand live (checkWith x budget) ctx step false output) next
    have kept : Retains i j := ⟨(congrArg Index.provider old.1).symm,rfl,rfl,rfl,rfl,(congrArg Index.rank old.1).symm⟩
    have sideLive : (selectedInstall (RawLive.actor live).controller (RawLive.actor live).selection step false).selection =
        some next := by
      simpa only [old.2.1,old.2.2] using side
    have chosen := finishCoordinates (command := checkWith x budget) (context := ctx) (output := output) sideLive
    obtain ⟨_,_,_,_,_,_,ctxEq⟩ := started.allocated
    have report := finishReported old chosen (congrArg AttemptContext.operation ctxEq) (congrArg AttemptContext.invocation ctxEq)
    rw [progress] at report
    exact ⟨current.registry.ofRetains kept,rfl,⟨kept,rfl,rfl,rfl,(congrArg Index.nomination old.1).symm,rfl,
      received.parent,received.pending,⟨v,spool,failed,ctx,t,u,w,step,started,ran,trace,sealed⟩,
      outputDelivery output,report⟩⟩
  · rintro _ _ ⟨j,live,out,withheld⟩
    exact ⟨j,out,live,withheld⟩

/-- The precise physical denial of either row reached by the zero-budget
guard. No validator issuance, source judgment or successful worker is needed. -/
def ZeroCheckDenialHost (memory : Memory) (entry : World) (h : Handle) (i : Index) (x : Submission)
    (path : Path) (stage : CheckSpoolStage) : Prop :=
  ∀ s spool failed ctx t, CommandLock memory h entry s → CheckStart i x 0 s spool failed ctx t →
    CheckDeniedRows stage i x path (.error .attemptBudget) ctx spool failed t

/-- The zero-budget guard stops at the initial checker world. If either
mandatory row is denied, the public result is storage loss, not a stored
quota refusal. The original parent and pending submission rank survive. -/
theorem validate_zero_budget_spool_denied {memory sdk root h i s x path stage}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (host : ZeroCheckDenialHost memory s h i x path stage)
    (finalize : Finalize memory s h i (checkWith x 0)) :
    At (validate h x 0) s (fun out t => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
      LiveAt memory sdk root h j t ∧ BudgetWithheldAt i j x path 0 stage (.error .attemptBudget)) := by
  refine validateDenied current received (fun _ eq => by cases eq; exact ⟨by decide,by decide⟩) ?_ finalize
  intro v spool failed ctx t held started
  exact ⟨t,by simp [attemptWith,parentController,pureIO],host v spool failed ctx t held started⟩

/-- Mandatory row denial after the early signature-deployment guard. -/
def DeploymentDenialHost (memory : Memory) (entry : World) (h : Handle) (i : Index) (x : Submission)
    (path : Path) (budget : Nat) (stage : CheckSpoolStage) : Prop :=
  ∀ s spool failed ctx t, CommandLock memory h entry s → CheckStart i x budget s spool failed ctx t →
    CheckDeniedRows stage i x path (.error .signatureDeployment) ctx spool failed t

theorem validate_unsupported_deployment_spool_denied {memory sdk root h i s x path budget stage}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (positive : 0 < budget) (unsupported : i.provider.rejectsNextEra path.state = true)
    (host : DeploymentDenialHost memory s h i x path budget stage)
    (finalize : Finalize memory s h i (checkWith x budget)) :
    At (validate h x budget) s (fun out t => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
      LiveAt memory sdk root h j t ∧ BudgetWithheldAt i j x path budget stage (.error .signatureDeployment)) := by
  refine validateDenied current received (fun _ eq => by cases eq; exact ⟨by decide,by decide⟩) ?_ finalize
  intro v spool failed ctx t held started
  have room : (parentController i path).generation < i.generation + budget := Nat.lt_add_of_pos_right positive
  have guard : i.provider.rejectsNextEra (parentController i path).active.state = true := unsupported
  exact ⟨t,by unfold checker; rw [attemptWith_unsupportedEra room guard]; rfl,host v spool failed ctx t held started⟩

/-- Source-measured checker capacity with a denied mandatory row. Only the
attempt row is counted in the reservation; decision success is not assumed. -/
def BudgetCheckDenialHost (memory : Memory) (entry : World) (sdk : Deployment) (h : Handle) (i : Index) (x : Submission)
    (path : Path) (child : State) (source : Valid sdk path.state x.source child) (budget : Nat)
    (stage : CheckSpoolStage) : Prop :=
  ∀ s spool failed ctx t, CommandLock memory h entry s → CheckStart i x budget s spool failed ctx t →
    ∀ selected : BranchProbe.LocalSource.StartupSelection sdk i.provider,
    let quote := LocalHistory.checkMeasurement (c := parentController i path) false selected source
    ∃ (live : LocalPhase → ReplayState) (job : Nat) (capacity : LocalDelivery.Capacity)
      (_ : LocalDelivery.Host i.provider live),
      (quote.need ctx (fun _ => [])).Covers capacity ∧
      LocalLive (LocalDelivery.TreeFunded i.provider live) capacity.spool .ready (parentController i path)
        [original x] job 0 t ∧
      ∀ u, LocalDelivery.TreeFunded i.provider live (.checked (original x)) (parentController i path)
        [] (job + 1) 0 u → CheckDeniedRows stage i x path (.ok quote.checked) ctx spool failed u

/-- A valid original can privately check at any positive budget without
entering the retained registry, if either mandatory row is denied. -/
theorem validate_positive_budget_spool_denied {memory sdk root h i s x path child budget stage}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (positive : 0 < budget) (source : Valid sdk path.state x.source child)
    (host : BudgetCheckDenialHost memory s sdk h i x path child source budget stage)
    (finalize : Finalize memory s h i (checkWith x budget)) :
    At (validate h x budget) s (fun out t => ∃ (j : Index) (selected : BranchProbe.LocalSource.StartupSelection sdk i.provider),
      let quote := LocalHistory.checkMeasurement (c := parentController i path) false selected source
      out = .error (.operational .spool "mandatory spool") ∧ LiveAt memory sdk root h j t ∧
      BudgetWithheldAt i j x path budget stage (.ok quote.checked)) := by
  obtain ⟨selected⟩ := current.selection
  let quote := LocalHistory.checkMeasurement (c := parentController i path) false selected source
  refine (validateDenied (stage := stage) (answer := .ok quote.checked) current received (by simp) ?_ finalize).weaken ?_
  · intro v spool failed ctx t held started
    obtain ⟨_,_,_,services,funded,initial,rows⟩ := host v spool failed ctx t held started selected
    have room : (parentController i path).generation < i.generation + budget := Nat.lt_add_of_pos_right positive
    obtain ⟨_,u,ran,rfl,reached,_⟩ := LocalHistory.one_attempt selected services quote funded initial room
    exact ⟨u,ran,rows u reached⟩
  · rintro _ _ ⟨j,out,live,withheld⟩
    exact ⟨j,selected,out,live,withheld⟩

/-- Issuance and primitive denial for a reached negative result. Row service
is conditional on the reached cut; no premise requires the checker to fail. -/
def NegativeCheckDenialHost (memory : Memory) (entry : World) (h : Handle) (i : Index) (x : Submission)
    (path : Path) (budget : Nat) (f : Failure) (stage : CheckSpoolStage) (issue : Nat → World → Prop) : Prop :=
  ∀ s spool failed ctx t, CommandLock memory h entry s → CheckStart i x budget s spool failed ctx t →
    (∃ job, issue job t) ∧
    ∀ u, checker i budget (parentController i path) (original x) t = .ok (.error f) u →
      CheckDeniedRows stage i x path (.error f) ctx spool failed u

/-- Lift a reached negative checker result to the public storage refusal.
Attempt denial records the failed-attempt diagnostic and skips the decision
append; decision denial preserves the acknowledged attempt row. Neither
stage commits the candidate or records the checker cause as a refusal. -/
theorem validate_reached_failure_spool_denied
    {memory sdk root h i s x path budget f stage} {issue : Nat → World → Prop}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (notStale : Selection.classify f ≠ .stale) (notChecked : Selection.classify f ≠ .checked)
    (reach : BranchProbe.LocalSource.StartupSelection sdk i.provider → StateInvariant path.state →
      ∀ job t, issue job t →
        At (attemptWith i.provider (i.generation + budget) (configured i.provider false false)
          (parentController i path) (BranchProbe.LocalSource.candidate x.source)) t
          (fun answer _ => answer = .error f))
    (host : NegativeCheckDenialHost memory s h i x path budget f stage issue)
    (finalize : Finalize memory s h i (checkWith x budget)) :
    At (validate h x budget) s (fun out t => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
      LiveAt memory sdk root h j t ∧ BudgetWithheldAt i j x path budget stage (.error f)) := by
  obtain ⟨selected⟩ := current.selection
  have invariant := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
  refine validateDenied current received (fun _ eq => by cases eq; exact ⟨notStale,notChecked⟩) ?_ finalize
  intro v spool failed ctx t held started
  obtain ⟨⟨job,issued⟩,rows⟩ := host v spool failed ctx t held started
  obtain ⟨_,u,ran,rfl⟩ := reach selected invariant job t issued
  exact ⟨u,ran,rows u ran⟩

/-- An exactly framed zero-count input still reaches its admission failure
at positive allowance. Denying either mandatory row masks the rejection
without making an allowed successor possible. -/
theorem validate_empty_admission_spool_denied {memory sdk root h i s x path budget stage}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (positive : 0 < budget) (source : LocalSource.EmptyAdmission sdk path.state x.source)
    (host : NegativeCheckDenialHost memory s h i x path budget LocalSource.emptyAdmissionCause stage
      (LocalSource.IssueAt i.provider))
    (finalize : Finalize memory s h i (checkWith x budget)) :
    At (validate h x budget) s (fun out t => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
      (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) ∧
      LiveAt memory sdk root h j t ∧ BudgetWithheldAt i j x path budget stage (.error LocalSource.emptyAdmissionCause)) := by
  refine (validate_reached_failure_spool_denied current received (by decide) (by decide)
    (fun selected invariant _ _ issued => source.attemptAt (c := parentController i path) (replay := false)
      selected invariant (Nat.lt_add_of_pos_right positive) issued) host finalize).weaken ?_
  rintro _ _ ⟨j,out,live,withheld⟩
  exact ⟨j,out,source.frame.noAllowed,live,withheld⟩

/-- The selected original header reaches its refusal even when mandatory
storage denies the attempt or decision row. -/
theorem validate_reached_header_spool_denied {memory sdk root h i s x path f budget stage}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (positive : 0 < budget) (source : ReachedHeader sdk path.state x.source f)
    (host : NegativeCheckDenialHost memory s h i x path budget f stage (LocalSource.IssueAt i.provider))
    (finalize : Finalize memory s h i (checkWith x budget)) :
    At (validate h x budget) s (fun out t => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
      LiveAt memory sdk root h j t ∧ BudgetWithheldAt i j x path budget stage (.error f)) := by
  obtain ⟨era,commitments,deployment,reached,cause⟩ := source
  exact validate_reached_failure_spool_denied current received cause.notStale cause.notChecked
    (fun selected invariant _ _ issued => LocalSource.header_attempt_at
      (c := parentController i path) (x := LocalSource.candidate x.source) (replay := false)
      selected invariant deployment reached cause (Nat.lt_add_of_pos_right positive) issued) host finalize

/-- A reached receipt-time deferral masked by storage loss makes no
consensus-invalidity claim. The original parent and pending rank survive. -/
theorem validate_clock_deferral_spool_denied {memory sdk root h i s x path era commitments budget stage}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (positive : 0 < budget) (deployment : LocalSource.SupportedDeployment sdk path.state era)
    (reached : LocalSource.HeaderPrefix path.state x.source era commitments)
    (clock : LocalSource.DeferredClock path.state x.source commitments.projection.block)
    (host : NegativeCheckDenialHost memory s h i x path budget LocalSource.headerClockCause stage
      (LocalSource.IssueAt i.provider))
    (finalize : Finalize memory s h i (checkWith x budget)) :
    At (validate h x budget) s (fun out t => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
      LiveAt memory sdk root h j t ∧ BudgetWithheldAt i j x path budget stage (.error LocalSource.headerClockCause)) :=
  validate_reached_header_spool_denied current received positive
    ⟨era,commitments,deployment,reached,.deferred clock⟩ host finalize

/-- An independent early source failure is reached, but storage loss
prevents it from becoming a public or retained consensus refusal. -/
theorem validate_invalid_budget_spool_denied {memory sdk root h i s x path f budget stage}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (positive : 0 < budget) (source : BranchProbe.LocalSource.Invalid sdk i.provider path.state x.source f)
    (host : NegativeCheckDenialHost memory s h i x path budget f stage (BranchProbe.LocalSource.IssueAt i.provider))
    (finalize : Finalize memory s h i (checkWith x budget)) :
    At (validate h x budget) s (fun out t => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
      LiveAt memory sdk root h j t ∧ BudgetWithheldAt i j x path budget stage (.error f)) := by
  refine validate_reached_failure_spool_denied current received ?_ ?_ ?_ host finalize
  · rw [source.consensus]; decide
  · rw [source.consensus]; decide
  · intro selected _ job t issued
    exact (BranchProbe.LocalSource.invalid_attempt_at (c := parentController i path) (input := x.source)
      selected source (Nat.lt_add_of_pos_right positive) issued).weaken (fun _ _ result => result.1)

/-- A reached late Sapling or final-state failure likewise cannot become a
stored refusal if either mandatory append is denied. -/
theorem validate_late_invalid_spool_denied {memory sdk root h i s x path f budget stage}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (positive : 0 < budget) (source : BranchProbe.LocalSource.LateInvalid sdk i.provider path.state x.source f)
    (host : NegativeCheckDenialHost memory s h i x path budget f stage (BranchProbe.LocalSource.FinishIssueAt i.provider))
    (finalize : Finalize memory s h i (checkWith x budget)) :
    At (validate h x budget) s (fun out t => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
      LiveAt memory sdk root h j t ∧ BudgetWithheldAt i j x path budget stage (.error f)) := by
  refine validate_reached_failure_spool_denied current received ?_ ?_ ?_ host finalize
  · rw [source.consensus]; decide
  · rw [source.consensus]; decide
  · intro selected _ job t issued
    exact (BranchProbe.LocalSource.late_invalid_attempt_at (c := parentController i path) (input := x.source)
      selected source (Nat.lt_add_of_pos_right positive) issued).weaken (fun _ _ result => result.1)

/-- Issuance, the ordered tree job cells, and mandatory append service at the
actual refusal cut. The host does not supply the worker's answer. -/
def TreeJobRefusalHost (memory : Memory) (entry : World) (h : Handle) (i : Index) (x : Submission)
    (path : Path) (budget : Nat) (f : Failure) : Prop :=
  ∀ s spool failed ctx t, CommandLock memory h entry s → CheckStart i x budget s spool failed ctx t →
    LocalSource.TreeJobIssueAt i.provider t f ∧
    ∀ u, checker i budget (parentController i path) (original x) t = .ok (.error f) u →
      RefusalRows i x path f ctx spool failed u

/-- Exhausting either tree allocator yields checker quota, while two
different allocated identifiers yield a provider refusal. These are
worker outcomes with a positive command budget, not consensus judgments. -/
theorem validate_tree_job_stop {memory sdk root h i s x path budget scope f}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (positive : 0 < budget) (prior : LocalSource.TreeJobPrefix sdk i.provider path.state x.source scope)
    (host : TreeJobRefusalHost memory s h i x path budget f)
    (finalize : Finalize memory s h i (checkWith x budget)) :
    At (validate h x budget) s (fun out t => ∃ j,
      (f = .resource ∨ f = .provider) ∧ out = .error (checkError budget f) ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x budget f) := by
  obtain ⟨selected⟩ := current.selection
  refine (validatedStop (reason := fun e => e = f ∧ (e = .resource ∨ e = .provider))
    current received ?_ finalize).weaken ?_
  · intro v spool failed ctx t held started
    obtain ⟨issue,rows⟩ := host v spool failed ctx t held started
    have room : (parentController i path).generation < i.generation + budget := Nat.lt_add_of_pos_right positive
    obtain ⟨u,ran⟩ := LocalSource.tree_job_stop_at (c := parentController i path) selected prior room issue
    refine ⟨f,u,ran,rows u ran,⟨rfl,issue.classifies⟩,?_⟩
    rcases issue.classifies with rfl | rfl <;> decide
  · rintro _ _ ⟨j,_,ret,live,stopped,rfl,classified⟩
    exact ⟨j,classified,ret,live,stopped⟩

/-- The same primitive job stop with a denied mandatory row. -/
def TreeJobDenialHost (memory : Memory) (entry : World) (h : Handle) (i : Index) (x : Submission)
    (path : Path) (budget : Nat) (f : Failure) (stage : CheckSpoolStage) : Prop :=
  ∀ s spool failed ctx t, CommandLock memory h entry s →
    CheckStart i x budget s spool failed ctx t → LocalSource.TreeJobIssueAt i.provider t f ∧
      ∀ u, checker i budget (parentController i path) (original x) t = .ok (.error f) u →
        CheckDeniedRows stage i x path (.error f) ctx spool failed u

/-- A mandatory append failure takes precedence over a privately reached
tree quota or provider refusal; neither is added to the retained refusal log. -/
theorem validate_tree_job_spool_denied {memory sdk root h i s x path budget scope f stage}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (positive : 0 < budget) (prior : LocalSource.TreeJobPrefix sdk i.provider path.state x.source scope)
    (host : TreeJobDenialHost memory s h i x path budget f stage)
    (finalize : Finalize memory s h i (checkWith x budget)) :
    At (validate h x budget) s (fun out t => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
      LiveAt memory sdk root h j t ∧ BudgetWithheldAt i j x path budget stage (.error f)) := by
  obtain ⟨selected⟩ := current.selection
  by_cases kind : f = .resource ∨ f = .provider
  · refine validateDenied current received ?_ ?_ finalize
    · rintro _ ⟨rfl⟩
      rcases kind with rfl | rfl <;> decide
    · intro v spool failed ctx t held started
      obtain ⟨issue,rows⟩ := host v spool failed ctx t held started
      have room : (parentController i path).generation < i.generation + budget := Nat.lt_add_of_pos_right positive
      obtain ⟨u,ran⟩ := LocalSource.tree_job_stop_at (c := parentController i path) selected prior room issue
      exact ⟨u,ran,rows u ran⟩
  · refine (validateAt (post := fun _ _ => False) current received finalize ?_).weaken ?_
    · intro _ _ v spool failed ctx t held started
      exact (kind (host v spool failed ctx t held started).1.classifies).elim
    · rintro _ _ ⟨_,_,impossible⟩
      exact impossible.elim

private theorem preparationError {budget : Nat} {reason : MixedBlockValidation.Error}
    (semantic : LocalSource.PreparationConsensus reason) :
    Selection.classify (.prepare reason) = .rejected ∧
      checkError budget (.prepare reason) = .rejected (.prepare reason) := by
  cases reason with
  | transactionRoot => exact ⟨rfl,rfl⟩
  | prepare rule =>
    cases rule with
    | rejected stage r =>
      cases stage with
      | prepare =>
        obtain ⟨parent,profile,receipt⟩ := semantic
        cases r <;> first | exact ⟨rfl,rfl⟩ | exact (parent rfl).elim |
          exact (profile rfl).elim | exact (receipt rfl).elim
      | _ => exact False.elim semantic
    | _ => exact False.elim semantic
  | _ => exact False.elim semantic

/-- Reached primitive service for the two negative preparation/sigops
branches, at the caller's actual attempt allowance. -/
structure BudgetDecisionRefusalHost (memory : Memory) (entry : World) (h : Handle) (i : Index) (x : Submission)
    (path : Path) (budget : Nat) : Prop where
  preparation : JoinSplitRejectionHost memory entry h i x path budget
  sigops : LateRefusalHost memory entry h i x path (.finish (.completion .sigops)) budget

theorem validate_no_allowed_budget {memory sdk root h i s x path era commitments budget}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (positive : 0 < budget)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (tail : LocalSource.SigopsDecisionSupply sdk i.provider path.state x.source)
    (host : BudgetDecisionRefusalHost memory s h i x path budget)
    (finalize : Finalize memory s h i (checkWith x budget))
    (no : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
    At (validate h x budget) s (fun out t => ∃ j f, out = .error (.rejected f) ∧
      DecisionRejection path.state x.source commitments f ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x budget f) := by
  obtain ⟨selected⟩ := current.selection
  rcases (domain.noAllowed_iff tail).mp no with unprepared | ⟨scope,prep,excess⟩
  · have invariant := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
    rcases domain.prepare_cases invariant with prepared | ⟨reason,semantic,stopped⟩
    · exact (unprepared prepared).elim
    have diagnostic := preparationError (budget := budget) semantic
    refine (validatedStop (reason := (· = .prepare reason)) current received ?_ finalize).weaken ?_
    · intro v spool failed ctx t held started
      obtain ⟨⟨job,issue⟩,rows⟩ := host.preparation v spool failed ctx t held started
      have room : (parentController i path).generation < i.generation + budget := Nat.lt_add_of_pos_right positive
      obtain ⟨_,u,ran,rfl⟩ := domain.toDecisionFrame.stoppedAttempt
        (c := parentController i path) selected invariant stopped room issue
      refine ⟨_,u,ran,rows _ u ran,rfl,?_,?_⟩ <;> rw [diagnostic.1] <;> decide
    · rintro _ _ ⟨j,_,ret,live,refused,rfl⟩
      exact ⟨j,_,ret.trans (congrArg Except.error diagnostic.2),
        .preparation semantic stopped unprepared,live,refused⟩
  · obtain ⟨schedule,sprout,completed,child,parts⟩ := tail scope prep
    refine (validate_late_invalid current received
      (parts.reachedExcess prep domain.toDecisionFrame selected schedule excess) host.sigops finalize positive).weaken ?_
    rintro _ _ ⟨j,ret,live,refused⟩
    exact ⟨j,_,ret,.sigops prep excess,live,refused⟩

/-- Only the issuance and denied append primitives for the independently
supported preparation/sigops decision domain. -/
structure DecisionCheckDenialHost (memory : Memory) (entry : World) (h : Handle) (i : Index) (x : Submission)
    (path : Path) (budget : Nat) (stage : CheckSpoolStage) : Prop where
  preparation : ∀ reason, LocalSource.PreparationConsensus reason →
    NegativeCheckDenialHost memory entry h i x path budget (.prepare reason) stage (BranchProbe.LocalSource.IssueAt i.provider)
  sigops : NegativeCheckDenialHost memory entry h i x path budget (.finish (.completion .sigops)) stage
    (BranchProbe.LocalSource.FinishIssueAt i.provider)

/-- On the supported negative decision domain, inadequate storage masks
the precise reached preparation or sigops failure. The reason is independently
established at the original parent but is not publicly returned or recorded
as a semantic refusal. -/
theorem validate_no_allowed_spool_denied {memory sdk root h i s x path era commitments budget stage}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (positive : 0 < budget)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (tail : LocalSource.SigopsDecisionSupply sdk i.provider path.state x.source)
    (host : DecisionCheckDenialHost memory s h i x path budget stage)
    (finalize : Finalize memory s h i (checkWith x budget))
    (no : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
    At (validate h x budget) s (fun out t => ∃ j f, out = .error (.operational .spool "mandatory spool") ∧
      LiveAt memory sdk root h j t ∧ DecisionRejection path.state x.source commitments f ∧
      BudgetWithheldAt i j x path budget stage (.error f)) := by
  obtain ⟨selected⟩ := current.selection
  rcases (domain.noAllowed_iff tail).mp no with unprepared | ⟨scope,prep,excess⟩
  · have invariant := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
    rcases domain.prepare_cases invariant with prepared | ⟨reason,semantic,stopped⟩
    · exact (unprepared prepared).elim
    refine (validateDenied (stage := stage) (answer := .error (.prepare reason)) current received ?_ ?_ finalize).weaken ?_
    · rintro _ ⟨rfl⟩
      rw [(preparationError (budget := budget) semantic).1]
      decide
    · intro v spool failed ctx t held started
      obtain ⟨⟨job,issue⟩,rows⟩ := host.preparation reason semantic v spool failed ctx t held started
      have room : (parentController i path).generation < i.generation + budget := Nat.lt_add_of_pos_right positive
      obtain ⟨_,u,ran,rfl⟩ := domain.toDecisionFrame.stoppedAttempt
        (c := parentController i path) selected invariant stopped room issue
      exact ⟨u,ran,rows u ran⟩
    · rintro _ _ ⟨j,out,live,withheld⟩
      exact ⟨j,_,out,live,.preparation semantic stopped unprepared,withheld⟩
  · obtain ⟨schedule,sprout,completed,child,parts⟩ := tail scope prep
    refine (validate_late_invalid_spool_denied current received positive
      (parts.reachedExcess prep domain.toDecisionFrame selected schedule excess) host.sigops finalize).weaken ?_
    rintro _ _ ⟨j,out,live,withheld⟩
    exact ⟨j,_,out,live,.sigops prep excess,withheld⟩

end Zcash.Validator.Historical.Proofs
