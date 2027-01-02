import Zcash.Validator.Historical.Outcomes

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open WorkerReplay WorkerPublication WorkerAttempt WorkerDocument WorkerAuthorization
open Zcash.Runtime.Report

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

/-- The append that failed to acknowledge storage, after the checker ran.
The attempt failure precedes any decision append. The decision failure
follows an acknowledged attempt row. Neither one is a sink failure. -/
inductive CheckSpoolStage where
  | attempt
  | decision

local macro "original " x:term:max : term =>
  `(BranchProbe.LocalSource.candidate ($x).source)

private def checkedStep (i : Index) (x : Submission) {path : Path} :
    Except Failure (Checked (parentController i path) (original x)) → SelectionProbe.Transition
  | .ok ok => TypedSelection.retained i.run x.rank ok
  | .error f => TypedSelection.refused i.run x.rank f

private abbrev decisionRow (i : Index) (ctx : AttemptContext) :=
  selectionEvidence i.book.current (some i.run) ctx.operation
    (historicalOutcome ctx.invocation ctx.owner ctx.operation)

/-- Physical operations at the reached checker world. Denial of the first
row records the small `spoolFailure` diagnostic; denial of the second row
marks the spool failed only after acknowledging the exact attempt row. -/
def CheckDeniedRows (stage : CheckSpoolStage) (i : Index) (x : Submission) (path : Path)
    (answer : Except Failure (Checked (parentController i path) (original x)))
    (ctx : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool) (s : World) : Prop :=
  match stage with
  | .attempt => LocalHistory.AttemptDenied ctx spool failed (parentController i path) (original x) answer s
  | .decision =>
    let trace := AttemptTrace.canonical ctx (parentController i path) (original x) answer
    (∃ cursor, RowHost spool failed s 0 (attemptDocumentBytes trace) cursor) ∧
    ∀ t, persistPublication spool failed (attemptDocument ctx (parentController i path) (original x) answer) s =
        .ok true t →
      ∀ row, decisionRow i ctx (checkedStep i x answer) = some row → DecisionDenied spool failed row t

/-- Checker services and reservations from the source measurement, followed
by the primitive storage conditions for the indicated denial. Only the
attempt row is budgeted here; no decision append must fit or succeed. -/
def CheckDeniedHost (memory : Memory) (entry : World) (sdk : Deployment) (h : Handle) (i : Index) (x : Submission)
    (path : Path) (child : Zcash.Validation.Historical.State) (source : Valid sdk path.state x.source child)
    (stage : CheckSpoolStage) : Prop :=
  ∀ s spool failed ctx t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] (checkCommand x) spool failed ctx t →
    ∀ selected : BranchProbe.LocalSource.StartupSelection sdk i.provider,
    let quote := LocalHistory.checkMeasurement (c := parentController i path) false selected source
    ∃ (live : LocalPhase → ReplayState) (job : Nat) (capacity : LocalDelivery.Capacity)
      (_ : LocalDelivery.Host i.provider live),
      (quote.need ctx (fun _ => [])).Covers capacity ∧
      LocalLive (LocalDelivery.TreeFunded i.provider live) capacity.spool .ready (parentController i path)
        [original x] job 0 t ∧
      ∀ u, LocalDelivery.TreeFunded i.provider live (.checked (original x)) (parentController i path)
        [] (job + 1) 0 u → CheckDeniedRows stage i x path (.ok quote.checked) ctx spool failed u

/-- A failed attempt writes its diagnostic and suppresses a decision append.
A failed seal has an acknowledged attempt row, but no attempt-failure
diagnostic is written by the storage wrapper. -/
def CheckStorageTrace (stage : CheckSpoolStage) (i : Index) (x : Submission) (path : Path)
    (answer : Except Failure (Checked (parentController i path) (original x)))
    (ctx : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool) (checked stopped : World) : Prop :=
  let parent := parentController i path
  let row := attemptDocument ctx parent (original x) answer
  match stage with
  | .attempt =>
    ∃ marked diagnosed,
      persistPublication spool failed row checked = .ok false marked ∧
      (ctx.failedAttempt.set (some (LocalHistory.deniedAttemptDocument ctx parent (original x) answer)) : IO Unit)
        marked = .ok () diagnosed ∧
      (failed.get : IO Bool) diagnosed = .ok true stopped
  | .decision =>
    ∃ recorded decision,
      persistPublication spool failed row checked = .ok true recorded ∧
      decisionRow i ctx (checkedStep i x answer) = some decision ∧
      persistPublication spool failed decision recorded = .ok false stopped

/-- A trace of the checker and reached storage sites from one locked
invocation. The checker answer is distinct from the facade's return. -/
def CheckDenialReached (i : Index) (x : Submission) (stage : CheckSpoolStage) : Prop :=
  ∃ (path : Path) (s : World) (spool : Attempts) (failed : IO.Ref Bool) (ctx : AttemptContext)
    (t u w : World) (answer : Except Failure (Checked (parentController i path) (original x)))
    (step : SelectionProbe.Transition),
    Selection.findTip i.book x.parent = some ⟨x.parent,path⟩ ∧
    Started s i.provider i.invocation [i.generation,i.revision] (checkCommand x) spool failed ctx t ∧
    attemptWith i.provider (i.generation + 1) (configured i.provider false false)
      (parentController i path) (original x) t = .ok answer u ∧
    CheckStorageTrace stage i x path answer ctx spool failed u w ∧
    TypedSelection.runSealed i.provider ctx spool failed i.run (checkCommand x) t = .ok (step,false) w

/-- Both denials leave all paths, notices and refusal history intact. The
attempt retires a generation and the saved ticket, but not a revision.
Report progress is zero (no publication); delivery is a separate observation. -/
structure CheckWithheldAt (i j : Index) (x : Submission) (stage : CheckSpoolStage) : Prop where
  retained : Retains i j
  generation : j.generation = i.generation + 1
  revision : j.revision = i.revision
  refusals : j.book.refusals = i.book.refusals
  nomination : j.nomination = i.nomination
  noTicket : j.run.saved = none
  reached : CheckDenialReached i x stage
  delivery : ∃ delivery, ReportedAt i j (checkCommand x) false 0 delivery

theorem CheckWithheldAt.parent {i j h x path stage} (denied : CheckWithheldAt i j x stage)
    (received : ReceivedAt h i x path) : Selection.findTip j.book x.parent = some ⟨x.parent,path⟩ := by
  simpa only [Selection.findTip,denied.retained.tips] using received.parent

theorem CheckWithheldAt.pending {i j h x path stage} (denied : CheckWithheldAt i j x stage)
    (received : ReceivedAt h i x path) : Selection.findTip j.book x.rank = none := by
  simpa only [Selection.findTip,denied.retained.tips] using received.pending

private theorem deniedAttemptAt {i x path context spool failed check s u}
    {answer : Except Failure (Checked (parentController i path) (original x))}
    (checked : check (parentController i path) (original x) s = .ok answer u)
    (denied : CheckDeniedRows .attempt i x path answer context spool failed u) :
    ∃ t v, persistAttempt context spool failed check (parentController i path) (original x) s =
        .ok (.error .spool) t ∧ (failed.get : IO Bool) t = .ok true v ∧
      CheckStorageTrace .attempt i x path answer context spool failed u v := by
  obtain ⟨_,_,m,t,v,read,append,mark,diagnose,flag⟩ := denied
  have wrote : persistPublication spool failed (attemptDocument context (parentController i path) (original x) answer) u =
      .ok false m := by
    simp [persistPublication,bindIO,EST.bind,read,append,mark,pureIO]
  refine ⟨t,v,?_,flag,m,t,wrote,diagnose,flag⟩
  simp only [persistAttempt,bindIO,EST.bind,checked,wrote,Bool.false_eq_true,↓reduceIte,pureIO]
  change (match (context.failedAttempt.set
      (some (LocalHistory.deniedAttemptDocument context (parentController i path) (original x) answer)) : IO Unit) m with
    | .ok _ w => EST.Out.ok (Except.error Failure.spool) w
    | .error e w => EST.Out.error e w) = _
  rw [diagnose]

private theorem check_decision_required {i x ctx path}
    (answer : Except Failure (Checked (parentController i path) (original x))) :
    ∃ row, decisionRow i ctx (checkedStep i x answer) = some row := by
  cases answer <;> simp [checkedStep,decisionRow,selectionEvidence,TypedSelection.refused,
    TypedSelection.retained,Branch.retire,bne]

private theorem sealCheckDenied {i x path stage ctx spool failed t u}
    (received : ReceivedAt h i x path)
    {answer : Except Failure (Checked (parentController i path) (original x))}
    (ran : attemptWith i.provider (i.generation + 1) (configured i.provider false false)
      (parentController i path) (original x) t = .ok answer u)
    (classify : ∀ f, answer = .error f → Selection.classify f ≠ .stale ∧ Selection.classify f ≠ .checked)
    (rows : CheckDeniedRows stage i x path answer ctx spool failed u) :
    ∃ step w, TypedSelection.runSealed i.provider ctx spool failed i.run (checkCommand x) t = .ok (step,false) w ∧
      step.progress = 0 ∧ (step.next.map (·.book.current)).getD i.book.current = Branch.retire i.book.current ∧
      CheckStorageTrace stage i x path answer ctx spool failed u w := by
  let checker := attemptWith i.provider (i.generation + 1) (configured i.provider false false)
  have execute {v} {ans : Except Failure (Checked (parentController i path) (original x))}
      (classify : ∀ f, ans = .error f → Selection.classify f ≠ .stale ∧ Selection.classify f ≠ .checked)
      (stored : persistAttempt ctx spool failed checker (parentController i path) (original x) t = .ok ans v) :
      TypedSelection.execute i.provider ctx spool failed i.run (checkCommand x) t = .ok (checkedStep i x ans) v := by
    cases ans with
    | ok ok => exact TypedSelection.execute_check (budget := some 1) (checkedContext received) stored
    | error f =>
      obtain ⟨notStale,notChecked⟩ := classify f rfl
      exact TypedSelection.execute_check_stopped (budget := some 1) (checkedContext received) notStale notChecked stored
  cases stage with
  | attempt =>
    obtain ⟨v,w,stored,flag,trace⟩ := deniedAttemptAt ran rows
    have executed := execute (fun _ eq => by cases eq; exact ⟨by decide,by decide⟩) stored
    obtain ⟨row,decision⟩ := check_decision_required (i := i) (x := x) (ctx := ctx) (path := path) (.error .spool)
    refine ⟨checkedStep i x (path := path) (.error .spool),w,?_,rfl,rfl,trace⟩
    simp only [TypedSelection.runSealed, sealSelected, persistPublication, bindIO, EST.bind,
      executed, decision, flag, ↓reduceIte, pureIO]
  | decision =>
    let trace := AttemptTrace.canonical ctx (parentController i path) (original x) answer
    obtain ⟨⟨cursor,first⟩,second⟩ := rows
    obtain ⟨v,stored⟩ := (show RowPrimitives spool failed _ u 0 (attemptDocumentBytes trace) cursor from
      ⟨le_rfl,first⟩).record (fun z _ => attemptDocument_append (trace := trace) z)
    have executed := execute classify (persistAttempt_at ran stored)
    obtain ⟨row,decision⟩ := check_decision_required (i := i) (x := x) (ctx := ctx) answer
    obtain ⟨w,denied⟩ := (second v stored row decision).returned
    refine ⟨checkedStep i x answer,w,?_,?_,?_,v,row,stored,decision,denied⟩
    · simp only [TypedSelection.runSealed, sealSelected, bindIO, EST.bind, executed, decision, denied, pureIO]
    all_goals cases answer <;> rfl

private theorem validateSpoolDeniedAt {memory sdk root h i s x path stage}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (host : ∀ start spool failed ctx t, CommandLock memory h s start →
      Started start i.provider i.invocation [i.generation,i.revision] (checkCommand x) spool failed ctx t →
      ∃ (u : World) (answer : Except Failure (Checked (parentController i path) (original x))),
        attemptWith i.provider (i.generation + 1) (configured i.provider false false)
          (parentController i path) (original x) t = .ok answer u ∧
        (∀ f, answer = .error f → Selection.classify f ≠ .stale ∧ Selection.classify f ≠ .checked) ∧
        CheckDeniedRows stage i x path answer ctx spool failed u)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
      LiveAt memory sdk root h j t ∧ CheckWithheldAt i j x stage) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  have old : SelectedAt i live := ⟨coordinates,session,controller⟩
  have provider : i.provider = RawLive.provider live := congrArg Index.provider coordinates
  have invocation : i.invocation = RawLive.invocation live := congrArg Index.invocation coordinates
  let cmd := checkCommand x
  let error : Except Error Retained := .error (.operational .spool "mandatory spool")
  let post := fun (out : Except Error Retained) (t : World) => ∃ j,
    out = error ∧ LiveAt memory sdk root h j t ∧ CheckWithheldAt i j x stage
  change At _ s post
  unfold validate
  unfoldHistorical checkInput
  refine (withLive_entry (post := fun out _ t => post out t) cell session ?_).weaken
    (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u lock ready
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
    pair.2 = error ∧ SelectedAt j pair.1 ∧ CheckWithheldAt i j x stage
  have ran := perform_at (m := (handleCell h).mutex) (post := meaning) (memory.available_of transfer ready)
    session controller (command := cmd)
    (answer := fun _ selected step saved _ => if saved then (historical% checkResult) h x 1 selected step else error)
    (fun spool failed ctx t started => ?_)
  · refine ran.weaken ?_
    rintro ⟨after,out⟩ _ ⟨held,j,ret,index,withheld⟩
    have kept := withheld.retained
    exact ⟨held,fun _ stored _ => ⟨j,ret,(sessionPrivate% LiveAt.mk) ⟨after,stored,index⟩
      (kept.provider.symm ▸ current.selection) (current.registry.ofRetains kept),withheld⟩⟩
  · have physical : Started v i.provider i.invocation [i.generation,i.revision] cmd spool failed ctx t := by
      simpa only [provider,invocation] using started
    have atLock := lock.compared key transfer
    obtain ⟨z,answer,attempt,classify,rows⟩ := host v spool failed ctx t atLock physical
    obtain ⟨step,w,sealed,progress,proposed,trace⟩ := sealCheckDenied received attempt classify rows
    obtain ⟨output,service⟩ := finalize v spool failed ctx t
      (SelectedLock.compared cell old lock key transfer) physical (step,false) w sealed
    let next : SelectionProbe.Session := ⟨{i.book with current := Branch.retire i.book.current},none⟩
    let after := finishCommand live cmd ctx step false output
    let j := indexOf after next
    have side : (selectedInstall (RawLive.actor live).controller (RawLive.actor live).selection step false).selection =
        some next := by
      simp only [selectedInstall,session,controller,Bool.false_eq_true,↓reduceIte]
      rw [proposed]
      simp [next,rollback,Branch.retire]
    have coords := finishCoordinates (command := cmd) (context := ctx) (output := output) side
    have kept : Retains i j := ⟨provider.symm,rfl,rfl,rfl,rfl,(congrArg Index.rank coordinates).symm⟩
    obtain ⟨_,_,_,_,_,_,contextEq⟩ := physical.allocated
    have report := finishReported old coords (congrArg AttemptContext.operation contextEq)
      (congrArg AttemptContext.invocation contextEq)
    rw [progress] at report
    refine ⟨(step,false),w,?_,output,service,next,side,j,rfl,coords,
      ⟨kept,rfl,rfl,rfl,(congrArg Index.nomination coordinates).symm,rfl,?_,outputDelivery output,report⟩⟩
    · simpa only [provider] using sealed
    · exact ⟨path,v,spool,failed,ctx,t,z,w,answer,step,received.parent,physical,attempt,trace,sealed⟩

/-- An admissible candidate completes checking on its retained parent but
returns an operational error when the reached mandatory append or flush is
not acknowledged. Neither its checked path nor a semantic refusal is kept. -/
theorem validate_spool_denied {memory sdk root h i s x path child stage}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (source : Valid sdk path.state x.source child)
    (host : CheckDeniedHost memory s sdk h i x path child source stage)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
      LiveAt memory sdk root h j t ∧ CheckWithheldAt i j x stage) := by
  obtain ⟨selected⟩ := current.selection
  refine validateSpoolDeniedAt current received ?_ finalize
  intro s spool failed ctx t held started
  obtain ⟨_,_,_,services,fit,initial,spooling⟩ := host s spool failed ctx t held started selected
  let quote := LocalHistory.checkMeasurement (c := parentController i path) false selected source
  obtain ⟨_,u,attempt,rfl,ready,_⟩ := LocalHistory.one_attempt selected services quote fit initial (Nat.lt_succ_self _)
  exact ⟨u,.ok quote.checked,attempt,by simp,spooling u ready⟩

/-- A failed mandatory append is still operational even when the exact
reached source checker found a consensus failure. It does not leave a
recorded semantic rejection in the retained book. -/
theorem validate_invalid_spool_denied {memory sdk root h i s x path f stage}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (source : BranchProbe.LocalSource.Invalid sdk i.provider path.state x.source f)
    (host : ∀ start spool failed ctx t, CommandLock memory h s start →
      Started start i.provider i.invocation [i.generation,i.revision] (checkCommand x) spool failed ctx t →
      (∃ job, BranchProbe.LocalSource.IssueAt i.provider job t) ∧
      ∀ u, attemptWith i.provider (i.generation + 1) (configured i.provider false false)
        (parentController i path) (original x) t = .ok (.error f) u →
        CheckDeniedRows stage i x path (.error f) ctx spool failed u)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ j, out = .error (.operational .spool "mandatory spool") ∧
      LiveAt memory sdk root h j t ∧ CheckWithheldAt i j x stage) := by
  obtain ⟨selected⟩ := current.selection
  refine validateSpoolDeniedAt current received ?_ finalize
  intro s spool failed ctx t held started
  obtain ⟨⟨job,issue⟩,rows⟩ := host s spool failed ctx t held started
  obtain ⟨_,u,ran,rfl,_⟩ := BranchProbe.LocalSource.invalid_attempt_at
    (c := parentController i path) (input := x.source) selected source (Nat.lt_succ_self _) issue
  refine ⟨u,.error f,ran,?_,rows u ran⟩
  rintro _ ⟨rfl⟩
  rw [source.consensus]
  decide

/-- Recovery reads the same retained parent from the actual post-denial
handle. The failed candidate rank is still pending; neither the private
checked successor nor the spool diagnostic can substitute for the parent. -/
theorem validate_spool_denied_recover_parent {memory sdk root h i s x path child stage}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (source : Valid sdk path.state x.source child)
    (host : CheckDeniedHost memory s sdk h i x path child source stage)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (do
      let outcome ← validate h x
      let recovered ← retained h x.parent
      pure (outcome,recovered)) s (fun out t => ∃ j parent,
      out = (.error (.operational .spool "mandatory spool"), .ok parent) ∧
      CheckWithheldAt i j x stage ∧ RetainedAt h j parent path ∧ parent.rank = x.parent ∧
      Selection.findTip j.book x.rank = none ∧ LiveAt memory sdk root h j t) := by
  apply (validate_spool_denied current received source host finalize).bind
  rintro _ t ⟨j,rfl,live,denied⟩
  apply (retained_complete live (denied.parent received)).bind
  rintro _ _ ⟨parent,rfl,rank,found,after⟩
  exact At.pure ⟨j,parent,rfl,denied,found,rank,denied.pending received,after⟩

end Zcash.Validator.Historical.Proofs
