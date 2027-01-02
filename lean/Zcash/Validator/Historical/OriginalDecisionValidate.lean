import Zcash.Validator.Historical.OriginalDecision

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe Zcash.Validation.Historical
open WorkerReplay WorkerPublication WorkerAttempt WorkerDocument WorkerAuthorization
open Zcash.Runtime.Report
open Zcash.Runtime.ReportRefinement (fragmentBytes)

local macro "capacity%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical.Capacity 0) ++
    `Zcash.Validator.Historical.Proofs ++ n.getId)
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

abbrev OriginalCheckAnswer (i : Index) (x : Submission) (path : Path) :=
  Except Failure (Checked (parentController i path) (LocalSource.candidate x.source))

/-- Physical operations for the two mandatory rows, indexed by the answer
that actually reaches storage. A physically denied row does not require
a particular checker verdict and cannot relabel a verdict as public. -/
inductive OriginalCheckStorage (i : Index) (x : Submission) (path : Path)
    (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool) (stop : World) :
    OriginalCheckAnswer i x path → Prop where
  | checked {ok capacity} : TypedSelection.CheckStorage context spool failed i.run x.rank ok stop capacity →
      OriginalCheckStorage i x path context spool failed stop (.ok ok)
  | refused {f} : RefusalRows i x path f context spool failed stop →
      OriginalCheckStorage i x path context spool failed stop (.error f)
  | denied {stage answer} : CheckDeniedRows stage i x path answer context spool failed stop →
      OriginalCheckStorage i x path context spool failed stop answer

/-- Cleanup at any reached IO exception and mandatory storage at the
actual reached bytes. The host chooses no logical outcome and is not
required to provide a funded checker, capture, or inspector. -/
def OriginalDecisionHost (memory : Memory) (s : World) (h : Handle) (i : Index)
    (x : Submission) (path : Path) : Prop :=
  ∀ start spool failed ctx entry, CommandLock memory h s start →
    Started start i.provider i.invocation [i.generation,i.revision] (checkCommand x) spool failed ctx entry →
    LocalSource.DispatchCleanup i.provider (configured i.provider false false) (parentController i path)
      (LocalSource.candidate x.source) entry ∧
    ∀ answer stop, attemptWith i.provider (i.generation + 1) (configured i.provider false false)
        (parentController i path) (LocalSource.candidate x.source) entry = .ok answer stop →
      OriginalCheckStorage i x path ctx spool failed stop answer

/-- Both sides of the actual worker return, at the same locked invocation
and retained parent as the outer public command. -/
def OriginalValidateAttempt (memory : Memory) (s : World) (h : Handle) (i : Index)
    (x : Submission) (path : Path) (entry stop : World) (answer : OriginalCheckAnswer i x path) : Prop :=
  ∃ start spool failed ctx, CommandLock memory h s start ∧
    Started start i.provider i.invocation [i.generation,i.revision] (checkCommand x) spool failed ctx entry ∧
    attemptWith i.provider (i.generation + 1) (configured i.provider false false)
      (parentController i path) (LocalSource.candidate x.source) entry = .ok answer stop

/-- The sealed positive result retains the same checked edge, without
promoting it to the active chain. -/
structure OriginalRetainedAt (sdk : Deployment) (h : Handle) (i j : Index) (x : Submission) (path : Path)
    (ok : Checked (parentController i path) (LocalSource.candidate x.source)) (r : Retained) : Prop where
  token : RetainedSuccessor x (recorded ok).after r
  source : Valid sdk path.state x.source (recorded ok).after
  retained : RetainedAt h j r (Branch.install ok).active
  active : j.book.current.active = i.book.current.active
  tips : j.book.tips = ⟨x.rank, (Branch.install ok).active⟩ :: i.book.tips
  notices : j.book.notices = i.book.notices
  provider : j.provider = i.provider
  observed : Evidence j.provider (recorded ok)
  wire : j.provider.wireJobs ((recorded ok).result.receipts.map (·.job)) = []
  delivery : ∃ delivery, ReportedAt i j (checkCommand x) false 0 delivery

/-- Return categories use the exact public adapter for a sealed refusal.
In particular representation, unsupported deployment, quota and operational
errors are not replaced with the semantic `.rejected` constructor. If
storage refused, the original private answer remains separately indexed. -/
inductive OriginalValidateEffect (sdk : Deployment) (h : Handle) (i j : Index) (x : Submission) (path : Path) :
    OriginalCheckAnswer i x path → Except Error Retained → Prop where
  | checked {ok r} : OriginalRetainedAt sdk h i j x path ok r → OriginalValidateEffect sdk h i j x path (.ok ok) (.ok r)
  | refused {f} : RefusedAt i j x 1 f → OriginalValidateEffect sdk h i j x path (.error f) (.error (checkError 1 f))
  | withheld {stage answer} : BudgetWithheldAt i j x path 1 stage answer →
      OriginalValidateEffect sdk h i j x path answer (.error (.operational .spool "mandatory spool"))

/-- A public result is indexed by the one realized invocation, the actual
controlled worker answer and the exact selected preparation or stage. -/
def OriginalValidationAt (memory : Memory) (sdk : Deployment) (s : World) (h : Handle) (i j : Index)
    (x : Submission) (path : Path) (commitments : MixedBlockCommitments.Result) (out : Except Error Retained) : Prop :=
  ∃ entry stop answer, OriginalValidateAttempt memory s h i x path entry stop answer ∧
    OriginalDecisionAnswer sdk i.provider (parentController i path) x.source commitments entry answer ∧
    OriginalValidateEffect sdk h i j x path answer out

private theorem stops (f : Failure) : Selection.classify f ≠ .stale ∧ Selection.classify f ≠ .checked := by
  unfold Selection.classify
  split <;> (try (constructor <;> decide)) <;> split <;> (constructor <;> decide)

set_option maxHeartbeats 1300000 in
private theorem refusalSealed {i h x path ctx spool failed entry stop f}
    (received : ReceivedAt h i x path)
    (ran : attemptWith i.provider (i.generation + 1) (configured i.provider false false)
        (parentController i path) (LocalSource.candidate x.source) entry = .ok (.error f) stop)
    (rows : RefusalRows i x path f ctx spool failed stop) :
    ∃ endWorld, TypedSelection.runSealed i.provider ctx spool failed i.run (checkCommand x) entry =
      .ok (TypedSelection.refused i.run x.rank f,true) endWorld := by
  let attempt := AttemptTrace.canonical ctx (parentController i path) (LocalSource.candidate x.source) (.error f)
  let step := TypedSelection.refused i.run x.rank f
  let trace := SelectionDecisionTrace.canonical i.book.current (historicalOutcome ctx.invocation ctx.owner ctx.operation) step
  obtain ⟨⟨cursor,first⟩,second⟩ := rows
  obtain ⟨v,stored⟩ := (show RowPrimitives spool failed _ stop 0 (attemptDocumentBytes attempt) cursor from
    ⟨le_rfl,first⟩).record (fun z _ => attemptDocument_append (trace := attempt) z)
  have executed := TypedSelection.execute_check_stopped (budget := some 1) (checkedContext received)
    (stops f).1 (stops f).2 (persistAttempt_at ran stored)
  obtain ⟨decision,required⟩ : ∃ row, selectionEvidence i.book.current (some i.run) ctx.operation
      (historicalOutcome ctx.invocation ctx.owner ctx.operation) step = some row := by
    simp [selectionEvidence, step, TypedSelection.refused, Branch.retire, bne]
  obtain ⟨atCursor, physical⟩ := second v stored
  obtain ⟨u,sealed⟩ := (show RowPrimitives spool failed _ v (attemptDocumentBytes attempt)
      (fragmentBytes trace.fragments) atCursor from ⟨le_rfl,physical⟩).record
    (fun z _ => selectionEvidence_append (trace := trace) required z)
  exact ⟨u,sealSelected_at executed required sealed⟩

set_option maxHeartbeats 2600000 in
/-- Every supported original input has a checked, refused, or withheld
public return on this sequential host. The alternatives are derived from
the actual `validate` operation, not a component classification, `Allowed`
case split, realized-row hypothesis, or a successful finisher hypothesis. -/
theorem validate_original_decision {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (parent : ParentRead path.state x.source)
    (host : OriginalDecisionHost memory s h i x path)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ j, LiveAt memory sdk root h j t ∧
      OriginalValidationAt memory sdk s h i j x path commitments out) := by
  obtain ⟨selected⟩ := current.selection
  have invariant := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
  refine (capacity% validateAt) current received finalize ?_
  intro live old start spool failed ctx entry held started
  obtain ⟨cleanup,storage⟩ := host start spool failed ctx entry held started
  obtain ⟨answer,stop,ran,meaning⟩ := originalDecisionAttempt (c := parentController i path) selected invariant
    domain (Nat.lt_succ_self i.generation) cleanup
  have attempt : OriginalValidateAttempt memory s h i x path entry stop answer :=
    ⟨start,spool,failed,ctx,held,started,ran⟩
  have observedReport := started.allocated
  obtain ⟨_,_,_,_,_,_,ctxEq⟩ := observedReport
  have provider : (RawLive.provider live) = i.provider := (congrArg Index.provider old.1).symm
  have rank : (RawLive.rank live) = i.rank := (congrArg Index.rank old.1).symm
  have nomination : (RawLive.nomination live) = i.nomination := (congrArg Index.nomination old.1).symm
  cases storage answer stop ran with
  | @checked ok allowance put =>
    obtain ⟨endWorld,sealed⟩ := TypedSelection.checked_at (budget := some 1) (checkedContext received) ran put
    let step := TypedSelection.retained i.run x.rank ok
    let nextPath := (Branch.install ok).active
    let next : SelectionProbe.Session := {i.run with book := {i.book with
      current := Branch.retire i.book.current, revision := i.revision + 1,
      tips := ⟨x.rank,nextPath⟩ :: i.book.tips}}
    have checked : Returned (attemptWith i.provider (i.generation + 1) (configured i.provider false false)
        (parentController i path) (LocalSource.candidate x.source)) (.ok ok) := ⟨entry,stop,ran⟩
    have source := LocalSource.allowed_of_checked_authorized selected checked parent.sprout parent.note
      parent.history invariant LocalSource.actionReaderSound
    have readback := LocalSource.checked_original selected checked
    have observed : Evidence i.provider (recorded ok) := ⟨readback.proof, readback.state⟩
    have wire : i.provider.wireJobs ((recorded ok).result.receipts.map (·.job)) = [] := by
      have empty := LocalHistory.replay_receipts_empty selected.startup readback.proof
      rw [← replayReceipts_jobs, empty]
      rfl
    refine ⟨(step,true),endWorld,sealed,next,rfl,?_⟩
    intro output
    let j := indexOf (finishCommand live (checkCommand x) ctx step true output) next
    have hit : Selection.findTip j.book x.rank = some ⟨x.rank,nextPath⟩ := by
      simp [j,indexOf,next,Selection.findTip]
    have parentEq : (j.book.notices.lookup x.rank).map (·.parent) = some x.parent := by
      change (i.book.notices.lookup x.rank).map (·.parent) = _
      obtain ⟨_,registered,_⟩ := received.registered
      rw [registered]; rfl
    let r : Retained := (historical% Retained.mk) ((historical% Handle.key) h)
      x.rank nextPath.state (some x.source) (some x.parent)
    have readBack : (historical% atRank) h j.book x.rank = .ok r := by
      unfoldHistorical atRank
      simp [hit,parentEq,r,pure,Except.pure,nextPath,Branch.install,LocalSource.candidate]
    have answerEq : (capacity% checkAnswer) h x 1 next step true = .ok r := by
      change (historical% checkResult) h x 1 next step = .ok r
      unfoldHistorical checkResult
      exact readBack
    have reg : Registry sdk root j := (capacity% prependChecked) current.registry received.parent received.pending
      received.position provider rfl rfl rfl source rfl observed
    have chosen := finishCoordinates (command := checkCommand x) (context := ctx) (output := output)
      (acknowledgedSelection (live := live) (show step.next = some next from rfl))
    have report := finishReported old chosen (congrArg AttemptContext.operation ctxEq) (congrArg AttemptContext.invocation ctxEq)
    have observedHere : Evidence j.provider (recorded ok) := by
      change Evidence (RawLive.provider live) _
      rwa [provider]
    have wireHere : j.provider.wireJobs ((recorded ok).result.receipts.map (·.job)) = [] := by
      change (RawLive.provider live).wireJobs _ = _
      rwa [provider]
    rw [answerEq]
    exact ⟨reg,entry,stop,.ok ok,attempt,meaning,.checked ⟨⟨rfl,rfl,rfl,rfl⟩,source,
      (sessionPrivate% RetainedAt.mk) rfl hit rfl rfl parentEq.symm,rfl,rfl,rfl,provider,
      observedHere, wireHere, outputDelivery output,report⟩⟩
  | @refused f rows =>
    obtain ⟨endWorld,sealed⟩ := refusalSealed received ran rows
    let step := TypedSelection.refused i.run x.rank f
    let next : SelectionProbe.Session := {i.run with book := {i.book with
      current := Branch.retire i.book.current, revision := i.revision + 1,
      refusals := (x.rank,f) :: i.book.refusals}}
    refine ⟨(step,true),endWorld,sealed,next,rfl,?_⟩
    intro output
    let j := indexOf (finishCommand live (checkCommand x) ctx step true output) next
    have kept : Retains i j := ⟨provider,rfl,rfl,rfl,rfl,rank⟩
    have chosen := finishCoordinates (command := checkCommand x) (context := ctx) (output := output)
      (acknowledgedSelection (live := live) (show step.next = some next from rfl))
    have report := finishReported old chosen (congrArg AttemptContext.operation ctxEq) (congrArg AttemptContext.invocation ctxEq)
    have errorEq : (capacity% checkAnswer) h x 1 next step true = .error (checkError 1 f) := by
      change (historical% checkResult) h x 1 next step = .error (checkError 1 f)
      unfoldHistorical checkResult
      have no : (Selection.classify f == .checked) = false := by
        have h := (stops f).2
        cases c : Selection.classify f <;> first | rfl | exact (h c).elim
      dsimp only [step,TypedSelection.refused, ↓reduceIte]
      cases f <;> first | rfl | (simp only [no,Bool.false_eq_true,↓reduceIte]; rfl)
    rw [errorEq]
    exact ⟨current.registry.ofRetains kept,entry,stop,.error f,attempt,meaning,
      .refused ⟨kept,rfl,rfl,rfl,nomination,rfl,outputDelivery output,report⟩⟩
  | @denied stage answer rows =>
    have runs : (capacity% checker) i 1 (parentController i path) (LocalSource.candidate x.source) entry =
      .ok answer stop := ran
    obtain ⟨step,endWorld,sealed,progress,proposed,trace⟩ := (capacity% deniedSeal) received runs
      (fun f _ => stops f) rows
    let next : SelectionProbe.Session := ⟨{i.book with current := Branch.retire i.book.current},none⟩
    have side : (selectedInstall i.book.current (some i.run) step false).selection = some next := by
      simp only [selectedInstall,Bool.false_eq_true,↓reduceIte]
      rw [proposed]
      simp [next,rollback,Branch.retire]
    refine ⟨(step,false),endWorld,sealed,next,side,?_⟩
    intro output
    let j := indexOf (finishCommand live (checkCommand x) ctx step false output) next
    have kept : Retains i j := ⟨provider,rfl,rfl,rfl,rfl,rank⟩
    have sideLive : (selectedInstall (RawLive.actor live).controller (RawLive.actor live).selection step false).selection =
        some next := by simpa only [old.2.1,old.2.2] using side
    have chosen := finishCoordinates (command := checkCommand x) (context := ctx) (output := output) sideLive
    have report := finishReported old chosen (congrArg AttemptContext.operation ctxEq) (congrArg AttemptContext.invocation ctxEq)
    rw [progress] at report
    exact ⟨current.registry.ofRetains kept,entry,stop,answer,attempt,meaning,
      .withheld ⟨kept,rfl,rfl,rfl,nomination,rfl,received.parent,received.pending,
        ⟨start,spool,failed,ctx,entry,stop,endWorld,step,started,ran,trace,sealed⟩,outputDelivery output,report⟩⟩

end Zcash.Validator.Historical.Proofs
