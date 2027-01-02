import Zcash.Validator.Historical.Interrupted
import Zcash.Validation.Historical.AuthorizationFieldFailure
import Zcash.Validator.Historical.RetainedPrefix
import Zcash.Runtime.Historical.LocalSourceFailure
import Zcash.Runtime.Historical.LocalHeaderRefusal
import Zcash.Runtime.Historical.LocalEmptyAdmission
import Zcash.Runtime.Historical.LocalSourceLateFailure
import Zcash.Runtime.Historical.LocalSourceChecked

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical Zcash.Primitives
open Zcash.Header.Historical (medianTimePast)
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
local macro "unfoldHistoricalAt " n:ident " at " h:ident : tactic => do
  let id := Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
  `(tactic| unfold $id:ident at $h:ident)
local macro "sessionPrivate%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical.FacadeSession 0) ++
    `Zcash.Validator.Historical.Proofs ++ n.getId)
local notation "handleCell" => (historical% Handle.cell)
local notation "handleKey" => (historical% Handle.key)

def checkWith (x : Submission) (budget : Nat) : SelectionProbe.Command :=
  .check x.rank (BranchProbe.LocalSource.candidate x.source) (some budget)

/-- The two physical append sites for a failed check: the reached attempt,
then the decision at the exact acknowledged prefix. No overall validation
or publication status is supplied by these storage premises. -/
def RefusalRows (i : Index) (x : Submission) (path : Path) (f : Failure)
    (context : AttemptContext) (spool : Attempts) (failed : IO.Ref Bool) (s : World) : Prop :=
  let c := parentController i path
  let raw := BranchProbe.LocalSource.candidate x.source
  let trace := AttemptTrace.canonical context c raw (.error f)
  let bytes := attemptDocumentBytes trace
  let outcome := historicalOutcome context.invocation context.owner context.operation
  let step := TypedSelection.refused i.run x.rank f
  let decision := SelectionDecisionTrace.canonical i.book.current outcome step
  (∃ cursor, RowHost spool failed s 0 bytes cursor) ∧
  ∀ t, persistPublication spool failed (attemptDocument context c raw (.error f)) s = .ok true t →
    ∃ cursor, RowHost spool failed t bytes (fragmentBytes decision.fragments) cursor

/-- Physical conditions for a source-invalid attempt on the exact received
parent. In particular, the host supplies issuance and storage, not a
successful prefix or a failed checker equation. -/
def RefusalHost (memory : Memory) (entry : World) (h : Handle) (i : Index) (x : Submission)
    (path : Path) (f : Failure) (budget : Nat := 1) : Prop :=
  ∀ s spool failed context t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] (checkWith x budget) spool failed context t →
    (∃ job, BranchProbe.LocalSource.IssueAt i.provider job t) ∧
    ∀ u, attemptWith i.provider (i.generation + budget) (configured i.provider false false)
        (parentController i path) (BranchProbe.LocalSource.candidate x.source) t = .ok (.error f) u →
      RefusalRows i x path f context spool failed u

/-- Storage for a refusal selected before checker issuance. -/
def GuardRefusalStorage (memory : Memory) (entry : World) (h : Handle) (i : Index) (x : Submission)
    (path : Path) (budget : Nat) (f : Failure) : Prop :=
  ∀ s spool failed context t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] (checkWith x budget) spool failed context t →
    RefusalRows i x path f context spool failed t

/-- A reached failure can consume an issuance and a revision and can have
emitted a report even though neither an active nor a side path was installed. -/
structure RefusedAt (i j : Index) (x : Submission) (budget : Nat) (f : Failure) : Prop where
  retained : Retains i j
  generation : j.generation = i.generation + 1
  revision : j.revision = i.revision + 1
  refusals : j.book.refusals = (x.rank,f) :: i.book.refusals
  nomination : j.nomination = i.nomination
  outstanding : j.run.saved = i.run.saved
  delivery : ∃ delivery, ReportedAt i j (checkWith x budget) false 0 delivery

private theorem notCheckedBool {status : Selection.Status} (no : status ≠ .checked) :
    (status == .checked) = false := by cases status <;> first | contradiction | rfl

def checkError (budget : Nat) (f : Failure) : Error :=
  match f with
  | .attemptBudget => .quota ⟨.attemptBudget,some 1,some budget,some 0⟩
  | other => refusal (Selection.classify other) (some other)

private theorem completionPublicError {budget reason}
    (consensus : Selection.classify (.finish (.completion reason)) = .rejected) :
    checkError budget (.finish (.completion reason)) = .rejected (.finish (.completion reason)) := by
  cases reason <;> first | rfl | cases consensus

private theorem saplingPublicError {budget job error}
    (consensus : Selection.classify (localSaplingFailure (.authorization (.authorization job error))) = .rejected) :
    let cause := localSaplingFailure (.authorization (.authorization job error))
    checkError budget cause = .rejected cause := by
  cases error with
  | signature failure =>
    cases failure with
    | fields _ issue => cases issue <;> first | rfl | cases consensus
    | _ => first | rfl | cases consensus
  | shape => cases consensus
  | proof _ _ failure => cases failure <;> first | rfl | cases consensus

theorem validatedStop {memory sdk root h i s x path budget} {reason : Failure → Prop}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (host : ∀ start spool failed context t, CommandLock memory h s start →
      Started start i.provider i.invocation [i.generation,i.revision] (checkWith x budget) spool failed context t →
      ∃ (f : Failure) (u : World), attemptWith i.provider (i.generation + budget) (configured i.provider false false)
        (parentController i path) (BranchProbe.LocalSource.candidate x.source) t = .ok (.error f) u ∧
        RefusalRows i x path f context spool failed u ∧ reason f ∧
        Selection.classify f ≠ .stale ∧ Selection.classify f ≠ .checked)
    (finalize : Finalize memory s h i (checkWith x budget)) :
    At (validate h x budget) s (fun out t => ∃ j f,
      out = .error (checkError budget f) ∧ LiveAt memory sdk root h j t ∧
      RefusedAt i j x budget f ∧ reason f) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  have old : SelectedAt i live := ⟨coordinates,session,controller⟩
  have provider : i.provider = RawLive.provider live := congrArg Index.provider coordinates
  have invocation : i.invocation = RawLive.invocation live := congrArg Index.invocation coordinates
  let cmd := checkWith x budget
  let post := fun (out : Except Error Retained) (t : World) => ∃ j f,
    out = .error (checkError budget f) ∧ LiveAt memory sdk root h j t ∧ RefusedAt i j x budget f ∧ reason f
  change At _ s post
  unfold validate
  unfoldHistorical checkInput
  refine (withLive_entry (post := fun out _ t => post out t) cell session ?_).weaken ?_
  · intro u lock ready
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
    let meaning := fun (pair : RawLive × Except Error Retained) =>
      ∃ j f, pair.2 = .error (checkError budget f) ∧ SelectedAt j pair.1 ∧
        RefusedAt i j x budget f ∧ reason f
    have ran := perform_at (m := (handleCell h).mutex) (post := meaning) (memory.available_of transfer ready)
      controller (command := cmd)
      (answer := fun _ selected step saved _ =>
        if saved then (historical% checkResult) h x budget selected step
        else .error (.operational .spool "mandatory spool"))
      (fun spool failed ctx t started => ?_)
    · refine ran.weaken ?_
      rintro ⟨after,out⟩ _ ⟨held,j,f,ret,index,stop,why⟩
      have kept := stop.retained
      exact ⟨held,fun _ stored _ => ⟨j,f,ret,(sessionPrivate% LiveAt.mk) ⟨after,stored,index⟩
        (kept.provider.symm ▸ current.selection) (current.registry.ofRetains kept),stop,why⟩⟩
    · have physical : Started v i.provider i.invocation [i.generation,i.revision] cmd spool failed ctx t := by
        simpa only [provider,invocation] using started
      have atLock := lock.compared key transfer
      obtain ⟨f,w,actual,⟨first,second⟩,why,notStale,notChecked⟩ := host v spool failed ctx t atLock physical
      let raw := BranchProbe.LocalSource.candidate x.source
      let parent := parentController i path
      let attempt := AttemptTrace.canonical ctx parent raw (.error f)
      obtain ⟨cursor,first⟩ := first
      obtain ⟨firstAt,recorded⟩ := (show RowPrimitives spool failed _ w 0 (attemptDocumentBytes attempt) cursor from
        ⟨le_rfl,first⟩).record (fun z _ => attemptDocument_append (trace := attempt) z)
      have executed := TypedSelection.execute_check_stopped (budget := some budget) (checkedContext received)
        notStale notChecked (persistAttempt_at actual recorded)
      let step := TypedSelection.refused i.run x.rank f
      let trace := SelectionDecisionTrace.canonical i.book.current
        (historicalOutcome ctx.invocation ctx.owner ctx.operation) step
      have required : ∃ row, selectionEvidence i.book.current (some i.run) ctx.operation
          (historicalOutcome ctx.invocation ctx.owner ctx.operation) step = some row := by
        simp [selectionEvidence, step, TypedSelection.refused, Branch.retire, bne]
      obtain ⟨row,decision⟩ := required
      obtain ⟨cursor,second⟩ := second firstAt recorded
      obtain ⟨closed,sealed⟩ := (show RowPrimitives spool failed _ firstAt (attemptDocumentBytes attempt)
          (fragmentBytes trace.fragments) cursor from ⟨le_rfl,second⟩).record
          (fun z _ => selectionEvidence_append (trace := trace) decision z)
      have sealedAt : TypedSelection.runSealed i.provider ctx spool failed i.run cmd t = .ok (step,true) closed :=
        sealSelected_at executed decision sealed
      obtain ⟨output,service⟩ := finalize v spool failed ctx t
        (SelectedLock.compared cell old lock key transfer) physical (step,true) closed sealedAt
      let next : SelectionProbe.Session := {i.run with book := {i.book with
        current := Branch.retire i.book.current
        revision := i.revision + 1
        refusals := (x.rank,f) :: i.book.refusals}}
      let after := finishCommand live cmd ctx step true output
      let j := indexOf after next
      have coords := finishCoordinates (command := cmd) (context := ctx) (output := output)
        (acknowledgedSelection (live := live) (show step.next = some next from rfl))
      obtain ⟨_,_,_,_,_,_,contextEq⟩ := physical.allocated
      have report := finishReported old coords (congrArg AttemptContext.operation contextEq)
        (congrArg AttemptContext.invocation contextEq)
      have kept : Retains i j :=
        ⟨provider.symm,rfl,rfl,rfl,rfl,(congrArg Index.rank coordinates).symm⟩
      refine ⟨(step,true),closed,?_,output,service,next,rfl,j,f,?_,coords,
        ⟨kept,rfl,rfl,rfl,(congrArg Index.nomination old.1).symm,rfl,outputDelivery output,report⟩,why⟩
      · simpa only [provider] using sealedAt
      · have noChecked := notCheckedBool notChecked
        unfoldHistorical checkResult
        dsimp only [step,TypedSelection.refused, ↓reduceIte]
        cases f <;> first | rfl | (simp only [noChecked, Bool.false_eq_true, ↓reduceIte]; rfl)
  · rintro _ _ ⟨_,_,cert⟩
    exact cert

/-- The selected local check rejects an exactly framed zero-transaction block
on the admitted parent. Unlike malformed framing, this consumes a normal
check attempt and records its refusal without retaining a child. -/
theorem validate_empty_admission {memory sdk root h i s x path budget}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (source : LocalSource.EmptyAdmission sdk path.state x.source)
    (host : RefusalHost memory s h i x path LocalSource.emptyAdmissionCause budget)
    (finalize : Finalize memory s h i (checkWith x budget)) (positive : 0 < budget := by decide) :
    At (validate h x budget) s (fun out t => ∃ j,
      out = .error (.rejected LocalSource.emptyAdmissionCause) ∧
      (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x budget LocalSource.emptyAdmissionCause) := by
  obtain ⟨selected⟩ := current.selection
  have invariant := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
  refine (validatedStop (reason := (· = LocalSource.emptyAdmissionCause)) current received ?_ finalize).weaken ?_
  · intro u spool failed ctx t lock started
    obtain ⟨⟨job,issue⟩,rows⟩ := host u spool failed ctx t lock started
    obtain ⟨_,v,ran,rfl⟩ := source.attemptAt (c := parentController i path) (replay := false)
      selected invariant (Nat.lt_add_of_pos_right positive) issue
    exact ⟨_,v,ran,rows v ran,rfl,by decide,by decide⟩
  · rintro _ _ ⟨j,_,ret,live,refused,rfl⟩
    exact ⟨j,ret,source.frame.noAllowed,live,refused⟩

/-- A positive budget reaches the next-era guard, which refuses before
backend issuance. The normal refusal journal and report still advance. -/
theorem validate_unsupported_deployment {memory sdk root h i s x path budget}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (positive : 0 < budget) (unsupported : i.provider.rejectsNextEra path.state = true)
    (storage : GuardRefusalStorage memory s h i x path budget .signatureDeployment)
    (finalize : Finalize memory s h i (checkWith x budget)) :
    At (validate h x budget) s (fun out t => ∃ j,
      out = .error (.unsupported .deployment "historical signature deployment") ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x budget .signatureDeployment) := by
  refine (validatedStop (reason := (· = Failure.signatureDeployment)) current received ?_ finalize).weaken ?_
  · intro u spool failed ctx t lock started
    have room : (parentController i path).generation < i.generation + budget := Nat.lt_add_of_pos_right positive
    have guard : i.provider.rejectsNextEra (parentController i path).active.state = true := unsupported
    refine ⟨.signatureDeployment,t,?_,storage u spool failed ctx t lock started,rfl,by decide,by decide⟩
    rw [attemptWith_unsupportedEra room guard]
    rfl
  · rintro _ _ ⟨j,_,ret,live,stopped,rfl⟩
    exact ⟨j,ret,live,stopped⟩

/-- Adequately provisioned source-invalid input causes an actual public
consensus rejection, at the same original submission received into the
selected registry. No positive `Allowed` certificate for it is needed. -/
theorem validate_invalid {memory sdk root h i s x path f budget}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (source : BranchProbe.LocalSource.Invalid sdk i.provider path.state x.source f)
    (host : RefusalHost memory s h i x path f budget)
    (finalize : Finalize memory s h i (checkWith x budget)) (positive : 0 < budget := by decide) :
    At (validate h x budget) s (fun out t => ∃ j,
      out = .error (.rejected f) ∧ LiveAt memory sdk root h j t ∧ RefusedAt i j x budget f) := by
  obtain ⟨selected⟩ := current.selection
  have classification := source.consensus
  have notStale : Selection.classify f ≠ .stale := by rw [classification]; decide
  have notChecked : Selection.classify f ≠ .checked := by rw [classification]; decide
  refine (validatedStop (reason := (· = f)) current received ?_ finalize).weaken ?_
  · intro u spool failed ctx t lock started
    obtain ⟨⟨job,issue⟩,rows⟩ := host u spool failed ctx t lock started
    obtain ⟨_,v,ran,rfl,_⟩ := BranchProbe.LocalSource.invalid_attempt_at
      (c := parentController i path) (input := x.source) selected source (Nat.lt_add_of_pos_right positive) issue
    exact ⟨f,v,ran,rows v ran,rfl,notStale,notChecked⟩
  · rintro out t ⟨j,_,called,live,stopped,rfl⟩
    refine ⟨j,called.trans (congrArg Except.error ?_),live,stopped⟩
    cases source with
    | action _ bad =>
      rcases bad.cause with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl,invalid⟩
      · rfl
      · rfl
      · simp [checkError,branchError,invalid]
    | state _ _ bad =>
      obtain ⟨_,slot⟩ := bad.atSlot
      cases slot with
      | script | commitment => rfl
      | sapling _ _ safe | orchard _ _ safe | ironwood _ _ safe =>
        simp [checkError,refusal,branchError,Selection.classify,safe,
          show (Selection.Status.rejected == Selection.Status.rejected) = true by rfl]

private def JoinSplitStop (phgr : Zcash.Primitives.PHGR.SelectedKey)
    (groth : Zcash.Primitives.Groth16.SelectedSproutKey)
    (scope : MixedBlockValidation.Prepared) (jobs : List Zcash.Primitives.Historical.Job) (f : Failure) : Prop :=
  ∃ (call : JoinSplitPlan.ProofCall) (detail : JoinSplitPlan.Error),
    LocalOriginalFailuresJoinSplit.ReachedProof phgr groth scope jobs call ∧
    LocalOriginalFailuresJoinSplit.ProofCause call detail ∧ f = .finish (.joinSplitInputs detail)

private theorem JoinSplitStop.publicError {phgr groth scope jobs f budget} (source : JoinSplitStop phgr groth scope jobs f) :
    checkError budget f = .rejected f := by
  obtain ⟨call,detail,_,cause,rfl⟩ := source
  unfold LocalOriginalFailuresJoinSplit.ProofCause at cause
  split at cause
  · simp [checkError,refusal,branchError,cause.2.2.2]
  · simp [checkError,refusal,branchError,cause.2.2.2]
  · exact False.elim cause

def JoinSplitRejectionHost (memory : Memory) (entry : World) (h : Handle) (i : Index) (x : Submission)
    (path : Path) (budget : Nat := 1) : Prop :=
  ∀ s spool failed context t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] (checkWith x budget) spool failed context t →
    (∃ job, BranchProbe.LocalSource.IssueAt i.provider job t) ∧
    ∀ f u, attemptWith i.provider (i.generation + budget) (configured i.provider false false)
        (parentController i path) (BranchProbe.LocalSource.candidate x.source) t = .ok (.error f) u →
      RefusalRows i x path f context spool failed u

/-- Standalone PHGR and Groth16 rejection at the original transaction and
JoinSplit ordinals. The source premises fix the actual proof schedule and
earlier component checks but not the primitive verifier's diagnostic. -/
theorem validate_joinsplit_proof {memory sdk root h i s x path scope budget}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (selected : BranchProbe.LocalSource.StartupSelection sdk i.provider)
    (reached : BranchProbe.LocalSource.AuthorizationPrefix sdk path.state x.source scope)
    (action : LocalOriginalGates.ActionSource scope)
    (state : (LocalOriginalRows.selectedPlan i.provider scope).InputSource)
    (source : LocalOriginalFailuresJoinSplit.ProofFailure selected.phgr selected.groth16 scope
      (JoinSplitSignatures.wireJobs i.provider.joinSplitSignatures
        (externalJobs i.provider.state (i.provider.receiptMode.jobs scope))))
    (host : JoinSplitRejectionHost memory s h i x path budget)
    (finalize : Finalize memory s h i (checkWith x budget)) (positive : 0 < budget := by decide) :
    At (validate h x budget) s (fun out t => ∃ j call detail,
      out = .error (.rejected (.finish (.joinSplitInputs detail))) ∧
      LocalOriginalFailuresJoinSplit.ReachedProof selected.phgr selected.groth16 scope
        (JoinSplitSignatures.wireJobs i.provider.joinSplitSignatures
          (externalJobs i.provider.state (i.provider.receiptMode.jobs scope))) call ∧
      LocalOriginalFailuresJoinSplit.ProofCause call detail ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x budget (.finish (.joinSplitInputs detail))) := by
  refine (validatedStop (reason := JoinSplitStop selected.phgr selected.groth16 scope
    (JoinSplitSignatures.wireJobs i.provider.joinSplitSignatures
      (externalJobs i.provider.state (i.provider.receiptMode.jobs scope)))) current received ?_ finalize).weaken ?_
  · intro u spool failed ctx t lock started
    obtain ⟨⟨job,issue⟩,rows⟩ := host u spool failed ctx t lock started
    obtain ⟨out,v,attempt,call,detail,original,matching,rfl,classified⟩ :=
      BranchProbe.LocalSource.invalid_joinSplit_attempt_at
        (c := parentController i path) (x := BranchProbe.LocalSource.candidate x.source) (replay := false)
        selected reached action state source rfl (Nat.lt_add_of_pos_right positive) issue
    refine ⟨_,v,attempt,rows _ v attempt,⟨call,detail,original,matching,rfl⟩,?_,?_⟩
    all_goals rw [classified]; decide
  · rintro _ _ ⟨j,f,returned,live,stopped,original⟩
    have publicError := original.publicError (budget := budget)
    obtain ⟨call,detail,ordered,matching,rfl⟩ := original
    exact ⟨j,call,detail,returned.trans (congrArg Except.error publicError),ordered,matching,live,stopped⟩

def joinSplitSignatureCause (sdk : Deployment) (scope : MixedBlockValidation.Prepared)
    (call : JoinSplitPlan.AuthorizationCall) : Failure :=
  .finish (.joinSplitInputs (.localSignatureInvalid call.job.txIndex
    (sdk.adapter scope.prepared.era).label call.input))

/-- Standalone signature rejection after source-valid earlier proofs and
bound earlier signatures, retaining the exact original authorization. -/
theorem validate_joinsplit_signature {memory sdk root h i s x path scope proof call budget}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (reached : BranchProbe.LocalSource.AuthorizationPrefix sdk path.state x.source scope)
    (action : LocalOriginalGates.ActionSource scope)
    (state : (LocalOriginalRows.selectedPlan i.provider scope).InputSource)
    (proofs : JoinSplitPlan.ProofRoute.Source scope
      (JoinSplitSignatures.wireJobs i.provider.joinSplitSignatures
        (externalJobs i.provider.state (i.provider.receiptMode.jobs scope))) i.provider.proofRoute [] proof)
    (source : LocalOriginalFailuresJoinSplit.SignatureFailure sdk scope
      (externalJobs i.provider.state (i.provider.receiptMode.jobs scope)) proof call)
    (host : RefusalHost memory s h i x path (joinSplitSignatureCause sdk scope call) budget)
    (finalize : Finalize memory s h i (checkWith x budget)) (positive : 0 < budget := by decide) :
    At (validate h x budget) s (fun out t => ∃ j,
      out = .error (.rejected (joinSplitSignatureCause sdk scope call)) ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x budget (joinSplitSignatureCause sdk scope call)) := by
  obtain ⟨selected⟩ := current.selection
  refine (validatedStop (reason := (· = joinSplitSignatureCause sdk scope call)) current received ?_ finalize).weaken ?_
  · intro u spool failed ctx t lock started
    obtain ⟨⟨job,issue⟩,rows⟩ := host u spool failed ctx t lock started
    obtain ⟨out,v,ran,rfl⟩ := BranchProbe.LocalSource.invalid_joinSplit_signature_at
      (c := parentController i path) (x := BranchProbe.LocalSource.candidate x.source) (replay := false)
      selected reached action state proofs source (Nat.lt_add_of_pos_right positive) issue
    refine ⟨_,v,ran,rows v ran,rfl,?_,?_⟩
    · change Selection.Status.rejected ≠ .stale
      decide
    · change Selection.Status.rejected ≠ .checked
      decide
  · rintro _ _ ⟨j,_,ret,live,stopped,rfl⟩
    exact ⟨j,ret,live,stopped⟩

/-- Late finishing checks additionally need the real local tree and
capture references. They are distinct from the earlier issuer used by
ordinary proof, signature, Script and recovery refusals. -/
def LateRefusalHost (memory : Memory) (entry : World) (h : Handle) (i : Index) (x : Submission)
    (path : Path) (f : Failure) (budget : Nat := 1) : Prop :=
  ∀ s spool failed context t, CommandLock memory h entry s →
    Started s i.provider i.invocation [i.generation,i.revision] (checkWith x budget) spool failed context t →
    (∃ job, BranchProbe.LocalSource.FinishIssueAt i.provider job t) ∧
    ∀ u, attemptWith i.provider (i.generation + budget) (configured i.provider false false)
        (parentController i path) (BranchProbe.LocalSource.candidate x.source) t = .ok (.error f) u →
      RefusalRows i x path f context spool failed u

/-- A reached Sapling authorization or final state rule failure uses the
same public stored refusal and delivery transition as other local failures,
but its physical work includes the selected late finishing phase. -/
theorem validate_late_invalid {memory sdk root h i s x path f budget}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (source : BranchProbe.LocalSource.LateInvalid sdk i.provider path.state x.source f)
    (host : LateRefusalHost memory s h i x path f budget)
    (finalize : Finalize memory s h i (checkWith x budget)) (positive : 0 < budget := by decide) :
    At (validate h x budget) s (fun out t => ∃ j,
      out = .error (.rejected f) ∧ LiveAt memory sdk root h j t ∧ RefusedAt i j x budget f) := by
  obtain ⟨selected⟩ := current.selection
  refine (validatedStop (reason := fun e => e = f ∧ Selection.classify e = .rejected)
    current received ?_ finalize).weaken ?_
  · intro u spool failed ctx t lock started
    obtain ⟨⟨job,issue⟩,rows⟩ := host u spool failed ctx t lock started
    obtain ⟨out,v,ran,rfl,consensus⟩ := BranchProbe.LocalSource.late_invalid_attempt_for
      (c := parentController i path) (x := BranchProbe.LocalSource.candidate x.source) (replay := false)
      selected source rfl (Nat.lt_add_of_pos_right positive) issue
    refine ⟨f,v,ran,rows v ran,⟨rfl,consensus⟩,?_,?_⟩
    all_goals rw [consensus]; decide
  · rintro _ _ ⟨j,e,ret,live,stopped,rfl,consensus⟩
    refine ⟨j,ret.trans (congrArg Except.error ?_),live,stopped⟩
    cases source <;> first | rfl | exact saplingPublicError consensus | exact completionPublicError consensus

/-- With a zero budget the genuine checker stops before entering the
validator, but the normal invocation and mandatory report still occur. -/
theorem validate_zero_budget {memory sdk root h i s x path}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (storage : ∀ start spool failed context t, CommandLock memory h s start →
      Started start i.provider i.invocation [i.generation,i.revision] (checkWith x 0) spool failed context t →
      RefusalRows i x path .attemptBudget context spool failed t)
    (finalize : Finalize memory s h i (checkWith x 0)) :
    At (validate h x 0) s (fun out t => ∃ j, out = .error (.quota ⟨.attemptBudget,some 1,some 0,some 0⟩) ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x 0 .attemptBudget) := by
  refine (validatedStop (reason := (· = Failure.attemptBudget)) current received ?_ finalize).weaken ?_
  · intro u spool failed ctx t lock started
    refine ⟨.attemptBudget,t,?_,storage u spool failed ctx t lock started,rfl,by decide,by decide⟩
    simp [attemptWith, parentController, pureIO]
  · rintro _ _ ⟨j,_,out,after,stopped,rfl⟩
    exact ⟨j,out,after,stopped⟩

/-- Local wall-clock eligibility is a separate rule from wire reception
and independently failing consensus authorization. The preceding header
conditions identify when the clock guard, rather than a different header
rule, answers the original occurrence. -/
structure DeferredClock (state : State) (block : Zcash.Primitives.Historical.Block) (receivedAt : Nat) : Prop where
  parent : block.parentHash = state.tip
  version : 4 ≤ block.version
  window : block.time < 2 ^ 32 ∧ medianTimePast state.headers < block.time
  mtp : match state.profile.consensus.exceptions.mtpFutureFirstHeight with
    | none => True
    | some first => state.height + 1 < first ∨
      block.time ≤ medianTimePast state.headers + state.profile.consensus.exceptions.mtpFutureSeconds
  tooEarly : ¬ SourceLocalFuture block.time receivedAt state.profile.consensus.exceptions.localFutureSeconds

theorem DeferredClock.refusal {state block receivedAt} (clock : DeferredClock state block receivedAt) :
    headerChecks state block receivedAt = .error .localFuture ∧
      branchError (.prepare (.prepare .localFuture)) = .deferred .time :=
  ⟨(headerChecks_localFuture_iff state block receivedAt clock.parent clock.version clock.window clock.mtp).2
    clock.tooEarly,rfl⟩

theorem wrongParent_context {state : State} {block : Zcash.Primitives.Historical.Block} {receivedAt : Nat}
    (mismatch : block.parentHash ≠ state.tip) :
    headerChecks state block receivedAt = .error (.rejected .prepare .parent) ∧
      branchError (.prepare (.prepare (.rejected .prepare .parent))) = .selection .wrongContext := by
  refine ⟨?_,rfl⟩
  simp [headerChecks,require,mismatch,bind,Except.bind]

/-- The selected deployment and original projected header are independent
of both the reached pre-check stop and the host's issuance/storage service. -/
def ReachedHeader (sdk : Deployment) (parent : State) (input : Input) (f : Failure) : Prop :=
  ∃ (era : Zcash.Upgrades.Historical.Era) (commitments : MixedBlockCommitments.Result),
    BranchProbe.LocalSource.SupportedDeployment sdk parent era ∧
    BranchProbe.LocalSource.HeaderPrefix parent input era commitments ∧
    BranchProbe.LocalSource.HeaderStop parent input commitments.projection.block f

theorem validate_reached_header {memory sdk root h i s x path f budget}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (source : ReachedHeader sdk path.state x.source f) (host : RefusalHost memory s h i x path f budget)
    (finalize : Finalize memory s h i (checkWith x budget)) (positive : 0 < budget := by decide) :
    At (validate h x budget) s (fun out t => ∃ j,
      out = .error (checkError budget f) ∧ LiveAt memory sdk root h j t ∧ RefusedAt i j x budget f) := by
  obtain ⟨selected⟩ := current.selection
  obtain ⟨era,commitments,deployment,reached,cause⟩ := source
  have invariant := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
  refine (validatedStop (reason := (· = f)) current received ?_ finalize).weaken ?_
  · intro u spool failed ctx t lock started
    obtain ⟨⟨job,issue⟩,rows⟩ := host u spool failed ctx t lock started
    obtain ⟨_,v,ran,rfl⟩ := BranchProbe.LocalSource.header_attempt_at
      (c := parentController i path) (x := BranchProbe.LocalSource.candidate x.source) (replay := false)
      selected invariant deployment reached cause (Nat.lt_add_of_pos_right positive) issue
    exact ⟨f,v,ran,rows v ran,rfl,cause.notStale,cause.notChecked⟩
  · rintro _ _ ⟨j,_,ret,live,stopped,rfl⟩
    exact ⟨j,ret,live,stopped⟩

/-- Neither the local clock nor a different selected parent is a
consensus-invalid original. These are separate reached header exits. -/
def HeaderUnavailable (sdk : Deployment) (parent : State) (input : Input) (f : Failure) : Prop :=
  ReachedHeader sdk parent input f ∧
    (f = BranchProbe.LocalSource.headerClockCause ∨ f = BranchProbe.LocalSource.headerParentCause)

theorem HeaderUnavailable.boundary {sdk parent input f} (unavailable : HeaderUnavailable sdk parent input f) :
    checkError 1 f = .deferred .time ∨ checkError 1 f = .selection .wrongContext := by
  rcases unavailable.2 with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

theorem validate_stale_generation {memory sdk root h i j s x path}
    (current : LiveAt memory sdk root h j s) (received : ReceivedAt h i x path)
    (retired : i.generation ≠ j.generation) (budget : Nat := 1) :
    At (validate h x budget) s (fun out t => out = .error .stale ∧ LiveAt memory sdk root h j t) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  unfold validate
  unfoldHistorical checkInput
  refine (withLive_at cell session ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u locked ready
  obtain ⟨v,key,transfer⟩ := memory.sameKey (handleKey h) ready
  have ptr : ((handleKey h).ptrEq ((historical% Submission.key) x) : IO Bool) u = .ok true v := by
    rw [received.key]; exact lifted key
  have owned : (historical% owns) h j.book x u = .ok false v := by
    unfoldHistorical owns
    have retiredBit : (i.book.current.generation == j.book.current.generation) = false := by
      change (i.generation == j.generation) = false
      simp [retired]
    simp only [received.generation,bindIO,EST.bind,ptr,pureIO,retiredBit,Bool.false_and]
  apply bind_at owned
  exact At.pure ⟨⟨memory.held_of transfer locked,.keep⟩,fun _ stored _ =>
    ⟨rfl,(sessionPrivate% LiveAt.mk) ⟨live,stored,coordinates,session,controller⟩
      current.selection current.registry⟩⟩

/-- Refusal retires the submission, not its notice. A fresh reception with
the same original bytes and a later clock gets the same rank, using the
actual current generation and revision. -/
theorem receive_retry_after_refusal {memory sdk root h i j s x path budget f parent input}
    (after : LiveAt memory sdk root h j s) (received : ReceivedAt h i x path)
    (refused : RefusedAt i j x budget f) (parentAt : RetainedAt h j parent path)
    (rank : parent.rank = x.parent) (framed : Framed input) (bytes : input.raw = x.source.raw)
    (later : x.source.receivedAt ≤ input.receivedAt) (clock : input.receivedAt < 2 ^ 64)
    (flag : FlagRead memory s h j (.receive ⟨parent.rank,input⟩ wireRefusal))
    (finalize : Finalize memory s h j (.receive ⟨parent.rank,input⟩ wireRefusal)) :
    At (receive h parent input) s (fun out t => ∃ submitted k,
      out = .ok submitted ∧ submitted.source = input ∧ submitted.parent = parent.rank ∧
      submitted.rank = x.rank ∧ k.book = j.book ∧ LiveAt memory sdk root h k t ∧
      ReceivedAt h k submitted path ∧ k.provider = j.provider ∧
      ∃ delivery, ReportedAt j k (.receive ⟨parent.rank,input⟩ wireRefusal) false 0 delivery) := by
  obtain ⟨original,registered,associated⟩ := received.registered
  have registration : j.book.notices.lookup x.rank = some ⟨parent.rank,original⟩ := by
    rw [refused.retained.notices,rank,registered]
  have first : Selection.first j.book ⟨parent.rank,input⟩ = some x.rank := by
    have same : (⟨parent.rank,input⟩ : Selection.Notice).key = (⟨x.parent,x.source⟩ : Selection.Notice).key :=
      congrArg₂ Prod.mk rank bytes
    rw [Selection.first,refused.retained.notices,same]
    exact received.identity
  have pending : Selection.findTip j.book x.rank = none := by
    simpa only [Selection.findTip,refused.retained.tips] using received.pending
  have bounded : x.rank ≤ j.book.notices.length := refused.retained.notices.symm ▸ received.position
  exact receive_again after parentAt framed ⟨bytes.trans associated.1,associated.2.1.trans later,clock⟩
    first registration pending bounded flag finalize

theorem install_stale_after_refusal {memory sdk root h i j s x checkedBudget f ticket winner}
    (after : LiveAt memory sdk root h j s) (stopped : RefusedAt i j x checkedBudget f)
    (nomination : NominatedAt h i ticket winner) (budget : Option Nat := none) :
    At (install h ticket budget) s (fun out t => out = .error .stale ∧ LiveAt memory sdk root h j t) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := after.storage
  unfold install
  refine (withLive_at cell session ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u locked ready
  obtain ⟨v,key,transfer⟩ := memory.sameKey (handleKey h) ready
  have ptr : ((handleKey h).ptrEq ((historical% Ticket.key) ticket) : IO Bool) u = .ok true v := by
    rw [nomination.owner]; exact lifted key
  rw [stopped.outstanding,nomination.saved]
  apply bind_at ptr
  have stale : ((Selection.ticket i.book winner).generation == j.book.current.generation) = false := by
    change (i.generation == j.generation) = false
    rw [stopped.generation]
    simp
  simp only [stale,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  exact At.pure ⟨⟨memory.held_of transfer locked,.keep⟩,fun _ stored _ => ⟨rfl,
    (sessionPrivate% LiveAt.mk) ⟨live,stored,coordinates,session,controller⟩ after.selection after.registry⟩⟩

private theorem classify_stops (f : Failure) :
    Selection.classify f ≠ .checked ∧ Selection.classify f ≠ .stale := by
  unfold Selection.classify
  split <;> (try (constructor <;> decide)) <;> split <;> (constructor <;> decide)

private theorem checked_of_execute {i x path spool failed ctx step}
    (received : ReceivedAt h i x path)
    (returned : Returned (TypedSelection.execute i.provider ctx spool failed i.run (checkCommand x)) step)
    (status : step.status = .checked) :
    ∃ checked, Returned (attemptWith i.provider (i.generation+1) (configured i.provider false false)
        (parentController i path) (BranchProbe.LocalSource.candidate x.source)) (.ok checked) := by
  obtain ⟨s,t,ran⟩ := returned
  let parent := parentController i path
  let raw := BranchProbe.LocalSource.candidate x.source
  let checker := attemptWith i.provider (i.generation+1) (configured i.provider false false)
  let wrapped := persistAttempt ctx spool failed checker
  change TypedSelection.execute i.provider ctx spool failed i.run (.check x.rank raw (some 1)) s = _ at ran
  unfold TypedSelection.execute at ran
  change (Selection.completeM wrapped i.book x.rank raw >>= _) s = _ at ran
  obtain ⟨_,u,completed,_⟩ := returned_bind ran
  rw [Selection.completeM,checkedContext received] at completed
  obtain ⟨result,v,attempted,_⟩ := returned_bind completed
  change wrapped parent raw s = .ok result v at attempted
  cases result with
  | ok checked =>
    exact ⟨checked,persistAttempt_readback ⟨s,v,attempted⟩⟩
  | error f =>
    have stops := classify_stops f
    have exactStep := TypedSelection.execute_check_stopped (budget := some 1)
      (checkedContext received) stops.2 stops.1 attempted
    have stepEq := (EST.Out.ok.inj (ran.symm.trans exactStep)).1
    rw [stepEq] at status
    exact (stops.1 status).elim

private theorem checkedCallback {h x budget selected step r}
    (returned : (historical% checkResult) h x budget selected step = .ok r) : step.status = .checked := by
  unfoldHistoricalAt checkResult at returned
  split at returned
  · cases returned
  · by_contra refused
    have no := notCheckedBool refused
    simp only [no,Bool.false_eq_true,↓reduceIte] at returned
    change Except.error _ = .ok r at returned
    cases returned

set_option maxHeartbeats 600000 in
/-- A successful public call excludes a dropped mandatory spool and
projects the checker answer of that very invocation. It does not rerun
validation, trust sink content, or assume a source-success premise. -/
theorem validate_worker_checked {memory sdk root h i s t x path r}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (actual : validate h x 1 s = .ok (.ok r) t) :
    ∃ checked, Returned (attemptWith i.provider (i.generation+1) (configured i.provider false false)
      (parentController i path) (BranchProbe.LocalSource.candidate x.source)) (.ok checked) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  unfold validate at actual
  unfoldHistoricalAt checkInput at actual
  obtain ⟨u,v,after,_,ready,action⟩ := withLive_readback cell session actual
  obtain ⟨w,key,transfer⟩ := memory.sameKey (handleKey h) ready
  have owned : (historical% owns) h i.book x u = .ok true w := by
    unfoldHistorical owns
    have ptr : ((handleKey h).ptrEq ((historical% Submission.key) x) : IO Bool) u = .ok true w := by
      rw [received.key]; exact lifted key
    simp only [received.generation,received.revision,bindIO,EST.bind,ptr,beq_self_eq_true,
      Index.generation,Index.revision,pureIO,Bool.and_self]
  simp only [bindIO,EST.bind,owned,↓reduceIte,List.isEmpty_nil,Bool.not_true] at action
  unfoldHistoricalAt checked at action
  let answer := fun (_ : RawLive) (selected : SelectionProbe.Session) (step : SelectionProbe.Transition)
      (saved : Bool) (_ : Delivery) =>
    if saved then (historical% checkResult) h x 1 selected step else .error (.operational .spool "mandatory spool")
  change (historical% perform) live i.run (checkCommand x) answer w = .ok (after,.ok r) v at action
  obtain ⟨spool,failed,context,step,saved,selected,_,raw,callback⟩ :=
    perform_success_readback (command := checkCommand x) (answer := answer)
      (memory.available_of transfer ready) controller action
  cases saved
  · change Except.error (.operational .spool "mandatory spool" : Error) = .ok r at callback
    cases callback
  · have good : step.status = .checked := checkedCallback callback
    have provider : RawLive.provider live = i.provider := (congrArg Index.provider coordinates).symm
    rw [provider] at raw
    unfold TypedSelection.runSealed at raw
    exact checked_of_execute received (sealSelected_readback raw).1 good

theorem validate_checked_original {memory sdk root h i s t x path r}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (actual : validate h x 1 s = .ok (.ok r) t) :
    ∃ checked : Checked (parentController i path) (BranchProbe.LocalSource.candidate x.source),
      BranchProbe.LocalSource.CheckedOriginal i.provider (recorded checked) := by
  obtain ⟨selected⟩ := current.selection
  obtain ⟨checked,ran⟩ := validate_worker_checked current received actual
  exact ⟨checked,BranchProbe.LocalSource.checked_original selected ran⟩

/-- Invert an actual sealed public success to the receipt-free source
judgment of its checked edge. Supplementary cache and authorization facts
do not assert an accepted state or a successful checker equation. -/
theorem validate_allowed_original {memory sdk root h i s t x path r}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (actual : validate h x 1 s = .ok (.ok r) t)
    (independent : ∀ checked : Checked (parentController i path) (BranchProbe.LocalSource.candidate x.source),
      BranchProbe.LocalSource.CheckedSourceFacts sdk (recorded checked)) :
    ∃ checked : Checked (parentController i path) (BranchProbe.LocalSource.candidate x.source),
      BranchProbe.LocalSource.CheckedOriginal i.provider (recorded checked) ∧
      Valid sdk path.state x.source (recorded checked).after := by
  obtain ⟨checked,readback⟩ := validate_checked_original current received actual
  exact ⟨checked,readback,readback.allowed (independent checked)⟩

/-- The selected source supports early local gates and standalone
JoinSplit signatures at an exact original cause. No later state certificate
is needed for either. Proof-check diagnostics themselves may be selected
by the worker; `validate_joinsplit_proof` handles that existential family. -/
inductive IssuedRefusal (sdk : Deployment) (providers : Providers) (parent : State) (input : Input) :
    Failure → Prop
  | early {f} : BranchProbe.LocalSource.Invalid sdk providers parent input f →
      IssuedRefusal sdk providers parent input f
  | headerVersion : ReachedHeader sdk parent input BranchProbe.LocalSource.headerVersionCause →
      IssuedRefusal sdk providers parent input BranchProbe.LocalSource.headerVersionCause
  | joinSplitSignature {scope proof call} :
      BranchProbe.LocalSource.AuthorizationPrefix sdk parent input scope →
      LocalOriginalGates.ActionSource scope →
      (LocalOriginalRows.selectedPlan providers scope).InputSource →
      JoinSplitPlan.ProofRoute.Source scope
        (JoinSplitSignatures.wireJobs providers.joinSplitSignatures
          (externalJobs providers.state (providers.receiptMode.jobs scope))) providers.proofRoute [] proof →
      LocalOriginalFailuresJoinSplit.SignatureFailure sdk scope
        (externalJobs providers.state (providers.receiptMode.jobs scope)) proof call →
      IssuedRefusal sdk providers parent input (joinSplitSignatureCause sdk scope call)

inductive RefusedSource (sdk : Deployment) (providers : Providers) (parent : State) (input : Input) :
    Failure → Prop
  | issued {f} : IssuedRefusal sdk providers parent input f →
      RefusedSource sdk providers parent input f
  | late {f} : BranchProbe.LocalSource.LateInvalid sdk providers parent input f →
      RefusedSource sdk providers parent input f

def RefusedSource.Support (memory : Memory) (entry : World) (h : Handle) (i : Index) (x : Submission)
    (path : Path) (sdk : Deployment) (f : Failure) (budget : Nat := 1) : Prop :=
  (IssuedRefusal sdk i.provider path.state x.source f → RefusalHost memory entry h i x path f budget) ∧
  (BranchProbe.LocalSource.LateInvalid sdk i.provider path.state x.source f → LateRefusalHost memory entry h i x path f budget)

theorem validate_refused_source {memory sdk root h i s x path f budget}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (source : RefusedSource sdk i.provider path.state x.source f)
    (host : RefusedSource.Support memory s h i x path sdk f budget)
    (finalize : Finalize memory s h i (checkWith x budget)) (positive : 0 < budget := by decide) :
    At (validate h x budget) s (fun out t => ∃ j,
      out = .error (.rejected f) ∧ LiveAt memory sdk root h j t ∧ RefusedAt i j x budget f) := by
  cases source with
  | late reached => exact validate_late_invalid current received reached (host.2 reached) finalize positive
  | issued issued =>
    have services := host.1 issued
    cases issued with
    | early reached => exact validate_invalid current received reached services finalize positive
    | headerVersion reached => exact validate_reached_header current received reached services finalize positive
    | joinSplitSignature reached action state proofs signature =>
      exact validate_joinsplit_signature current received reached action state proofs signature services finalize positive

/-- This judgment covers original source edges or a reached source-invalid
occurrence in the supported deterministic families. It does not conflate
absence of such a judgment with invalidity, or decide the supported domain
by running the public validation function. -/
inductive SourceJudgment (sdk : Deployment) (providers : Providers) (parent : State) (source : Input) : Prop
  | valid (child) : Valid sdk parent source child → SourceJudgment sdk providers parent source
  | invalid (cause) : RefusedSource sdk providers parent source cause →
      SourceJudgment sdk providers parent source

/-- Two-sided correspondence on the source-classified local domain at an
actual submission. Well-formed reception and adequate host support are
separate. Matching uses the actual retained successor and the preserved
typed cause, not diagnostic text or a checked-but-unpublished chain tip. -/
theorem validate_iff_source {memory sdk root h i s x path}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : SourceJudgment sdk i.provider path.state x.source)
    (positive : ∀ child (source : Valid sdk path.state x.source child), CheckHost memory s sdk h i x path child source)
    (negative : ∀ f, RefusedSource sdk i.provider path.state x.source f →
      RefusedSource.Support memory s h i x path sdk f)
    (finalize : Finalize memory s h i (checkCommand x)) :
    (∀ child, Valid sdk path.state x.source child ↔
      ∃ (r : Retained) (t : World), validate h x 1 s = .ok (.ok r) t ∧ r.state = child) ∧
    (∀ f, RefusedSource sdk i.provider path.state x.source f ↔
      ∃ t, validate h x 1 s = .ok (.error (.rejected f)) t) := by
  constructor
  · intro child
    constructor
    · intro valid
      obtain ⟨out,t,run,r,j,rfl,_,_,_,_,_,state,_⟩ :=
        validate_complete current received valid (positive child valid) finalize
      exact ⟨r,t,run,state⟩
    · rintro ⟨r,t,actual,state⟩
      cases domain with
      | valid next valid =>
        obtain ⟨out,u,run,accepted,j,rfl,_,_,_,_,_,checkedState,_⟩ :=
          validate_complete current received valid (positive next valid) finalize
        have same := Except.ok.inj (EST.Out.ok.inj (actual.symm.trans run)).1
        exact (checkedState.symm.trans ((congrArg Retained.state same).symm.trans state)) ▸ valid
      | invalid cause fail =>
        obtain ⟨out,u,run,_,rfl,_⟩ := validate_refused_source current received fail (negative cause fail) finalize
        cases (EST.Out.ok.inj (actual.symm.trans run)).1
  · intro f
    constructor
    · intro invalid
      obtain ⟨out,t,run,_,rfl,_⟩ := validate_refused_source current received invalid (negative f invalid) finalize
      exact ⟨t,run⟩
    · rintro ⟨t,actual⟩
      cases domain with
      | valid child valid =>
        obtain ⟨out,u,run,r,_,rfl,_⟩ := validate_complete current received valid (positive child valid) finalize
        cases (EST.Out.ok.inj (actual.symm.trans run)).1
      | invalid cause invalid =>
        obtain ⟨out,u,run,_,rfl,_⟩ := validate_refused_source current received invalid (negative cause invalid) finalize
        have eq := Error.rejected.inj (Except.error.inj (EST.Out.ok.inj (actual.symm.trans run)).1)
        exact eq.symm ▸ invalid

/-- Source rejection of a standalone proof, before the checker selects its
detailed typed diagnostic at the original call. -/
def JoinSplitProofSource (sdk : Deployment) (providers : Providers) (parent : State) (input : Input) : Prop :=
  ∃ (selected : BranchProbe.LocalSource.StartupSelection sdk providers) (scope : MixedBlockValidation.Prepared),
    BranchProbe.LocalSource.AuthorizationPrefix sdk parent input scope ∧
    LocalOriginalGates.ActionSource scope ∧ (LocalOriginalRows.selectedPlan providers scope).InputSource ∧
    LocalOriginalFailuresJoinSplit.ProofFailure selected.phgr selected.groth16 scope
      (JoinSplitSignatures.wireJobs providers.joinSplitSignatures
        (externalJobs providers.state (providers.receiptMode.jobs scope)))

/-- Independent cause at an original occurrence, including proof families
whose exact verifier diagnostic is known only after the reached check. -/
def ApplicableRejection (sdk : Deployment) (providers : Providers) (parent : State) (input : Input)
    (f : Failure) : Prop :=
  RefusedSource sdk providers parent input f ∨
  ∃ (selected : BranchProbe.LocalSource.StartupSelection sdk providers) (scope : MixedBlockValidation.Prepared),
    BranchProbe.LocalSource.AuthorizationPrefix sdk parent input scope ∧
    LocalOriginalGates.ActionSource scope ∧ (LocalOriginalRows.selectedPlan providers scope).InputSource ∧
    JoinSplitStop selected.phgr selected.groth16 scope
      (JoinSplitSignatures.wireJobs providers.joinSplitSignatures
        (externalJobs providers.state (providers.receiptMode.jobs scope))) f

/-- The combined deterministic relation with a selected proof's specific
diagnostic left existential. Every actual public acceptance carries the
same `Valid` and returned world as forward completeness, every rejection
has an independently applicable source cause, and all supplied cases
reach their respective public outcome under the stated physical service. -/
theorem validate_public_outcomes {memory sdk root h i s x path}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : SourceJudgment sdk i.provider path.state x.source ∨
      JoinSplitProofSource sdk i.provider path.state x.source ∨
      ∃ f, HeaderUnavailable sdk path.state x.source f)
    (positive : ∀ child (source : Valid sdk path.state x.source child), CheckHost memory s sdk h i x path child source)
    (negative : ∀ f, RefusedSource sdk i.provider path.state x.source f →
      RefusedSource.Support memory s h i x path sdk f)
    (proofStorage : JoinSplitProofSource sdk i.provider path.state x.source → JoinSplitRejectionHost memory s h i x path)
    (boundary : ∀ f, HeaderUnavailable sdk path.state x.source f → RefusalHost memory s h i x path f)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t =>
      (∃ child retained j, out = .ok retained ∧ Valid sdk path.state x.source child ∧
        ValidatedAt memory sdk root h i j x path child retained t) ∨
      (∃ f j, out = .error (.rejected f) ∧ ApplicableRejection sdk i.provider path.state x.source f ∧
        LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 f) ∨
      (∃ f j, out = .error (checkError 1 f) ∧ HeaderUnavailable sdk path.state x.source f ∧
        LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 f)) := by
  rcases domain with known | proof | ⟨f,unavailable⟩
  · cases known with
    | valid child edge =>
      exact (validate_complete current received edge (positive child edge) finalize).weaken
        (by rintro _ _ ⟨r,j,out,success⟩; exact .inl ⟨child,r,j,out,edge,success⟩)
    | invalid cause rejected =>
      exact (validate_refused_source current received rejected (negative cause rejected) finalize).weaken
        (by rintro _ _ ⟨j,out,live,stopped⟩; exact .inr (.inl ⟨cause,j,out,.inl rejected,live,stopped⟩))
  · have host := proofStorage proof
    obtain ⟨selected,scope,reached,action,state,failed⟩ := proof
    refine (validate_joinsplit_proof current received selected reached action state failed host finalize).weaken ?_
    rintro _ _ ⟨j,call,detail,out,original,matching,live,stopped⟩
    exact .inr (.inl ⟨_,j,out,.inr ⟨selected,scope,reached,action,state,call,detail,original,matching,rfl⟩,live,stopped⟩)
  · refine (validate_reached_header current received unavailable.1 (boundary f unavailable) finalize).weaken ?_
    rintro _ _ ⟨j,out,live,stopped⟩
    exact .inr (.inr ⟨f,j,out,unavailable,live,stopped⟩)

/-- The caller of the next operation gets the actual world returned after
recording the refusal, delivering its report (if requested) and unlocking.
It does not get the old generation or a separately reconstructed book. -/
theorem validate_invalid_then {memory sdk root h i s x path f}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (source : BranchProbe.LocalSource.Invalid sdk i.provider path.state x.source f)
    (host : RefusalHost memory s h i x path f) (finalize : Finalize memory s h i (checkCommand x))
    {next : Except Error Retained → IO α} {post}
    (continuation : ∀ j t, LiveAt memory sdk root h j t → RefusedAt i j x 1 f →
      At (next (.error (.rejected f))) t post) :
    At (validate h x >>= next) s post := by
  apply (validate_invalid current received source host finalize).bind
  rintro _ t ⟨j,rfl,live,refused⟩
  exact continuation j t live refused

end Zcash.Validator.Historical.Proofs
