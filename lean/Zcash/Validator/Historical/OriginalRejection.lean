import Zcash.Validator.Historical.DecisionDomainReadback
import Zcash.Runtime.Historical.LocalIndexedRejectionSapling
import Zcash.Runtime.Historical.LocalIndexedRejectionCompletion
import Zcash.Runtime.Historical.LocalIndexedRejectionState
import Zcash.Runtime.Historical.LocalIndexedRejectionInspect
import Zcash.Runtime.Historical.LocalIndexedRejectionStages
import Zcash.Validator.Historical.OriginalResidual
import Zcash.Runtime.Historical.LocalPreparationBlock

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe Zcash.Validation.Historical
open WorkerReplay WorkerAuthorization WorkerPreparation

/-- An original-byte Sapling obligation at the exact position in the mixed
V4/V5/V6 schedule. The failed key/signature/proof field lives in the
original transaction, not in an authorizer receipt. -/
def OriginalSaplingObligation (p : Providers) (scope : MixedBlockValidation.Prepared) (raw : ByteArray)
    (f : Failure) : Prop :=
  ∃ (keys : SaplingGroth16.Keys) (index : Nat) (job : Zcash.Primitives.Historical.Job)
    (reason : SaplingGroth16.InventoryError Zcash.Primitives.Groth16.CheckError),
    p.localSapling = some keys ∧ f = localSaplingFailure (.authorization (.authorization job reason)) ∧
    (scope.prepared.jobs.filter fun j => j.kind == .sapling)[index]? = some job ∧
    SaplingGroth16.IndexedObligation keys scope raw job reason

private theorem saplingRejection_classifies {e : SaplingGroth16.LocalError}
    (actual : checkError 1 (localSaplingFailure (.authorization e)) = .rejected (localSaplingFailure (.authorization e))) :
    Selection.classify (localSaplingFailure (.authorization e)) = .rejected := by
  cases e with
  | association => cases actual
  | authorization job reason =>
    cases reason with
    | signature e =>
      cases e with
      | fields _ e => cases e <;> first | rfl | cases actual
      | _ => first | rfl | cases actual
    | shape => cases actual
    | proof _ _ e => cases e <;> first | rfl | cases actual

private theorem saplingObligation_of_pure {sdk p parent input scope calls job ready token e}
    (selected : LocalSource.StartupSelection sdk p) (prep : LocalSource.Preparation parent input scope)
    (failed : LocalSource.originalDecisionFinish p scope token calls job ready = .error (.sapling e))
    (mapped : checkError 1 (localSaplingFailure (.authorization e)) = .rejected (localSaplingFailure (.authorization e))) :
    OriginalSaplingObligation p scope input.raw (localSaplingFailure (.authorization e)) := by
  obtain ⟨index,job,error,rfl,indexed,obligation⟩ := SaplingGroth16.indexedObligation_of_checkLocal prep
    (LocalSource.saplingError_of_decision selected.startup.action selected.sapling failed)
    (saplingRejection_classifies mapped)
  exact ⟨_,index,job,error,selected.sapling,rfl,indexed,obligation⟩

open WorkerCompletion

/-- The selected completion folds, commitments and state tests refer to the
exact original authorizer vector and invocation. -/
def OriginalCompletionFailure (p : Providers) (scope : MixedBlockValidation.Prepared)
    (calls : Exchanges Transport) (job : Nat) (ready : MixedBlockValidation.SproutReady scope)
    (reason : RejectReason) : Prop :=
  ∃ (completed : Completion) (prior : BeforeHistory IndexedInterpretations p.receiptMode job calls.noteJob scope
    calls.receipts ready completed), OriginalCompletionObligation prior reason

/-- Re-read a finisher stop after deriving its exact pure result from the
actual configured worker. A typed inspection failure is operational, never
a witness for a signature/proof/point or installer rejection. -/
inductive OriginalFinisherCause (p : Providers) (scope : MixedBlockValidation.Prepared) (raw : ByteArray)
    (calls : Exchanges Transport) (job : Nat) (ready : MixedBlockValidation.SproutReady scope)
    (world : WorkerReplay.World) :
    Except Ironwood.FinishError (Ironwood.Finished p.checkAction) → Failure → Prop where
  | sapling {e} : OriginalSaplingObligation p scope raw (localSaplingFailure (.authorization e)) →
      OriginalFinisherCause p scope raw calls job ready world (.error (.sapling e))
        (localSaplingFailure (.authorization e))
  | completion {r t} : (calls.inspect (.error (.completion r))).run world = .ok (.ok ()) t →
      OriginalCompletionFailure p scope calls job ready r →
      OriginalFinisherCause p scope raw calls job ready world (.error (.validation (.completion r))) (.finish (.completion r))

def OriginalFinisherReadback (p : Providers) (scope : MixedBlockValidation.Prepared) (raw : ByteArray)
    (f : Failure) : Prop :=
  ∃ (calls : Exchanges Transport) (ready : MixedBlockValidation.SproutReady scope)
    (token : Ironwood.Preauthorized p.checkAction p.actionMode scope) (job : Nat) (world : WorkerReplay.World),
    LocalSource.OriginalDecisionRows p scope calls ∧
    OriginalFinisherCause p scope raw calls job ready world (LocalSource.originalDecisionFinish p scope token calls job ready) f

private theorem noncompletionDiagnostic_of_public {e}
    (mapped : checkError 1 (.finish e) = .rejected (.finish e))
    (noncompletion : ∀ r, e ≠ .completion r) : LocalSource.NoncompletionDiagnostic e := by
  cases e with
  | completion r => exact (noncompletion r rfl).elim
  | scriptExecution e => cases e <;> first | exact .script | cases mapped
  | sproutConstruction e => cases e <;> first | exact .sprout | cases mapped
  | joinSplitInputs e =>
    cases e <;> first | exact .joinSignature | exact .phgr | exact .groth | cases mapped
  | _ => cases mapped

private theorem completionObligation_of_pure {sdk p scope calls job ready token reason}
    (selected : LocalSource.StartupSelection sdk p)
    (failed : LocalSource.originalDecisionFinish p scope token calls job ready = .error (.validation (.completion reason)))
    (mapped : checkError 1 (.finish (.completion reason)) = .rejected (.finish (.completion reason))) :
    OriginalCompletionFailure p scope calls job ready reason := by
  have choice : p.actionMode.receiptMode p.localSapling.isSome = p.receiptMode := by
    rw [selected.startup.action, selected.startup.receiptMode, selected.sapling]
    rfl
  have receipt : reason ≠ .receipt := fun h => by cases h; cases mapped
  have native : reason ≠ .nativeInvalid := fun h => by cases h; cases mapped
  exact originalCompletion_of_finish selected.startup.action selected.startup.receiptMode choice failed receipt native

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Read the actual pure finisher and its separately reached inspection.
Only its unsuperseded semantic result witnesses a failed original rule. -/
theorem PreparedRejectionReadbackAt.finisher {sdk p c input scope entry stop f}
    (selected : LocalSource.StartupSelection sdk p) (prep : LocalSource.Preparation c.active.state input scope)
    (source : PreparedRejectionReadbackAt sdk p c input scope entry stop .finish f)
    (mapped : checkError 1 f = .rejected f) : OriginalFinisherReadback p scope input.raw f := by
  obtain ⟨_,t,u,b,issued,_,gate,_⟩ := source
  cases gate with
  | @finish ready token calls begin endWorld result _ _ _ auth _ checked stopped =>
    have auth : ((configured p false false b).authorize scope []).run u = .ok (.ok calls) begin := auth
    have rows := LocalSource.originalDecisionRows_of_authorize selected.startup ⟨entry,t,issued⟩ ⟨u,begin,auth⟩
    let job := (configured p false false b).job
    have ran := rows.finish selected.startup.receiptMode token job ready begin
    have equal := (EST.Out.ok.inj (checked.symm.trans ran)).1
    refine ⟨calls,ready,token,job,endWorld,rows,?_⟩
    cases stopped with
    | @sapling e =>
      have pureBad := (Except.ok.inj equal).symm
      rw [pureBad]
      exact .sapling (saplingObligation_of_pure selected prep pureBad mapped)
    | @validation e _ inspected =>
      have pureBad := (Except.ok.inj equal).symm
      rw [pureBad]
      by_cases same : ∃ reason, e = .completion reason
      · obtain ⟨reason,rfl⟩ := same
        exact .completion inspected (completionObligation_of_pure selected pureBad mapped)
      · have semantic := noncompletionDiagnostic_of_public mapped (fun r h => same ⟨r,h⟩)
        have pureDecision := LocalSource.originalDecisionFinish_cases (calls := calls) (job := job) (ready := ready)
          token selected.startup.action selected.sapling
        rw [pureBad] at pureDecision
        cases pureDecision with
        | sproutGuard _ guard =>
          unfold MixedBlockValidation.checkSproutRefusalFor at guard
          split at guard <;> (try split at guard) <;> cases guard
          cases semantic
        | stagedStop _ _ failed => exact (rows.noStagedNoncompletion selected.startup prep failed semantic).elim
    | action =>
      have pureDecision := LocalSource.originalDecisionFinish_cases (calls := calls) (job := job) (ready := ready)
        token selected.startup.action selected.sapling
      rw [← Except.ok.inj equal] at pureDecision
      cases pureDecision
    | inspectValidation inspected | inspectSuccess inspected =>
      have operational := LocalSource.originalInspection_operational selected.startup ⟨entry,t,issued⟩ ⟨u,begin,auth⟩ inspected
      subst f
      cases mapped
    | transport => cases equal

private theorem recoveryContract {r}
    (mapped : checkError 1 (.localRecovery r) = .rejected (.localRecovery r)) : r.contractFailure = false := by
  cases h : r.contractFailure with
  | false => rfl
  | true => simp [checkError, branchError, Selection.classify, h, statusError,
      show (Selection.Status.blocked == Selection.Status.rejected) = false from rfl] at mapped

/-- Each constructor carries the original source witness for its state,
signature, or proof obligation. There is no residual-service constructor. -/
inductive OriginalAuthorizationObligation (sdk : Deployment) (p : Providers) (parent : State)
    (scope : MixedBlockValidation.Prepared) (raw : ByteArray) : Failure → Prop where
  | script {tx input cause} : LocalSource.StateScriptFailure ⟨p.state,p.receiptMode,scope⟩ tx input cause →
      OriginalAuthorizationObligation sdk p parent scope raw (.finish (.scriptExecution (.script tx input cause)))
  | commitment : LocalSource.StateCommitmentFailure ⟨p.state,p.receiptMode,scope⟩ →
      OriginalAuthorizationObligation sdk p parent scope raw (.prepare .headerCommitment)
  | header {r} : LocalSource.IndexedHeaderFailure ⟨p.state,p.receiptMode,scope⟩ r →
      OriginalAuthorizationObligation sdk p parent scope raw (.localHeader r)
  | recovery {r} : LocalSource.IndexedRecoveryFailure ⟨p.state,p.receiptMode,scope⟩ r →
      OriginalAuthorizationObligation sdk p parent scope raw (.localRecovery r)
  | sprout {tx js} : OriginalSproutAnchor parent scope tx js →
      OriginalAuthorizationObligation sdk p parent scope raw (.finish (.sproutConstruction (.unknownAnchor tx js)))
  | signature {tx label message} :
      OriginalJoinSplitSignature sdk scope raw (.localSignatureInvalid tx label message) →
      OriginalAuthorizationObligation sdk p parent scope raw (.finish (.joinSplitInputs (.localSignatureInvalid tx label message)))
  | proof {reason} : LocalSource.joinSplitProofFault reason = true → OriginalJoinSplitProof p scope raw reason →
      OriginalAuthorizationObligation sdk p parent scope raw (.finish (.joinSplitInputs reason))

set_option maxHeartbeats 900000 in
private theorem originalStateObligation {sdk p parent input scope reason}
    (prep : LocalSource.Preparation parent input scope)
    (failed : (LocalState.Plan.mk p.state p.receiptMode scope).produce = .error reason)
    (original : OriginalAuthorizerCause sdk p scope input.raw .state (produceFailure reason))
    (mapped : checkError 1 (produceFailure reason) = .rejected (produceFailure reason)) :
    OriginalAuthorizationObligation sdk p parent scope input.raw (produceFailure reason) := by
  cases reason with
  | tree error =>
    cases error with
    | sprout error =>
      cases error with
      | unknownAnchor =>
        exact .sprout ⟨prep.original.binding.1,LocalSource.unknownSprout_of_state_produce failed⟩
      | _ => cases mapped
    | _ => cases mapped
  | header job error =>
    cases error with
    | equihash e =>
      cases e with
      | invalidSolution => exact .header (.of_produce failed rfl)
      | _ => cases mapped
    | proofOfWork | merkle | mutated => exact .header (.of_produce failed rfl)
    | genesis => exact (LocalSource.noGenesisInStateProducer failed).elim
    | _ => cases mapped
  | scripts job error =>
    cases error with
    | script => exact .script original
    | _ => cases mapped
  | commitment job error =>
    cases error with
    | mismatch => exact .commitment original
    | _ => cases mapped
  | sapling job error =>
    cases error with
    | note => exact .recovery (.of_produce failed rfl (recoveryContract mapped))
    | source => cases mapped
  | orchard job error =>
    cases error with
    | note => exact .recovery (.of_produce failed rfl (recoveryContract mapped))
    | source => cases mapped
  | ironwood job error =>
    cases error with
    | note => exact .recovery (.of_produce failed rfl (recoveryContract mapped))
    | source => cases mapped
  | _ => cases mapped

/-- The independently indexed obligations recovered at the prepared
controller. Each constructor/phase assigns only the obligation it owns. -/
def PreparedIndexedFailure (sdk : Deployment) (p : Providers) (parent : State)
    (input : Input) (scope : MixedBlockValidation.Prepared) (stage : LocalSource.PreparedStage) (f : Failure) : Prop :=
  match stage with
  | .sprout => ∃ tx ordinal, f = .finish (.sproutConstruction (.unknownAnchor tx ordinal)) ∧
      OriginalSproutAnchor parent scope tx ordinal
  | .action => ∃ error, f = .localAction error ∧ LocalOriginalFailuresAction.Failure scope error ∧
      LocalOriginalFailuresAction.OriginalOccurrence scope input.raw error
  | .authorize => OriginalAuthorizationObligation sdk p parent scope input.raw f
  | .script => False
  | .finish => OriginalFinisherReadback p scope input.raw f

/-- Source indexing follows the original reached stage and exact attempt;
no `PreparedSemanticDomain` or assumed finisher alternative is needed. -/
theorem PreparedRejectionReadbackAt.indexed {sdk p c input scope entry stop stage f}
    (selected : LocalSource.StartupSelection sdk p) (prep : LocalSource.Preparation c.active.state input scope)
    (supported : sdk.supports scope.prepared.era = true)
    (source : PreparedRejectionReadbackAt sdk p c input scope entry stop stage f)
    (mapped : checkError 1 f = .rejected f) : PreparedIndexedFailure sdk p c.active.state input scope stage f := by
  cases stage with
  | sprout => exact source.readback.sprout
  | action => exact source.readback.action
  | script => obtain ⟨_,_,_,_,_,_,_,bad⟩ := source; exact bad
  | authorize =>
    obtain ⟨phase,atPhase,sourceRule⟩ := source.readback.authorizer
    cases phase with
    | residual => exact (original_residual_impossible selected atPhase mapped).elim
    | signature =>
      obtain ⟨tx,label,message,rfl⟩ := original_signature_reason selected prep supported atPhase
      exact .signature sourceRule
    | state =>
      cases atPhase with
      | state failed => exact originalStateObligation prep failed sourceRule mapped
    | proof =>
      cases atPhase with
      | @proof reason _ failed =>
        have semantic := joinSplitProofDomain selected.startup prep reason failed
        exact .proof semantic (sourceRule semantic)
  | finish => exact source.finisher selected prep mapped

/-- Observe the actual public rejection at its issued attempt and read out
the original indexed obligation at the reached prepared gate. Preparation
failure retains the same independent original frame and exact reason. -/
theorem validate_rejection_original_indexed_at {memory sdk root h i s t x path era commitments error}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (fields : ActionReadbackDomain path.state x.source)
    (parent : ParentRead path.state x.source)
    (host : DecisionDispatchHost memory s h i x path)
    (positive : ∀ child (source : LocalSource.Allowed sdk path.state x.source child),
      CheckHost memory s sdk h i x path child source)
    (finalize : Finalize memory s h i (checkCommand x))
    (actual : validate h x 1 s = .ok (.error (.rejected error)) t) :
    (¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) ∧
      ∃ j entry stop, LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 error ∧
        DecisionAttemptPrefix memory s h i x path entry stop error ∧
        ((∃ reason, error = .prepare reason ∧ LocalSource.PreparationConsensus reason ∧
          LocalSource.PreparationFault path.state x.source commitments reason ∧
          MixedBlockValidation.prepareFromResult path.state commitments x.source.receivedAt = .error reason) ∨
        ∃ scope stage, LocalSource.Preparation path.state x.source scope ∧
          PreparedRejectionReadbackAt sdk i.provider (parentController i path) x.source scope entry stop stage error ∧
          PreparedIndexedFailure sdk i.provider path.state x.source scope stage error) := by
  obtain ⟨no,j,entry,stop,live,refused,execution,_,failure⟩ :=
    validate_rejection_original_source_at current received domain fields parent host positive finalize actual
  refine ⟨no,j,entry,stop,live,refused,execution,?_⟩
  rcases failure with early | ⟨scope,stage,prep,reached⟩
  · obtain ⟨reason,eq,semantic,failed⟩ := early
    have prior := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
    exact .inl ⟨reason,eq,semantic,domain.preparationFault prior failed,failed⟩
  · obtain ⟨selected⟩ := current.selection
    obtain ⟨_,u,ran,_,f,rfl,_⟩ :=
      validate_no_allowed_dispatch current received domain parent host finalize no
    have seen := Except.error.inj (EST.Out.ok.inj (ran.symm.trans actual)).1
    have same : error = f := by
      by_cases budget : f = .attemptBudget
      · subst f
        cases seen
      · have adapter : checkError 1 f = branchError f := by
          cases f <;> first | rfl | exact (budget rfl).elim
        exact (rejected_site (adapter.symm.trans seen)).1
    have mapped : checkError 1 error = .rejected error := same.symm ▸ seen
    exact .inr ⟨scope,stage,prep,reached,reached.indexed selected prep (original_supported domain prep) mapped⟩

end Zcash.Validator.Historical.Proofs
