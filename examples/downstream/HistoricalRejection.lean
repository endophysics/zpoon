import Zcash.Validator.Historical.DecisionDomain

namespace Zcash.Examples.HistoricalRejection

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical
open Zcash.Validator.Historical Zcash.Validator.Historical.Proofs
open WorkerReplay

/-- Negative control for the reached late gate, not a malformed-input or
zero-budget exit. With no source successor on this decision domain the
actual public check rejects for excess sigops, keeps both incumbent and side
registry, and retires the submitted generation. The next command can use
the actual returned live world. -/
theorem preparedRejectionPreservesParent {memory sdk root h i s x path era commitments scope}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (prepared : LocalSource.Preparation path.state x.source scope)
    (tail : LocalSource.SigopsDecisionSupply sdk i.provider path.state x.source)
    (host : LateRefusalHost memory s h i x path (.finish (.completion .sigops)))
    (finalize : Finalize memory s h i (checkCommand x))
    (noSuccessor : ¬ ∃ child, LocalSource.Allowed sdk path.state x.source child) :
    At (validate h x) s (fun out t => ∃ j,
      out = .error (.rejected (.finish (.completion .sigops))) ∧
      Zcash.Types.maxBlockSigops < (LocalSource.sigopsPlan scope).total ∧
      LiveAt memory sdk root h j t ∧ j.state = i.state ∧ j.book.tips = i.book.tips ∧
      j.generation = i.generation + 1 ∧ j.revision = i.revision + 1) := by
  refine (validate_prepared_no_allowed current received domain prepared tail host finalize noSuccessor).weaken ?_
  rintro _ _ ⟨j,result,count,stillLive,refused⟩
  exact ⟨j,result,count,stillLive,congrArg Path.state refused.retained.active,
    refused.retained.tips,refused.generation,refused.revision⟩

/-- A framed original whose transaction root disagrees is rejected before
authorization, with no late capture or tree-exchange premise. -/
theorem wrongTransactionRoot {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (domain : LocalSource.LocalDecisionDomain sdk path.state x.source era commitments)
    (wrong : commitments.transactionTree.root ≠ commitments.projection.block.merkleRoot)
    (host : PreparationRefusalHost memory s h i x path)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ j,
      out = .error (.rejected (.prepare .transactionRoot)) ∧
      LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 (.prepare .transactionRoot)) := by
  have invariant := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
  obtain ⟨rootFailure,noPreparation⟩ := domain.toDecisionFrame.badTransactionRoot invariant wrong
  refine (validate_unprepared current received domain noPreparation host finalize).weaken ?_
  rintro _ _ ⟨j,reason,result,_,stopped,_,stillLive,refused⟩
  cases Except.error.inj (rootFailure.symm.trans stopped)
  exact ⟨j,result,stillLive,refused⟩

/-- A distinct control: original bytes can pass representation and deployment
checks yet defer at the local receipt clock. This is not the decision-domain
rejection theorem with a different spelling of its cause. -/
theorem deferredReceipt {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (deployment : LocalSource.SupportedDeployment sdk path.state era)
    (header : LocalSource.HeaderPrefix path.state x.source era commitments)
    (clock : LocalSource.DeferredClock path.state x.source commitments.projection.block)
    (host : RefusalHost memory s h i x path LocalSource.headerClockCause)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ j,
      out = .error (.deferred .time) ∧ LiveAt memory sdk root h j t ∧ j.state = i.state) := by
  refine (validate_reached_header current received
    ⟨era,commitments,deployment,header,.deferred clock⟩ host finalize).weaken ?_
  rintro _ _ ⟨j,result,stillLive,refused⟩
  exact ⟨j,result,stillLive,congrArg Path.state refused.retained.active⟩

end Zcash.Examples.HistoricalRejection
