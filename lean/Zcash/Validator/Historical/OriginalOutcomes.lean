import Zcash.Validator.Historical.OriginalSemantics
import Zcash.Validator.Historical.SessionCoverage

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical.BranchProbe Zcash.Validation.Historical
open WorkerReplay

/-- Read an actual semantic rejection without assuming the healthy converse,
an admissible child, or an answer for any other gate. The original controller,
issued attempt, and returned registry are the ones from this very call. -/
theorem validate_original_observed_rejection {memory sdk root h i s x path era commitments failure t}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (origin : Founded root) (original : OriginalInput sdk path.state x.source era commitments)
    (fields : OriginalActionFields path.state x.source)
    (host : OriginalDecisionHost memory s h i x path) (finish : Finalize memory s h i (checkCommand x))
    (actual : validate h x 1 s = .ok (.error (.rejected failure)) t) :
    ∃ j entry stop, LiveAt memory sdk root h j t ∧ RegistryRead j ∧ RefusedAt i j x 1 failure ∧
      OriginalValidateAttempt memory s h i x path entry stop (.error failure) ∧
      ((∃ reason, failure = .prepare reason ∧ LocalSource.PreparationConsensus reason ∧
          LocalSource.PreparationFault path.state x.source commitments reason ∧
          MixedBlockValidation.prepareFromResult path.state commitments x.source.receivedAt = .error reason) ∨
        ∃ scope stage, LocalSource.Preparation path.state x.source scope ∧
          PreparedRejectionReadbackAt sdk i.provider (parentController i path) x.source scope entry stop stage failure ∧
          PreparedIndexedFailure sdk i.provider path.state x.source scope stage failure) := by
  obtain ⟨_,_,ran,j,live,read,observed,_⟩ := validate_reachable_decision current received origin original host finish
  rw [actual] at ran
  cases ran
  obtain ⟨selected⟩ := current.selection
  obtain ⟨entry,stop,attempt,refused,mapped,cause⟩ := OriginalValidationAt.rejectionReadback selected
    (original.domain origin current received) fields.readback observed rfl
  refine ⟨j,entry,stop,live,read,refused,attempt,?_⟩
  rcases cause with early | ⟨scope,stage,prep,reached⟩
  · obtain ⟨reason,eq,semantic,failed⟩ := early
    have prior := (current.registry.tips _ (findTip_member received.parent)).invariant current.registry.invariant
    exact .inl ⟨reason,eq,semantic,(original.domain origin current received).preparationFault prior failed,failed⟩
  · have supported := original_supported (original.domain origin current received) prep
    exact .inr ⟨scope,stage,prep,reached,PreparedRejectionReadbackAt.indexed selected prep supported reached mapped⟩

end Zcash.Validator.Historical.Proofs
