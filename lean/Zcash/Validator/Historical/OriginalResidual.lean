import Zcash.Validator.Historical.DecisionDomainReadback
import Zcash.Runtime.Historical.LocalOriginalResidual
import Zcash.Runtime.Historical.LocalJoinSplitDecisionDomain

namespace Zcash.Validator.Historical.Proofs

open Zcash.Runtime.Historical.BranchProbe Zcash.Validation.Historical

theorem original_supported {sdk parent input era commitments scope}
    (domain : LocalSource.LocalDecisionDomain sdk parent input era commitments)
    (prep : LocalSource.Preparation parent input scope) : sdk.supports scope.prepared.era = true := by
  have same := Option.some.inj (prep.original.admission.eraSelected.symm.trans domain.deployment.1)
  exact same.symm ▸ domain.deployment.2.2

/-- On a prepared, supported input, association and deployment errors
cannot be the reason the local signature normalizer stopped. -/
theorem original_signature_reason {sdk p parent input scope f}
    (selected : LocalSource.StartupSelection sdk p) (prep : LocalSource.Preparation parent input scope)
    (supported : sdk.supports scope.prepared.era = true)
    (h : LocalSource.AuthorizerStop p scope [] .signature f) :
    ∃ tx label message, f = .finish (.joinSplitInputs (.localSignatureInvalid tx label message)) := by
  cases h with
  | signature _ proof mode failed =>
    obtain ⟨tx,label,message,rfl⟩ :=
      joinSplitSignatureDomain selected.startup prep supported _ _ _ mode proof failed
    exact ⟨tx,label,message,rfl⟩

theorem original_residual_impossible {sdk p scope f}
    (selected : LocalSource.StartupSelection sdk p) (h : LocalSource.AuthorizerStop p scope [] .residual f)
    (mapped : checkError 1 f = .rejected f) : False := by
  have enabled : p.state.enabled = true := by rw [selected.startup.state]; rfl
  have config : p.config.isNone = false := by rw [selected.startup.selected]; rfl
  have owner : p.proofRoute.enabled = true := by rw [selected.proofRoute]; rfl
  cases LocalSource.residualFault enabled config owner selected.challenge h <;> cases mapped

end Zcash.Validator.Historical.Proofs
