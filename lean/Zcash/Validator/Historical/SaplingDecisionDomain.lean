import Zcash.Validator.Historical.DecisionDomainReadback
import Zcash.Runtime.Historical.LocalSaplingDecisionSource

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe Zcash.Validation.Historical
open Zcash.Primitives.Historical
open SaplingGroth16

/-- The selected original Sapling occurrences have decodable statement fields
and supported signing contexts. A decoded point may have small order. Neither
signature encodings nor signature or proof equations are required. The actual
wire, schedule and deployment are supplied separately by original preparation. -/
structure SaplingDecisionDomain (scope : MixedBlockValidation.Prepared) : Prop where
  legacy : ∀ site raw, site.Original scope.prepared scope.commitments.projection raw →
    LegacyDecisionFields site
  modern : ∀ site raw, site.Original scope.prepared scope.commitments.projection raw →
    ModernDecisionFields site

/-- Decide the single prepared schedule, without restricting combinations
of invalid signatures and proofs within or across original transactions. -/
theorem SaplingDecisionDomain.cases_of_preparation {keys parent input scope}
    (support : SaplingDecisionDomain scope) (prep : LocalSource.Preparation parent input scope) :
    Source keys scope ∨ ∃ job error, DecisionReachedRefusal keys scope job error :=
  decisionCasesOfPreparation prep (fun site => support.legacy site input.raw) (fun site => support.modern site input.raw)

private theorem authorizationDiagnostic {keys scope job error} (bad : SiteRefusal keys scope job error) :
    PreparedSourceDiagnostic (localSaplingFailure (.authorization (.authorization job error))) := by
  cases bad with
  | legacy _ _ failed =>
    cases failed with
    | spend | binding => exact .saplingSignature
    | spendProof _ _ _ _ proof | outputProof _ _ _ _ _ proof =>
      rcases proof.consensus with ⟨_,rfl⟩ | rfl
      · exact .saplingProof
      · exact .saplingEquation
  | modern _ _ _ failed =>
    cases failed with
    | spend | binding => exact .saplingSignature
    | spendProof _ proof | outputProof _ _ proof =>
      rcases proof.consensus with ⟨_,rfl⟩ | rfl
      · exact .saplingProof
      · exact .saplingEquation

private theorem refusalDiagnostic {keys scope job error} (refused : DecisionReachedRefusal keys scope job error) :
    PreparedSourceDiagnostic (localSaplingFailure (.authorization (.authorization job error))) := by
  obtain ⟨_,_,_,_,bad⟩ := refused
  cases bad with
  | authorization authorization => exact authorizationDiagnostic authorization
  | legacyPoint | modernPoint => exact .saplingPoint

/-- Discharge the Sapling field of `PreparedSemanticDomain` on the independent
original-wire domain, without any non-small-order, signature or proof premise. -/
theorem SaplingDecisionDomain.classify {p parent input scope}
    (support : SaplingDecisionDomain scope) (prep : LocalSource.Preparation parent input scope) :
    PreparedCapturePrefix p scope →
    ∀ keys e, p.localSapling = some keys → SaplingGroth16.checkLocal keys scope = .error e →
      PreparedSourceDiagnostic (localSaplingFailure (.authorization e)) := by
  intro _ keys e _ failed
  rcases support.cases_of_preparation (keys := keys) prep with good | ⟨job,error,refusal⟩
  · obtain ⟨_,checked⟩ := good.complete
    cases checked.symm.trans failed
  · cases Except.error.inj (failed.symm.trans refusal.checkLocal)
    exact refusalDiagnostic refusal

end Zcash.Validator.Historical.Proofs
