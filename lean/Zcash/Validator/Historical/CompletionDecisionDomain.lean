import Zcash.Validator.Historical.DecisionDomainReadback
import Zcash.Runtime.Historical.LocalCompletionDecisionSource

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical

/-- The selected original preparation and interpreted ancestry suffice for the
completion decision on the woven receipts. The old-header rule requires a
retained cache even at an epoch reset; its root is not assumed to match the
candidate. Script, the staged comparisons, and the installer are all run on
the given realization, and the installer need not accept. -/
theorem preparedCompletionSupply_of_original {sdk p parent input scope}
    (selected : LocalSource.StartupSelection sdk p)
    (prep : LocalSource.Preparation parent input scope)
    (parentRead : ParentRead parent input)
    (retained : scope.prepared.effective.headerRoot = .parentHistory →
      scope.prepared.before.history.isSome = true) :
    PreparedCompletionSupply p scope (fun r => PreparedSourceDiagnostic (.finish (.completion r))) := by
  intro rows ready job noteJob sprouted historyABI treeABI
  obtain ⟨script, installed | ⟨reason, failed, receipt, native, profile, parent⟩⟩ :=
    WorkerCompletion.completion_of_rows selected.startup prep parentRead.note.noteInitial
      parentRead.history retained rows ready job noteJob sprouted historyABI treeABI
  · exact ⟨script, .inl installed⟩
  · exact ⟨script, .inr ⟨reason, failed, .completion receipt native profile parent⟩⟩

end Zcash.Validator.Historical.Proofs
