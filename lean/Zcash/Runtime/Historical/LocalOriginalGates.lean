import Zcash.Runtime.Historical.LocalOriginalGatesAction
import Zcash.Runtime.Historical.WorkerCompletion

namespace Zcash.Runtime.Historical.BranchProbe.LocalOriginalGates

open Zcash.Validation.Historical

/-- Independent shielded authorization inputs for full-local execution. The
Sapling keys are the selected deployment parameters, not a provider handle. -/
structure Source (keys : SaplingGroth16.Keys) (scope : MixedBlockValidation.Prepared) : Prop where
  sapling : SaplingSource keys scope
  action : ActionSource scope

/-- Derive the authorization supply from the original prepared bytes and
semantic proof/signature equations. Neither preparation success nor any
local checker or worker result is a premise. -/
theorem Source.realize {keys sha blake parent raw time scope providers} (source : Source keys scope)
    (prep : MixedBlockValidation.PreparedSource sha blake parent ⟨raw, 0, raw.size⟩ time scope)
    (fold : SourcePreparedFold parent scope.commitments.projection.block scope.prepared)
    (transactions : TransactionAdmission parent scope)
    (keysAt : providers.localSapling = some keys) (mode : providers.actionMode = .fullLocal)
    (check : providers.checkAction = Ironwood.LocalDecision.check) :
    WorkerCompletion.LocalAuthorizationSource providers scope := by
  refine ⟨?_, ?_, ?_⟩
  · intro actual selected
    cases Option.some.inj (keysAt.symm.trans selected)
    exact source.sapling.realize prep fold transactions
  · intro residual
    rw [mode] at residual
    cases residual <;> contradiction
  · intro _
    rw [check]
    exact source.action.realize prep fold transactions

end Zcash.Runtime.Historical.BranchProbe.LocalOriginalGates
