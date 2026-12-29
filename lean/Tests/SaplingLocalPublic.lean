module

import Zcash.Chain.Historical.SaplingLocalRetained

open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.SaplingGroth16
open SaplingCircuit SaplingEquationCircuit

namespace Tests.SaplingLocalPublic

-- The receipt supplier provides residual operations only; successful
-- execution transports those exact jobs and local original-byte equations.
theorem exactCompletion {keys sha hash sinsemilla pedersen before raw time receipts}
    {accepted : LocalAccepted keys}
    (done : validateExactLocal keys sha hash sinsemilla pedersen before ⟨raw, 0, raw.size⟩ time receipts = .ok accepted) :
    LocalStep sha hash pedersen before raw time accepted ∧
      accepted.result.receipts.map (·.job) = MixedBlockValidation.residualJobs accepted.result.checked.scope := by
  have step := LocalStep.ofExact done
  exact ⟨step, step.source.toLocalCompletion.receiptJobs⟩

-- A fabricated successful native batch cannot be smuggled into the accepted
-- receipt vector, even if every genuine residual obligation is met.
theorem refuseSurplusSapling {keys hash sinsemilla pedersen scope receipts}
    {fake : Receipt} (surplus : fake ∈ receipts) (kind : fake.job.kind = .sapling) :
    ¬ ∃ accepted, finishLocal keys hash sinsemilla pedersen scope receipts = .ok accepted := by
  rintro ⟨accepted, done⟩
  have observed : fake.job ∈ MixedBlockValidation.residualJobs scope :=
    finishLocal_receiptJobs done ▸ List.mem_map_of_mem surplus
  exact (Zcash.Validation.Historical.Prepared.mem_residualSaplingJobs.mp observed).2 kind

-- A client can select V4, V5 or V6 by the original wire format. None
-- requires a native Sapling verdict, a replacement plan or an extraction.
#check LocalStep.v4Site
#check LocalStep.modernSite
#check LocalSite.spendEquation
#check LocalSite.outputEquation
#check LocalSite.spendSigned
#check LocalSite.bindingValid
#check LocalSite.originalMessage

/-- The selected assignment object supplies both the consumed Spend witness
and the net of the installed edge. This holds for both authorization layouts. -/
theorem consumeOpening {keys sha hash p before raw time blocks ordinal index tx site artifact}
    {accepted : LocalAccepted keys} (step : LocalStep sha hash p before raw time accepted)
    (history : LocalHistory sha hash p keys blocks before)
    (found : AcceptedSite accepted raw ordinal tx site) {spend : Zcash.Pools.Sapling.Spend}
    (atSpend : tx.saplingSpends[index]? = some spend)
    (matrices : checkSystems artifact = true) (setup : (selection keys artifact).Setup)
    {r : BalanceReturns LocalTranscript}
    (events : site.BalanceSecurity (selected matrices) r)
    (extract : ProofExtraction (selection keys artifact) r.assignments site.transcript site.plan site.proofBytes) :
    ∃ a i x, r.assignments site.transcript = some a ∧
      SpendLifecycle before blocks accepted.result raw ordinal index tx site spend (selected matrices) a i x ∧
      accepted.result.after.sapling.valueBalance = before.sapling.valueBalance -
        ((accepted.result.commitments.projection.block.transactions.take ordinal).map Transaction.saplingBalance).sum -
        (projectAssignment a).net -
        ((accepted.result.commitments.projection.block.transactions.drop (ordinal + 1)).map Transaction.saplingBalance).sum := by
  obtain ⟨a, opened⟩ := found.openSelected matrices setup events extract
  obtain ⟨i, x, witness⟩ := opened.spend history step atSpend
  exact ⟨a, i, x, opened.returned, witness, opened.installedBalance step history.invariant⟩

#check OpenedBundle.output
#check OpenedBundle.creatorOpeningOrFailure
#check SpendLifecycle.someAnchor
#check SpendLifecycle.originOrCollision
#check Zcash.Chain.Historical.Branch.RetainedLocal.creatorAt
#check Zcash.Chain.Historical.Branch.RetainedLocal.healthyAfterFailure
#check Zcash.Chain.Historical.Branch.switchLocal_history
#check Zcash.Chain.Historical.Selection.publishLocal_history
#print axioms exactCompletion
#print axioms consumeOpening
#print axioms refuseSurplusSapling
#print axioms Zcash.Chain.Historical.Branch.RetainedLocal.creatorAt
#print axioms Zcash.Chain.Historical.Branch.RetainedLocal.healthyAfterFailure

end Tests.SaplingLocalPublic
