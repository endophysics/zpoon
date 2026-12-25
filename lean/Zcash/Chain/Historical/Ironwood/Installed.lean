import Zcash.Validation.Historical.Ironwood.Formal
import Zcash.Primitives.Ironwood.Deployment.Knowledge

namespace Zcash.Validation.Historical.Ironwood

open Zcash.Primitives.Ironwood

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Chain.Historical
open Zcash.Pools.Orchard.Statement Zcash.Validation.Historical
open Zcash.Validation.Historical.ActionAuthorization Zcash.Validation.Historical.UtxoProvenance
open Zcash.Chain.Historical.PoolLedger Zcash.Accounting.PoolEffects
open Zcash.Primitives.Pallas Zcash.Pools.Orchard.Statement.Ironwood Zcash.Primitives.Ironwood.Deployment

variable {decoder : PointDecoder} {hash : Blake2b256.Interpretation} {algorithms : Algorithms}
  {source : Occurrence} {raw : ByteArray} {plan : Plan} {p : Primitives}
  {f : Family (input source plan)}

/-- An external client can stop at the exact alternatives, without accepting
any probabilistic hypothesis for a deployed proof. -/
theorem FormalUse.alternatives {prepared projection receipts}
    (ok : FormalUse group decoder hash algorithms source prepared projection raw receipts plan)
    (linked : Matches ok.toSelectedUse.supported f) (agree : Compatible p) :
    (∃ ws, Extracted (input source plan) f p ws ∧
      ∀ {i : Nat} {use : ActionUse}, plan.actions[i]? = some use →
        ∃ w, ws[i]? = some w ∧ ActionRelation group p .postNu63 use.inputs w) ∨ Failure f := by
  rcases linked.alternatives ok.formal agree with ⟨ws, e⟩ | failure
  · exact Or.inl ⟨ws, e, fun atUse => SelectedUse.witnessAt e.ordered atUse⟩
  · exact Or.inr failure

/-- The selected proof, not another accepted bundle, supplies the ordered
inventory. Binding extraction and association concern that very inventory.
The commitment assumption is finite-transcript non-equivocation. -/
theorem FormalUse.installed {sha : Sha256.Interpretation} {before : State} {receivedAt : Nat}
    {result : MixedBlockValidation.Accepted}
    (ok : FormalUse group decoder hash algorithms source result.prepared
      result.commitments.projection raw result.receipts plan)
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (parent : AcceptedHistory before)
    (linked : Matches ok.toSelectedUse.supported f) (agree : Compatible p) (events : Exclusions f)
    (bases : FixedBaseAgreement p) :
    ∃ ws, Extracted (input source plan) f p ws ∧
      ∀ {T : Type} (t : T), ResidualConditions group algorithms source plan t ws →
        let block := result.commitments.projection.block
        let idx := source.job.txIndex
        let balance := transactionBalance source.pool
        Nonempty (FiniteExtraction group p algorithms source plan t) ∧
        source.tail.balance = totalNet ws ∧
        AcceptedHistory result.after ∧
        SourceMixedPoolComposition sha hash before raw receivedAt result ∧
        SourceLedgerDelta before block result.prepared.feeTotal result.after ∧
        (∃ tx, block.transactions[idx]? = some tx ∧ PoolNet group p source.pool tx (totalNet ws) ∧
          (source.pool.flow (PoolEffects.sourceContributions tx source.job.previousOutputs)).delta = -totalNet ws) ∧
        balanceAtPool source.pool result.after = balanceAtPool source.pool before -
          ((block.transactions.take idx).map balance).sum - totalNet ws -
          ((block.transactions.drop (idx + 1)).map balance).sum := by
  obtain ⟨ws, inventory⟩ := linked.extract ok.formal agree events
  refine ⟨ws, inventory, ?_⟩
  intro T t residuals
  exact ⟨⟨ok.toSelectedUse.finiteExtraction ((protocolBases_iff p).mpr bases) inventory.ordered residuals⟩,
    ok.toSelectedUse.inventoryBalance laws inventory.ordered residuals,
    ok.toSelectedUse.installedContribution observed parent laws inventory.ordered residuals⟩

end Zcash.Validation.Historical.Ironwood
