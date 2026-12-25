import Zcash.Chain.Historical.Ironwood.Installed
import Zcash.Validation.Historical.Ironwood

namespace Zcash.Chain.Historical.Ironwood

open Zcash.Primitives.Ironwood Zcash.Primitives.Ironwood.Deployment
open Zcash.Pools.Orchard.Statement Zcash.Primitives.Pallas


open Zcash.Validation.Historical.Ironwood Zcash.Pools.Orchard.Statement.Ironwood Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.ActionAuthorization
open Zcash.Validation.Historical.UtxoProvenance Zcash.Chain.Historical
open Zcash.Chain.Historical.PoolLedger Zcash.Accounting.PoolEffects
open Zcash.Pools.Orchard.Historical (Bundle)

/-- Start with acceptance and the actual published result. The indexed public
delta and installed history concern the same transaction, not just some
transaction with an equal proof. The residual obligations follow extraction. -/
theorem contribution {sha hash before raw receivedAt result native decoder algorithms ordinal tx pool bundle}
    {r : Observation} {tap : Replay.Boundary} {b : Input}
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (parent : AcceptedHistory before)
    (provider : HistoricalProviderContract native raw before result.commitments.projection.block
      result.prepared result.receipts)
    (adapter : AdapterMeaning group decoder hash algorithms native before raw result.prepared
      result.commitments.projection)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : Pool.projected pool tx = some bundle)
    (policy : pool.revision result.prepared.era = some .postNu63)
    (checked : publish r raw ordinal pool .postNu63 tap = some b) :
    ∃ source plan, source.pool = pool ∧ source.job.txIndex = ordinal ∧ b = input source plan ∧
      tap.Transcript ∧ ∃ ok : FormalUse group decoder hash algorithms source result.prepared
        result.commitments.projection raw result.receipts plan,
      ∀ {p : Primitives} {f : Family (input source plan)}, Matches ok.toSelectedUse.supported f →
        Zcash.Pools.Orchard.Statement.Ironwood.Compatible p → Exclusions f → FixedBaseAgreement p →
        ∃ ws, Extracted (input source plan) f p ws ∧
          ∀ {T : Type} (t : T), ResidualConditions group algorithms source plan t ws →
            source.tail.balance = totalNet ws ∧ AcceptedHistory result.after ∧
            SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after ∧
            PoolNet group p pool tx (totalNet ws) ∧
            (pool.flow (PoolEffects.sourceContributions tx source.job.previousOutputs)).delta = -totalNet ws := by
  obtain ⟨source, plan, owner, idx, same, ok, _, _, transcript⟩ :=
    formalOfMixedStep observed parent provider adapter atTx present policy checked
  refine ⟨source, plan, owner, idx, same, transcript, ok, ?_⟩
  intro p f linked agree exclusions bases
  obtain ⟨ws, extracted, install⟩ := ok.installed observed parent linked agree exclusions bases
  refine ⟨ws, extracted, ?_⟩
  intro T t residual
  obtain ⟨_, net, history, _, ledger, ⟨other, hit, poolNet, delta⟩, _⟩ := install t residual
  rw [idx, atTx] at hit
  cases Option.some.inj hit
  rw [owner] at poolNet delta
  exact ⟨net, history, ledger, poolNet, delta⟩

end Zcash.Chain.Historical.Ironwood
