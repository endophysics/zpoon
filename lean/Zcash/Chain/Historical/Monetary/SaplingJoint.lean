module

public import Zcash.Chain.Historical.Monetary.Sapling
public import Zcash.Chain.Historical.Ironwood.JointSapling

@[expose] public section

namespace Zcash.Chain.Historical.Monetary

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Validation.Historical.Ironwood Zcash.Validation.Historical.SaplingGroth16
open SaplingCircuit SaplingEquationCircuit

/-- The selected Groth16 setup and extraction assumptions are on the joint
finisher's own Sapling site. The state's original row coordinates are
preserved through the assignment projection; no native receipt is needed. -/
theorem saplingOpened_of_fullLocal {check keys sha hash sinsemilla pedersen e} {out : Finished check}
    (same : out.result = e.result)
    (done : out.Completed .fullLocal (some keys) sha hash sinsemilla pedersen e.before
      ⟨e.source.raw, 0, e.source.raw.size⟩ e.source.receivedAt)
    (parent : StateInvariant e.before) {ordinal tx artifact parameters} {view : ActionAuthorization.TxView}
    (atTx : e.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : e.result.commitments.projection.view.transactions[ordinal]? = some view.supported)
    (present : semanticHasSaplingBundle tx = true)
    (matrices : checkSystems artifact = true) (certs : Certificates keys artifact parameters)
    {r : BalanceReturns LocalTranscript}
    (events : ∀ site : LocalSite keys, site.BalanceSecurity (selected matrices) r)
    (extract : ∀ site : LocalSite keys, ProofExtraction (selection keys artifact)
      r.assignments site.transcript site.plan site.proofBytes) :
    ∃ ws, SaplingOpened e ordinal tx ws := by
  obtain ⟨inventory, source, checked, returned, _, chosen⟩ := done.saplingModernSite parent
    (same.symm ▸ atTx) (same.symm ▸ indexed) present
  let site : LocalSite keys := .modern source checked
  obtain ⟨a, opened⟩ := chosen.openSelected matrices certs (events site) (extract site)
  exact ⟨_, saplingOpened_of_local same done.source.preparation.commitments.projection opened⟩

end Zcash.Chain.Historical.Monetary
