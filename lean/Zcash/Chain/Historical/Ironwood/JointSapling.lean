module

public import Zcash.Chain.Historical.SaplingLocalSelected
public import Zcash.Validation.Historical.Ironwood.LocalFinishProofs

@[expose] public section

namespace Zcash.Validation.Historical.Ironwood

open Zcash.Primitives.Historical
open SaplingGroth16 (AcceptedSite Computed LocalAccepted LocalChecked LocalSite OpenedBundle)

/-- Read the V5/V6 site from the Sapling inventory actually returned by the
joint local finisher. Selection uses the original prepared job (including
its previous outputs), not a receipt from a Sapling-only completion. -/
theorem Finished.Completed.saplingModernSite {check keys sha hash sinsemilla pedersen before raw time}
    {out : Finished check} (done : out.Completed .localOnly (some keys) sha hash sinsemilla pedersen
      before ⟨raw, 0, raw.size⟩ time)
    (parent : StateInvariant before) {ordinal : Nat} {tx : Transaction} {transaction : ActionAuthorization.TxView}
    (atTx : out.result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : out.result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (present : semanticHasSaplingBundle tx = true) :
    ∃ (inventory : LocalChecked keys out.result.checked.scope)
      (source : SaplingAuthorization.Occurrence) (checked : Computed keys source),
      out.sapling = some ⟨keys, inventory⟩ ∧ source.transaction = transaction ∧
      AcceptedSite ⟨out.result, inventory⟩ raw ordinal tx (.modern source checked) := by
  obtain ⟨inventory, returned, _⟩ := done.source.sapling
  obtain ⟨source, checked, same, selected⟩ := AcceptedSite.modern_of_preparation
    (accepted := ⟨out.result, inventory⟩) done.source.preparation done.source.prepareBlock parent atTx indexed present
  exact ⟨inventory, source, checked, returned, same, selected⟩

/-- Use the opening's ordered net in the state installed by the joint
finisher. The transition is derived under its own residual receipt mode. -/
theorem Finished.Completed.saplingInstalledBalance {check keys sha hash sinsemilla pedersen before raw time}
    {out : Finished check} (done : out.Completed .localOnly (some keys) sha hash sinsemilla pedersen
      before ⟨raw, 0, raw.size⟩ time)
    (parent : StateInvariant before) {inventory : LocalChecked keys out.result.checked.scope}
    {ordinal : Nat} {tx : Transaction} {site : LocalSite keys} {artifact c r a}
    (opening : OpenedBundle (artifact := artifact) (⟨out.result, inventory⟩ : LocalAccepted keys)
      raw ordinal tx site c r a) :
    let txs := out.result.commitments.projection.block.transactions
    out.result.after.sapling.valueBalance = before.sapling.valueBalance -
      ((txs.take ordinal).map Transaction.saplingBalance).sum - (c.project a).net -
      ((txs.drop (ordinal + 1)).map Transaction.saplingBalance).sum :=
  opening.installedBalance_of_transition done.source.preparation.binding (done.source.fold parent) done.source.transition

end Zcash.Validation.Historical.Ironwood
