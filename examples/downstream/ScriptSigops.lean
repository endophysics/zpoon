module

public import Zcash.Chain.Historical.SigopsProofs

public section

namespace Downstream.ScriptSigops

open Zcash.Validation.Historical Zcash.Primitives Zcash.Pools.Transparent.Script
open Zcash.Validation.Historical.Sigops

/-- Select an ordinary input on an observed block, rather than passing a
redeem script to the count theorem. `item.span` is absolute in the original
block; `redeem.start` and `stop` are relative to that field. -/
theorem select {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {state : State} {raw : ByteArray} {time ordinal i : Nat} {accepted : MixedBlockValidation.Accepted}
    {tx : Transaction} {input : TxInput}
    (step : UtxoProvenance.MixedStepObservation sha hash state raw time accepted)
    (invariant : StateInvariant state) (ordinary : 0 < ordinal)
    (atTx : accepted.commitments.projection.block.transactions[ordinal]? = some tx)
    (atInput : tx.inputs[i]? = some input) :
    ∃ (plan : Plan) (row : TransactionCount) (item : InputCount) (spent : Output),
      plan.transactions[ordinal]? = some row ∧ row.inputs[i]? = some item ∧ row.previous[i]? = some spent ∧
      input.scriptSig = item.span.extract raw ∧ P2SHSpec input.scriptSig spent.scriptPubKey item.redeem ∧
      (∀ redeem : Redeem, item.redeem = some redeem → IsP2SH spent.scriptPubKey ∧
        CountSpec .accurate (input.scriptSig.extract redeem.start redeem.stop) redeem.count) ∧
      accepted.completion.sigops = plan.total ∧ plan.total ≤ Zcash.Types.maxBlockSigops := by
  obtain ⟨plan, _, source⟩ := accepted_source step invariant
  obtain ⟨view, previous, row, _, _, _, _, original, _, found, fields, _⟩ := source.ordinary ordinary atTx
  rw [original.inputs, List.getElem?_map] at atInput
  obtain ⟨wire, indexed, rfl⟩ := Option.map_eq_some_iff.mp atInput
  obtain ⟨item, atItem, span, _, pair⟩ := fields.input i wire indexed
  rw [ite_eq_right (Nat.ne_of_gt ordinary)] at pair
  obtain ⟨spent, atSpent, meaning⟩ := pair
  refine ⟨plan, row, item, spent, found, atItem, fields.context.symm ▸ atSpent,
    by rw [span]; rfl, meaning, ?_, source.consumed, source.limit⟩
  intro redeem selected
  rw [selected] at meaning
  obtain ⟨lock, _, _, _, _, count⟩ := meaning
  exact ⟨lock, count⟩

end Downstream.ScriptSigops
