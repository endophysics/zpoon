module

public import Zcash.Validation.Historical.SaplingAuthorizationProofs

public section

namespace SaplingInputs

open Zcash.Validation.Historical Zcash.Validation.Historical.SaplingAuthorization
open Zcash.Validation.Historical.UtxoProvenance Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open Zcash.Pools.Sapling.Statement Zcash.Primitives.Historical Zcash.Encoding.Fields

/-- Select an original V5 Spend, not an item in an externally supplied plan. -/
example {sha hash before raw receivedAt result} {ordinal index : Nat} {tx : Transaction}
    {view : Zcash.Transaction.V5.View} {effect : Zcash.Pools.Sapling.WireV5.Spend.View}
    (step : MixedStepObservation sha hash before raw receivedAt result) (parent : AcceptedHistory before)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some (.v5 view))
    (present : semanticHasSaplingBundle tx = true) (chosen : view.sapling.spends[index]? = some effect) :
    ∃ (source : Occurrence) (receipt : Receipt) (plan : Plan) (i : SpendInputs) (proof sig : Span),
      AcceptedUse hash result raw source receipt plan ∧ source.job.txIndex = ordinal ∧
      SpendSource Coordinates.group (view.sapling.anchor.map Prod.fst) effect i ∧
      view.sapling.spendProofs[index]? = some proof ∧ view.sapling.spendAuthSigs[index]? = some sig ∧
      (plan.batch source).spends[index]? = some (spendCall raw i (proof, sig)) ∧
      source.transaction.CommonMessage hash source.job.previousOutputs plan.message ∧
      tx.saplingBalance = (plan.batch source).balance ∧
      SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after := by
  obtain ⟨source, receipt, plan, use, same, owner, _, balance, _, ledger, _⟩ :=
    step.saplingInputs (transaction := .v5 view) parent atTx indexed present
  have region : source.component = view.sapling := by rw [Occurrence.component, same]; rfl
  have lt := List.getElem?_eq_some_iff.mp chosen |>.choose
  have inside : index < plan.spends.length := by rw [← use.inputs.spends.lengths, region]; exact lt
  obtain ⟨v, pr, sig, _, _, _, _, _, _, hv, related, hp, hs, _, _, _, _, _, _, row, _⟩ :=
    use.inputs.spendAt use.original (List.getElem?_eq_getElem inside)
  rw [region] at hv related hp hs
  have : v = effect := Option.some.inj (hv.symm.trans chosen)
  subst v
  exact ⟨source, receipt, plan, _, pr, sig, use, owner, related, hp, hs, row, use.inputs.message, balance, ledger⟩

/-- V6 Output-only transactions still have a common binding authorization. -/
example {sha hash before raw receivedAt result} {ordinal index : Nat} {tx : Transaction}
    {view : Zcash.Transaction.V6.View} {effect : Zcash.Pools.Sapling.WireV5.Output.View}
    (step : MixedStepObservation sha hash before raw receivedAt result) (parent : AcceptedHistory before)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some (.v6 view))
    (present : semanticHasSaplingBundle tx = true) (chosen : view.sapling.outputs[index]? = some effect) :
    ∃ (source : Occurrence) (receipt : Receipt) (plan : Plan) (i : OutputInputs) (proof : Span),
      AcceptedUse hash result raw source receipt plan ∧ source.job.txIndex = ordinal ∧
      OutputSource Coordinates.group effect i ∧ view.sapling.outputProofs[index]? = some proof ∧
      (plan.batch source).outputs[index]? = some (outputCall raw i proof) ∧
      (plan.batch source).bindingSignature = source.bindingSig.extract raw ∧
      tx.saplingBalance = (plan.batch source).balance ∧
      result.after.sapling.valueBalance = before.sapling.valueBalance + result.prepared.saplingDelta := by
  obtain ⟨source, receipt, plan, use, same, owner, _, balance, _, _, installed⟩ :=
    step.saplingInputs (transaction := .v6 view) parent atTx indexed present
  have region : source.component = view.sapling := by rw [Occurrence.component, same]; rfl
  have lt := List.getElem?_eq_some_iff.mp chosen |>.choose
  have inside : index < plan.outputs.length := by rw [← use.inputs.outputs.lengths, region]; exact lt
  obtain ⟨v, pr, _, _, _, _, hv, related, hp, _, _, _, _, row, _⟩ :=
    use.inputs.outputAt use.original (List.getElem?_eq_getElem inside)
  rw [region] at hv hp
  have : v = effect := Option.some.inj (hv.symm.trans chosen)
  subst v
  obtain ⟨_, _, _, _, binding, _⟩ := use.inputs.inventory use.original
  exact ⟨source, receipt, plan, _, pr, use, owner, related, hp, row, binding, balance, installed⟩

end SaplingInputs
