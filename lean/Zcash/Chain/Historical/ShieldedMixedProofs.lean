module

public import Zcash.Chain.Historical.ShieldedHistoryProofs
public import Zcash.Chain.Historical.PoolCompositionProofs
public import Zcash.Chain.Historical.ActionCompositionProofs

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Chain.Historical ShieldedHistory PoolLedger
open ActionAuthorization
open Zcash.Pools.Orchard.Statement
open ShieldedEvents ShieldedInventory
open CheckedHistory (AcceptedOccurrence PoolRoots)

/-- The actual pure or truthful staged history supplies the same ordered
original projections and state installations. This does not interpret opaque
append receipts as checked note-tree computations. -/
theorem MixedExecutionHistory.sourceShieldedHistory {sha hash blocks state}
    (history : MixedExecutionHistory sha hash blocks state) : SourceHistory sha hash blocks state := by
  induction history with
  | @genesis profile block receipt state initialized =>
      exact .genesis (initializeGenesis_success_origin profile block receipt state initialized)
  | @step blocks before raw receivedAt result history observed ih =>
      have composed := (observed.poolComposition history.poolHistory.1).1
      exact .step ih composed.original.1.commitments.projection ⟨_, composed.accepted⟩

/-- Both owning indexes describe the same prefix as the accounting and MMR
consumers. The current count and installed-root registrations are not a
claim about frontier bytes or cryptographic tree meaning. -/
theorem MixedExecutionHistory.shieldedInventories {sha hash blocks state}
    (history : MixedExecutionHistory sha hash blocks state) :
    ∀ pool, ShieldedHistory.Inventory pool blocks state := history.sourceShieldedHistory.inventory

/-- The source readback, insertion cut, global commitment position, and
owning parent anchor for one selected Action in the actual mixed step. -/
def ActionHistoryAt (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (blocks : List AcceptedOccurrence) (before : State) (raw : ByteArray)
    (result : MixedBlockValidation.Accepted) (pool : Pool) (transactionIndex index : Nat) (tx : Transaction)
    (bundle : Zcash.Pools.Orchard.Historical.Bundle) (action : Zcash.Pools.Orchard.Historical.Action) : Prop :=
    let next : AcceptedOccurrence := ⟨raw, result.commitments.projection.block, before.height + 1,
      PoolRoots.ofState result.after⟩
    let localIndex := (blockEventsFrom pool next.height 0 (next.block.transactions.take transactionIndex)).length + index
    (∃ txView plan view tail row,
      result.commitments.projection.view.transactions[transactionIndex]? = some txView ∧
      plan.view = txView ∧ MixedBlockProjection.TransactionSource sha hash transactionIndex [plan] [tx] ∧
      component plan pool = some view ∧ view.tail = some tail ∧ view.actions[index]? = some row ∧
      action.nullifier = row.nullifier ∧ action.commitment = row.cmx ∧ bundle.anchor = tail.anchor) ∧
    (∃ cut : HashSet,
      Exact cut (((events pool blocks) ++ (blockEvents pool next.height next.block).take localIndex).map
        (fun event => event.action.nullifier)) ∧ cut[action.nullifier]? = none ∧
      (poolState pool result.after).nullifiers[action.nullifier]? = some action.nullifier) ∧
    (commitments pool (blocks ++ [next]))[(events pool blocks).length + localIndex]? = some action.commitment ∧
    (bundle.anchor = emptyOrchardState.current.root ∨
      ∃ prior ∈ blocks, registration pool before.profile.consensus prior = some bundle.anchor)

/-- Candidate-side source readback from the actual route. The nullifier
insertion cut includes earlier candidate Actions; the anchor cut does not. -/
theorem MixedStepObservation.shieldedActionAt {sha hash blocks before raw receivedAt result}
    (history : MixedExecutionHistory sha hash blocks before)
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (pool : Pool) {transactionIndex index : Nat} {tx : Transaction}
    {bundle : Zcash.Pools.Orchard.Historical.Bundle} {action : Zcash.Pools.Orchard.Historical.Action}
    (atTx : result.commitments.projection.block.transactions[transactionIndex]? = some tx)
    (selected : pool.projected tx = some bundle) (atAction : bundle.actions[index]? = some action) :
    ActionHistoryAt sha hash blocks before raw result pool transactionIndex index tx bundle action := by
  unfold ActionHistoryAt
  intro next localIndex
  have composed := (observed.poolComposition history.poolHistory.1).1
  have source := history.sourceShieldedHistory
  obtain ⟨txView, plan, atView, planned, role⟩ := composed.transactionAt atTx
  obtain ⟨view, tail, row, componentAt, tailAt, rowAt, nullifier, cmx, anchor⟩ :=
    sourceActionAt role pool selected atAction
  exact ⟨⟨txView, plan, view, tail, row, atView, planned, role, componentAt, tailAt, rowAt, nullifier, cmx, anchor⟩,
    accepted_nullifier_cut source composed.accepted pool atTx selected atAction,
    commitment_at_next (blocks := blocks) (next := next) pool atTx selected atAction,
    accepted_parent_anchor source composed.accepted pool (List.mem_of_getElem? atTx) selected⟩

/-- Meaning only of the aligned verification call at this pool and
transaction occurrence, not of unrelated native jobs. -/
def SelectedVerifierMeaning (primitives : HistoricalPrimitives) (before : State) (raw : ByteArray)
    (result : MixedBlockValidation.Accepted) (pool : Pool) (transactionIndex : Nat) : Prop :=
  ∀ (source : Occurrence) (receipt : Receipt),
    source.Original result.prepared result.commitments.projection raw →
    source.pool = pool → source.job.txIndex = transactionIndex →
    (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts →
    SourceNativeJob primitives
      (nextNativeContext raw before result.commitments.projection.block result.prepared.era) source.job receipt

/-- The actual owning verification receipt and decoded plan refer to the
same Action and historical input cut. Native meaning is required only for
the selected verification job. Neither proof soundness nor any whole-tree
append meaning is assumed. The roots are still installed registration values,
not independent interpretations of the current or historical trees. -/
theorem MixedStepObservation.verifiedShieldedActionAt {group decoder algorithms primitives
    sha hash blocks before raw receivedAt result}
    (history : MixedExecutionHistory sha hash blocks before)
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (pool : Pool) {transactionIndex index : Nat} {tx : Transaction}
    {bundle : Zcash.Pools.Orchard.Historical.Bundle} {action : Zcash.Pools.Orchard.Historical.Action}
    (atTx : result.commitments.projection.block.transactions[transactionIndex]? = some tx)
    (selected : pool.projected tx = some bundle) (atAction : bundle.actions[index]? = some action)
    (meaning : SelectedVerifierMeaning primitives before raw result pool transactionIndex)
    (adapter : AdapterMeaning group decoder hash algorithms primitives before raw result.prepared
      result.commitments.projection) :
    ActionHistoryAt sha hash blocks before raw result pool transactionIndex index tx bundle action ∧
    ∃ (source : Occurrence) (plan : Plan) (use : ActionUse),
      source.pool = pool ∧ source.job.txIndex = transactionIndex ∧ bundle.valueBalance = source.tail.balance ∧
      AcceptedUse group decoder hash algorithms source result.prepared result.commitments.projection raw
        result.receipts plan ∧ plan.actions[index]? = some use ∧
      decodeBase action.nullifier = some use.inputs.nullifier ∧ decodeBase action.commitment = some use.inputs.cmx ∧
      decodeBase bundle.anchor = some use.inputs.anchor := by
  have actionHistory := observed.shieldedActionAt history pool atTx selected atAction
  have readback := actionHistory
  unfold ActionHistoryAt at readback
  obtain ⟨⟨txView, projectionPlan, componentView, tail, wireAction, atView, planned, _, componentAt,
    tailAt, wireAt, nullifier, cmx, anchor⟩, _⟩ := readback
  obtain ⟨source, receipt, original, owner, ordinal, balance, _, paired, shape⟩ :=
    observed.actionAuthorizationOwner history.poolHistory.1 atTx selected
  have originalTx := original.original
  rw [ordinal] at originalTx
  have sameTx := planned.trans (Option.some.inj (atView.symm.trans originalTx))
  have sourceComponent := original.selected.region
  rw [owner] at sourceComponent
  have sameComponent := Option.some.inj
    (componentAt.symm.trans ((component_of_view projectionPlan source.transaction pool sameTx).trans sourceComponent))
  subst componentView
  have sameTail := Option.some.inj (tailAt.symm.trans original.selected.tail)
  subst tail
  obtain ⟨checked, built, checkedVerification⟩ :=
    adapter source receipt original (native_action_meaning original.selected (meaning source receipt original owner ordinal paired))
  have accepted : AcceptedUse group decoder hash algorithms source result.prepared result.commitments.projection raw
      result.receipts checked.val :=
    ⟨original, ⟨receipt, paired, shape⟩, ⟨checked, built, rfl⟩, buildPlan_sound original.wire built, checkedVerification⟩
  have within : index < checked.val.actions.length := by
    rw [accepted.inputs.actionCount]
    exact (List.getElem?_eq_some_iff.mp wireAt).1
  let use := checked.val.actions[index]
  have atUse : checked.val.actions[index]? = some use := List.getElem?_eq_getElem within
  obtain ⟨row, _, rowAt, _, inputs, _, _⟩ := accepted.verifiedActionAt atUse
  have sameRow := Option.some.inj (wireAt.symm.trans rowAt)
  subst row
  refine ⟨actionHistory, source, checked.val, use, owner, ordinal, balance, accepted, atUse, ?_, ?_, ?_⟩
  · rw [nullifier]
    exact inputs.nullifier
  · rw [cmx]
    exact inputs.cmx
  · rw [anchor, inputs.anchor]
    exact accepted.inputs.anchor

/-- Add the landed conditional local contribution law for this same selected
Action and the installed balances of the same block. In particular no
historical root is used to assert ordinary Merkle membership of a witness. -/
theorem MixedStepObservation.shieldedActionContribution {group decoder algorithms native primitives
    sha hash blocks before raw receivedAt result}
    (history : MixedExecutionHistory sha hash blocks before)
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (pool : Pool) {transactionIndex index : Nat} {tx : Transaction}
    {bundle : Zcash.Pools.Orchard.Historical.Bundle} {action : Zcash.Pools.Orchard.Historical.Action}
    (atTx : result.commitments.projection.block.transactions[transactionIndex]? = some tx)
    (selected : pool.projected tx = some bundle) (atAction : bundle.actions[index]? = some action)
    (meaning : SelectedVerifierMeaning native before raw result pool transactionIndex)
    (adapter : AdapterMeaning group decoder hash algorithms native before raw result.prepared
      result.commitments.projection) (laws : GroupLaws group)
    (security : ∀ (source : Occurrence) (plan : Plan), source.pool = pool → source.job.txIndex = transactionIndex →
      AcceptedUse group decoder hash algorithms source result.prepared result.commitments.projection raw result.receipts plan →
      ∃ (transcript : Transcript), Nonempty (FiniteExtraction group primitives algorithms source plan transcript)) :
    ActionHistoryAt sha hash blocks before raw result pool transactionIndex index tx bundle action ∧
    SourceInstalledBalances before result.prepared result.after ∧
    ∃ (source : Occurrence) (plan : Plan) (use : ActionUse) (witness : AuxiliaryInputs) (witnesses : List AuxiliaryInputs),
      source.pool = pool ∧ source.job.txIndex = transactionIndex ∧
      AcceptedUse group decoder hash algorithms source result.prepared result.commitments.projection raw result.receipts plan ∧
      plan.actions[index]? = some use ∧ witnesses[index]? = some witness ∧
      decodeBase action.nullifier = some use.inputs.nullifier ∧ decodeBase action.commitment = some use.inputs.cmx ∧
      decodeBase bundle.anchor = some use.inputs.anchor ∧ ActionRelation group primitives source.revision use.inputs witness ∧
      (pool.flow (PoolEffects.sourceContributions tx source.job.previousOutputs)).delta = -totalNet witnesses := by
  obtain ⟨provenance, source, plan, use, owning, ordinal, balance, accepted, atUse, nf, cmx, anchor⟩ :=
    observed.verifiedShieldedActionAt history pool atTx selected atAction meaning adapter
  obtain ⟨_, ⟨extraction⟩⟩ := security source plan owning ordinal accepted
  obtain ⟨witnesses, ordered, hidden⟩ := accepted.hiddenBalance laws extraction
  obtain ⟨witness, atWitness, relation⟩ := ordered_action_at ordered atUse
  have net := PoolNet.present selected owning balance ordered hidden
  have installed := (observed.poolComposition history.poolHistory.1).1.composition.installed
  exact ⟨provenance, installed, source, plan, use, witness, witnesses, owning, ordinal, accepted, atUse, atWitness,
    nf, cmx, anchor, relation, net.publicDelta PoolEffects.sourceContributions_sound⟩

end Zcash.Validation.Historical.UtxoProvenance
