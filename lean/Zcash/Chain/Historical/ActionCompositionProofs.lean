module

public import Zcash.Validation.Historical.ActionAuthorizationProofs

@[expose] public section

namespace Zcash.Validation.Historical.ActionAuthorization

open Zcash.Types Zcash.Pools.Orchard.Statement Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Primitives.Blake2b256 (Interpretation)
open Zcash.Accounting.PoolEffects

/-- Algebraic readback under supplied ordered Action witnesses, without
signature extraction or the proposed balance equality. -/
theorem SourcePlan.bindingResidual {group hash primitives source plan witnesses}
    (inputs : SourcePlan group hash source plan) (laws : GroupLaws group)
    (ordered : OrderedActions (ActionRelation group primitives source.revision)
      (plan.actions.map (·.inputs)) witnesses) :
    plan.bindingKey = group.commit (totalRandomness witnesses) (residual witnesses source.tail.balance) := by
  have openings : BundleOpenings group plan.commitments witnesses := by
    simpa [Plan.commitments, List.map_map, Function.comp_def] using BundleOpenings.of_actionRelations ordered
  rw [inputs.bindingKey, bindingKey_residual laws openings]

/-- The residual/count premises come from the original occurrence and signed
wire field. Neither local verification nor a positive compatibility receipt
provides the secure revision or any extraction resources. -/
theorem Verification.hiddenBalance {group hash algorithms source prepared projection raw plan}
    {primitives : Primitives} {transcript : Transcript}
    (verified : Verification algorithms source plan)
    (original : source.Original prepared projection raw) (inputs : SourcePlan group hash source plan)
    (laws : GroupLaws group) (extraction : FiniteExtraction group primitives algorithms source plan transcript) :
    ∃ witnesses, OrderedActions (ActionRelation group primitives source.revision)
      (plan.actions.map (·.inputs)) witnesses ∧ source.tail.balance = totalNet witnesses := by
  obtain ⟨witnesses, actionReturned, ordered⟩ := extraction.actionProof verified.aggregate
  obtain ⟨zero, bindingReturned⟩ := extraction.bindingSignature verified.binding
  have associated := extraction.associate witnesses zero actionReturned bindingReturned
  have security := extraction.commitmentSecurity
  have openings : BundleOpenings group plan.commitments witnesses := by
    simpa [Plan.commitments, List.map_map, Function.comp_def] using BundleOpenings.of_actionRelations ordered
  have count : plan.commitments.length < 2 ^ 16 := by
    simpa [Plan.commitments, inputs.actionCount] using original.selected.size.2
  refine ⟨witnesses, ordered, ?_⟩
  let message := Hash32.ofWireBytes32 plan.message.val plan.message.property
  have reduction (key : Point) (derived : key = group.bindingKey plan.commitments source.tail.balance)
      (opening : ZeroOpening group key)
      (pair : extraction.paired transcript key message (residualOpening witnesses source.tail.balance) opening.opening)
      (secure : TranscriptNoEquivocation group extraction.paired transcript key message) :
      source.tail.balance = totalNet witnesses := by
    subst key
    exact conditionalBalance laws openings source.tail.balance count original.signed_and_signatures.1
      opening pair secure
  exact reduction plan.bindingKey inputs.bindingKey zero associated security

theorem AcceptedUse.hiddenBalance {group decoder hash algorithms source prepared projection raw receipts plan}
    {primitives : Primitives} {transcript : Transcript}
    (accepted : AcceptedUse group decoder hash algorithms source prepared projection raw receipts plan)
    (laws : GroupLaws group) (extraction : FiniteExtraction group primitives algorithms source plan transcript) :
    ∃ witnesses, OrderedActions (ActionRelation group primitives source.revision)
      (plan.actions.map (·.inputs)) witnesses ∧ source.tail.balance = totalNet witnesses :=
  accepted.verifies.hiddenBalance accepted.original accepted.inputs laws extraction

/-- Select the exact index in the extracted witness list without allowing an
Action of the same shape at another index to substitute. -/
theorem ordered_action_at {group primitives revision witnesses} {uses : List ActionUse}
    (ordered : OrderedActions (ActionRelation group primitives revision) (uses.map ActionUse.inputs) witnesses)
    {index : Nat} {use : ActionUse} (selected : uses[index]? = some use) :
    ∃ witness, witnesses[index]? = some witness ∧ ActionRelation group primitives revision use.inputs witness := by
  induction uses generalizing witnesses index with
  | nil => simp at selected
  | cons first rest ih =>
    cases witnesses with
    | nil => cases ordered
    | cons witness witnesses =>
      cases ordered with
      | cons current later =>
        cases index with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at selected
          subst use
          exact ⟨witness, rfl, current⟩
        | succ index => exact ih later selected

def Pool.flow (pool : Pool) (flows : Contributions) : Flow :=
  match pool with
  | .orchard => flows.orchard
  | .ironwood => flows.ironwood

theorem Pool.source_flow (pool : Pool) {tx : Transaction} {previous : List Output} {flows : Contributions}
    (readback : PoolEffects.SourceTransactionContributions tx previous flows) :
    pool.flow flows = Flow.ofBalance (Zcash.Pools.Orchard.Historical.balance (pool.projected tx)) := by
  cases pool
  · exact readback.orchard
  · exact readback.ironwood

theorem PoolNet.publicBalance {group primitives pool tx net}
    (readback : PoolNet group primitives pool tx net) :
    Zcash.Pools.Orchard.Historical.balance (pool.projected tx) = net := by
  cases readback with
  | absent noBundle => simp [noBundle, Zcash.Pools.Orchard.Historical.balance]
  | present projected _ serialized _ balance =>
    simpa [projected, Zcash.Pools.Orchard.Historical.balance] using serialized.trans balance

theorem PoolNet.publicDelta {group primitives pool tx net previous flows}
    (netReadback : PoolNet group primitives pool tx net)
    (readback : PoolEffects.SourceTransactionContributions tx previous flows) :
    (pool.flow flows).delta = -net := by
  rw [pool.source_flow readback, Flow.ofBalance_delta, netReadback.publicBalance]

/-- Two separate pool witnesses are required even if their net values cancel.
Sprout and Sapling retain their already checked public contributions. -/
theorem ordinary_action_composition {group primitives before height start finish tx previous flows fee orchard ironwood}
    (ordinary : PoolEffects.SourceOrdinaryEffect before height start tx previous flows fee finish)
    (orchardNet : PoolNet group primitives .orchard tx orchard)
    (ironwoodNet : PoolNet group primitives .ironwood tx ironwood) :
    flows.transparent.delta + flows.sprout.delta + flows.sapling.delta - orchard - ironwood = -fee := by
  obtain ⟨_, _, _, _, _, readback, _⟩ := ordinary.evidence
  have orchardDelta := orchardNet.publicDelta readback
  have ironwoodDelta := ironwoodNet.publicDelta readback
  have total := ordinary.negative_fee
  change flows.orchard.delta = -orchard at orchardDelta
  change flows.ironwood.delta = -ironwood at ironwoodDelta
  change flows.transparent.delta + flows.sprout.delta + flows.sapling.delta + flows.orchard.delta +
    flows.ironwood.delta = -fee at total
  omega

private theorem folded_modern_deltas {state height start finish txs}
    (fold : SourceOrdinaries state height start txs finish) :
    finish.orchardValueDelta = start.orchardValueDelta -
      (txs.map fun tx => Zcash.Pools.Orchard.Historical.balance tx.orchard).sum ∧
    finish.ironwoodValueDelta = start.ironwoodValueDelta -
      (txs.map fun tx => Zcash.Pools.Orchard.Historical.balance tx.ironwood).sum := by
  induction fold with
  | empty => simp
  | append step _ ih =>
    rcases ih with ⟨orchard, ironwood⟩
    simp only [List.map_cons, List.sum_cons]
    rw [orchard, ironwood, step.orchardDelta, step.ironwoodDelta]
    constructor <;> omega

theorem prepared_modern_deltas {before block prepared} (fold : SourcePreparedFold before block prepared) :
    prepared.orchardDelta = -(block.transactions.map fun tx => Zcash.Pools.Orchard.Historical.balance tx.orchard).sum ∧
    prepared.ironwoodDelta = -(block.transactions.map fun tx => Zcash.Pools.Orchard.Historical.balance tx.ironwood).sum := by
  obtain ⟨coinbase, ordinary, _, _, _, _, folded, ordered, _, _, _, _, _, _, folds,
    _, _, _, _, _, _, _, _, _, orchard, ironwood, _⟩ := fold
  obtain ⟨orchardFold, ironwoodFold⟩ := folded_modern_deltas folds
  rw [ordered, orchard, ironwood, orchardFold, ironwoodFold]
  simp only [List.map_cons, List.sum_cons, sourceCoinbaseFold]
  constructor <;> omega

private theorem ordered_net_sum {group primitives pool txs nets}
    (net : OrderedActions (PoolNet group primitives pool) txs nets) :
    (txs.map fun tx => Zcash.Pools.Orchard.Historical.balance (pool.projected tx)).sum = nets.sum := by
  induction net with
  | nil => rfl
  | cons head _ tail => simp only [List.map_cons, List.sum_cons, head.publicBalance, tail]

/-- Use the same checked installation, with one net visit per original
transaction in each pool. Coinbase keeps its separate checked accounting. -/
theorem installed_action_deltas {group primitives before block prepared receipts after orchard ironwood}
    (composition : Zcash.Chain.Historical.PoolLedger.SourceInstalledPoolComposition before block prepared receipts after)
    (orchardNet : OrderedActions (PoolNet group primitives .orchard) block.transactions orchard)
    (ironwoodNet : OrderedActions (PoolNet group primitives .ironwood) block.transactions ironwood) :
    after.orchard.valueBalance = before.orchard.valueBalance - orchard.sum ∧
    after.ironwood.valueBalance = before.ironwood.valueBalance - ironwood.sum := by
  obtain ⟨orchardPublic, ironwoodPublic⟩ := prepared_modern_deltas composition.ordered.source
  change prepared.orchardDelta =
    -(block.transactions.map fun tx => Zcash.Pools.Orchard.Historical.balance (Pool.orchard.projected tx)).sum at orchardPublic
  change prepared.ironwoodDelta =
    -(block.transactions.map fun tx => Zcash.Pools.Orchard.Historical.balance (Pool.ironwood.projected tx)).sum at ironwoodPublic
  rw [ordered_net_sum orchardNet] at orchardPublic
  rw [ordered_net_sum ironwoodNet] at ironwoodPublic
  rw [composition.installed.orchard, composition.installed.ironwood, orchardPublic, ironwoodPublic]
  constructor <;> omega

end Zcash.Validation.Historical.ActionAuthorization

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Types Zcash.Encoding.Fields Zcash.Pools.Orchard.Statement Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open Zcash.Accounting.PoolEffects
open ActionAuthorization

/-- Select either Action pool in the actual observed block, including coinbase.
The checked coinbase, reserves, installed balances, roots and ledger result
continue to come from the same observation. No ordinary fee law is applied to
coinbase, and there is no assertion about historical anchor ancestry. -/
theorem MixedStepObservation.actionComposition {group : GroupOps} {decoder : PointDecoder}
    {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation} {algorithms : Algorithms}
    {native : HistoricalPrimitives} {primitives : Primitives} {before : State} {raw : ByteArray}
    {receivedAt ordinal : Nat} {result : MixedBlockValidation.Accepted} {tx : Transaction} {pool : Pool}
    {bundle : Zcash.Pools.Orchard.Historical.Bundle}
    (observed : MixedStepObservation sha hash before raw receivedAt result) (parent : AcceptedHistory before)
    (provider : HistoricalProviderContract native raw before result.commitments.projection.block result.prepared result.receipts)
    (adapter : AdapterMeaning group decoder hash algorithms native before raw result.prepared result.commitments.projection)
    (laws : GroupLaws group)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : pool.projected tx = some bundle)
    (security : ∀ source plan, source.pool = pool → source.job.txIndex = ordinal →
      AcceptedUse group decoder hash algorithms source result.prepared result.commitments.projection raw result.receipts plan →
      ∃ (transcript : Transcript), Nonempty (FiniteExtraction group primitives algorithms source plan transcript)) :
    SourceMixedPoolComposition sha hash before raw receivedAt result ∧
    SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after ∧
    ∃ source plan witnesses, source.pool = pool ∧ source.job.txIndex = ordinal ∧
      AcceptedUse group decoder hash algorithms source result.prepared result.commitments.projection raw result.receipts plan ∧
      OrderedActions (ActionRelation group primitives source.revision) (plan.actions.map (·.inputs)) witnesses ∧
      source.tail.balance = totalNet witnesses ∧ PoolNet group primitives pool tx (totalNet witnesses) ∧
      (pool.flow (PoolEffects.sourceContributions tx source.job.previousOutputs)).delta = -totalNet witnesses := by
  obtain ⟨source, plan, exactPool, exactIndex, balance, _, accepted⟩ :=
    observed.actionAuthorization parent provider adapter atTx present
  obtain ⟨_, ⟨extraction⟩⟩ := security source plan exactPool exactIndex accepted
  obtain ⟨witnesses, ordered, hidden⟩ := accepted.hiddenBalance laws extraction
  have readback := PoolNet.present present exactPool balance ordered hidden
  obtain ⟨composition, ledger⟩ := observed.poolComposition parent
  exact ⟨composition, ledger, source, plan, witnesses, exactPool, exactIndex, accepted, ordered, hidden,
    readback, readback.publicDelta PoolEffects.sourceContributions_sound⟩

private theorem ordered_pool_nets {group primitives pool} {txs : List Transaction}
    (atIndex : ∀ (index : Nat) tx, txs[index]? = some tx → ∃ net, PoolNet group primitives pool tx net) :
    ∃ nets, OrderedActions (PoolNet group primitives pool) txs nets := by
  induction txs with
  | nil => exact ⟨[], .nil⟩
  | cons first rest ih =>
    obtain ⟨net, head⟩ := atIndex 0 first rfl
    obtain ⟨nets, tail⟩ := ih fun index tx selected => atIndex (index + 1) tx (by simpa using selected)
    exact ⟨net :: nets, .cons head tail⟩

/-- Read both installed modern balances from the ordered transactions of
the same accepted occurrence. Only present bundles use an extraction premise.
Coinbase, reserve, bounds and other pools keep the existing checked composition. -/
theorem MixedStepObservation.actionInstalledDeltas {group : GroupOps} {decoder : PointDecoder}
    {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation} {algorithms : Algorithms}
    {native : HistoricalPrimitives} {primitives : Primitives} {before : State} {raw : ByteArray}
    {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (observed : MixedStepObservation sha hash before raw receivedAt result) (parent : AcceptedHistory before)
    (provider : HistoricalProviderContract native raw before result.commitments.projection.block result.prepared result.receipts)
    (adapter : AdapterMeaning group decoder hash algorithms native before raw result.prepared result.commitments.projection)
    (laws : GroupLaws group)
    (security : ∀ source plan,
      AcceptedUse group decoder hash algorithms source result.prepared result.commitments.projection raw result.receipts plan →
      ∃ (transcript : Transcript), Nonempty (FiniteExtraction group primitives algorithms source plan transcript)) :
    SourceMixedPoolComposition sha hash before raw receivedAt result ∧
    SourceLedgerDelta before result.commitments.projection.block result.prepared.feeTotal result.after ∧
    ∃ orchard ironwood,
      OrderedActions (PoolNet group primitives .orchard) result.commitments.projection.block.transactions orchard ∧
      OrderedActions (PoolNet group primitives .ironwood) result.commitments.projection.block.transactions ironwood ∧
      result.after.orchard.valueBalance = before.orchard.valueBalance - orchard.sum ∧
      result.after.ironwood.valueBalance = before.ironwood.valueBalance - ironwood.sum := by
  have atIndex (pool : Pool) : ∀ (ordinal : Nat) tx,
      result.commitments.projection.block.transactions[ordinal]? = some tx →
      ∃ net, PoolNet group primitives pool tx net := by
    intro ordinal tx atTx
    cases projected : pool.projected tx with
    | none => exact ⟨0, .absent projected⟩
    | some bundle =>
      obtain ⟨_, _, _, _, witnesses, _, _, _, _, _, net, _⟩ :=
        observed.actionComposition parent provider adapter laws atTx projected
          (fun source plan _ _ accepted => security source plan accepted)
      exact ⟨totalNet witnesses, net⟩
  obtain ⟨orchard, orchardNet⟩ := ordered_pool_nets (atIndex .orchard)
  obtain ⟨ironwood, ironwoodNet⟩ := ordered_pool_nets (atIndex .ironwood)
  obtain ⟨composition, ledger⟩ := observed.poolComposition parent
  exact ⟨composition, ledger, orchard, ironwood, orchardNet, ironwoodNet,
    installed_action_deltas composition.composition orchardNet ironwoodNet⟩

end Zcash.Validation.Historical.UtxoProvenance
