import Lean
import Lean.Util.CollectAxioms
import Zcash.Chain.Historical.ActionCompositionProofs
import Tests.OrchardActionStatement

namespace Tests.OrchardActionConsumers

open Zcash.Encoding.Fields Zcash.Types Zcash.Pools.Orchard.Statement
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Chain.Historical
open Zcash.Accounting.PoolEffects Zcash.Validation.Historical
open ActionAuthorization UtxoProvenance

/-- Inspect one exact original Action and its separately verified signature,
then recover its conditional intended relation at the same ordinal. -/
theorem original_action {group decoder hash algorithms source prepared projection raw receipts plan witnesses}
    {primitives : Primitives}
    (accepted : AcceptedUse group decoder hash algorithms source prepared projection raw receipts plan)
    (ordered : OrderedActions (ActionRelation group primitives source.revision) (plan.actions.map (·.inputs)) witnesses)
    {index : Nat} {use : ActionUse} (selected : plan.actions[index]? = some use) :
    ∃ action signature witness, source.component.actions[index]? = some action ∧
      source.tail.actionSigs[index]? = some signature ∧ witnesses[index]? = some witness ∧
      SourceAction plan.anchor source.tail.flags (source.pool.crossAddress source.revision source.tail.flags)
        action signature use ∧ use.inputs.instanceValues.length = instanceArity source.revision ∧
      algorithms.spendSignature use.inputs.rk plan.message (signature.extract raw) ∧
      ActionRelation group primitives source.revision use.inputs witness := by
  obtain ⟨action, signature, atAction, atSignature, row, arity, verified⟩ := accepted.verifiedActionAt selected
  obtain ⟨witness, atWitness, relation⟩ := ordered_action_at ordered selected
  exact ⟨action, signature, witness, atAction, atSignature, atWitness, row, arity, verified, relation⟩

/-- The same ordinary ordinal may have both pools. No single combined net or
receipt can substitute for either pool's original-byte verification plan. -/
theorem ordinary_both {group : GroupOps} {decoder : PointDecoder} {primitives : Primitives}
    {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation} {algorithms : Algorithms}
    {native : HistoricalPrimitives} {blocks : List CheckedHistory.AcceptedOccurrence}
    {before : State} {raw : ByteArray} {receivedAt ordinal : Nat} {result : MixedBlockValidation.Accepted}
    {tx : Transaction} {previous : List Zcash.Validation.Historical.Output}
    {orchard ironwood : Zcash.Pools.Orchard.Historical.Bundle}
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (history : MixedExecutionHistory sha hash blocks before)
    (provider : HistoricalProviderContract native raw before result.commitments.projection.block result.prepared result.receipts)
    (adapter : AdapterMeaning group decoder hash algorithms native before raw result.prepared result.commitments.projection)
    (laws : GroupLaws group) (ordinary : 0 < ordinal)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (context : result.prepared.scriptContexts[ordinal]? = some previous)
    (orchardSource : tx.orchard = some orchard) (ironwoodSource : tx.ironwood = some ironwood)
    (security : ∀ source plan, source.job.txIndex = ordinal →
      AcceptedUse group decoder hash algorithms source result.prepared result.commitments.projection raw result.receipts plan →
      ∃ (transcript : Transcript), Nonempty (FiniteExtraction group primitives algorithms source plan transcript)) :
    ∃ (flows : Contributions) (fee orchardNet ironwoodNet : Int),
      PoolNet group primitives .orchard tx orchardNet ∧ PoolNet group primitives .ironwood tx ironwoodNet ∧
      flows.transparent.delta + flows.sprout.delta + flows.sapling.delta - orchardNet - ironwoodNet = -fee ∧
      PoolLedger.SourceInstalledBalances before result.prepared result.after := by
  have parent := history.poolHistory.1
  obtain ⟨composition, _, _, _, orchardWitnesses, _, _, _, _, _, orchardNet, _⟩ :=
    observed.actionComposition parent provider adapter laws (pool := .orchard) atTx orchardSource
      (fun source plan _ index accepted => security source plan index accepted)
  obtain ⟨_, _, _, _, ironwoodWitnesses, _, _, _, _, _, ironwoodNet, _⟩ :=
    observed.actionComposition parent provider adapter laws (pool := .ironwood) atTx ironwoodSource
      (fun source plan _ index accepted => security source plan index accepted)
  obtain ⟨_, _, _, _, _, flows, fee, effect, _⟩ := observed.poolContext history ordinary atTx context
  exact ⟨flows, fee, totalNet orchardWitnesses, totalNet ironwoodWitnesses, orchardNet, ironwoodNet,
    ordinary_action_composition effect orchardNet ironwoodNet, composition.composition.installed⟩

/-- The ordered witnesses for the whole candidate give both modern
installed deltas without replacing the checked coinbase or reserve terms. -/
theorem installed_both {group : GroupOps} {decoder : PointDecoder} {primitives : Primitives}
    {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation} {algorithms : Algorithms}
    {native : HistoricalPrimitives} {blocks : List CheckedHistory.AcceptedOccurrence}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (observed : MixedStepObservation sha hash before raw receivedAt result)
    (history : MixedExecutionHistory sha hash blocks before)
    (provider : HistoricalProviderContract native raw before result.commitments.projection.block result.prepared result.receipts)
    (adapter : AdapterMeaning group decoder hash algorithms native before raw result.prepared result.commitments.projection)
    (laws : GroupLaws group)
    (security : ∀ source plan,
      AcceptedUse group decoder hash algorithms source result.prepared result.commitments.projection raw result.receipts plan →
      ∃ (transcript : Transcript), Nonempty (FiniteExtraction group primitives algorithms source plan transcript)) :
    ∃ orchard ironwood,
      OrderedActions (PoolNet group primitives .orchard) result.commitments.projection.block.transactions orchard ∧
      OrderedActions (PoolNet group primitives .ironwood) result.commitments.projection.block.transactions ironwood ∧
      result.after.orchard.valueBalance = before.orchard.valueBalance - orchard.sum ∧
      result.after.ironwood.valueBalance = before.ironwood.valueBalance - ironwood.sum :=
  (observed.actionInstalledDeltas history.poolHistory.1 provider adapter laws security).2.2

open Lean Elab Command

private def exactDependencies : List (Name × List Name) := [
  (``original_action, [``AcceptedUse.verifiedActionAt, ``ordered_action_at]),
  (``ordinary_both, [``MixedStepObservation.actionComposition, ``MixedStepObservation.poolContext,
    ``ordinary_action_composition]),
  (``installed_both, [``MixedStepObservation.actionInstalledDeltas]),
  (``SourcePlan.instanceAt, [``Plan.instanceAt, ``SourcePlan.actionAt]),
  (``accepted_use_of_receipt, [``native_action_meaning, ``buildPlan_sound]),
  (``MixedStepObservation.actionAuthorization, [``MixedStepObservation.actionAuthorizationOwner,
    ``native_meanings_from_exact_shapes, ``exact_native_meaning_at, ``accepted_use_of_receipt]),
  (``MixedStepObservation.actionComposition, [``MixedStepObservation.actionAuthorization,
    ``AcceptedUse.hiddenBalance, ``MixedStepObservation.poolComposition, ``PoolNet.publicDelta]),
  (``MixedStepObservation.actionInstalledDeltas, [``MixedStepObservation.actionComposition,
    ``installed_action_deltas]),
  (``AcceptedUse.hiddenBalance, [``conditionalBalance, ``Occurrence.Original.signed_and_signatures,
    ``BundleOpenings.of_actionRelations]),
  (``installed_action_deltas, [``prepared_modern_deltas]),
  (``buildPlan_sound, []),
  (``buildPlan_complete, [``buildPlan_sound]),
  (``canonical_verify_jobs, [])]

private def separatingModels : List Name := [
  ``Tests.OrchardActionStatement.modelPreNu62, ``Tests.OrchardActionStatement.modelFixedPreNu63,
  ``Tests.OrchardActionStatement.modelPostNu63, ``Tests.OrchardActionStatement.instanceOrderAndArity,
  ``Tests.OrchardActionStatement.oldNoteSeparates, ``Tests.OrchardActionStatement.newNoteSeparates,
  ``Tests.OrchardActionStatement.addressSeparates, ``Tests.OrchardActionStatement.merkleSeparates,
  ``Tests.OrchardActionStatement.commitmentSeparates, ``Tests.OrchardActionStatement.nullifierSeparates,
  ``Tests.OrchardActionStatement.spendAuthoritySeparates, ``Tests.OrchardActionStatement.enableSpendSeparates,
  ``Tests.OrchardActionStatement.enableOutputSeparates, ``Tests.OrchardActionStatement.exceptionalCommitmentsAndAddress,
  ``Tests.OrchardActionStatement.exceptionalMerkleHash, ``Tests.OrchardActionStatement.dummyEnabledSpend,
  ``Tests.OrchardActionStatement.crossAddressSeparatesDummyBase,
  ``Tests.OrchardActionStatement.crossAddressSeparatesDummyTransmission,
  ``Tests.OrchardActionStatement.fieldBoundary, ``Tests.OrchardActionStatement.pointEncodingsAndNonidentity,
  ``Tests.OrchardActionStatement.noncanonicalPointX, ``Tests.OrchardActionStatement.nonCurveXStillAField,
  ``Tests.OrchardActionStatement.nonexceptionalConclusions, ``Tests.OrchardActionStatement.dummyWithDisabledFlags,
  ``Tests.OrchardActionStatement.crossAddressPermittedDummyPostNu63,
  ``Tests.OrchardActionStatement.crossAddressPermittedDummyPreNu63,
  ``Tests.OrchardActionStatement.authorizationKeyBothSigns, ``Tests.OrchardActionStatement.valueAndRandomnessDomains,
  ``Tests.OrchardActionStatement.canonicalScalarSeparates,
  ``Tests.OrchardActionStatement.nullifierReducesInBaseFieldBeforeLift,
  ``Tests.OrchardActionStatement.newNoteRhoIsPublicNullifier, ``Tests.OrchardActionStatement.noteCommitMessageOrder,
  ``Tests.OrchardActionStatement.merkleOrderAndNoncanonical, ``Tests.OrchardActionStatement.bindingKeySignAndMultiplicity,
  ``Tests.OrchardActionStatement.presentZeroCanHaveGrossFlow,
  ``Tests.OrchardActionStatement.oppositePoolErrorsMustNotCancel,
  ``Tests.OrchardActionStatement.residualSharpSingleAction, ``Tests.OrchardActionStatement.smallModelNoWrapRequired]

run_cmd do
  let env ← getEnv
  let allowedAxioms : NameSet := [``propext, ``Classical.choice, ``Quot.sound].foldl
    (fun allowed name => allowed.insert name) {}
  for (consumer, required) in exactDependencies ++ (separatingModels.map fun name => (name, [])) do
    let some (.thmInfo info) := env.find? consumer | throwError "Action proof is missing: {consumer}"
    let used := (ConstantInfo.thmInfo info).getUsedConstantsAsSet
    for dependency in required do
      unless used.contains dependency do
        throwError "{consumer} does not use {dependency}"
    for dependency in ← collectAxioms consumer do
      unless allowedAxioms.contains dependency do
        throwError "{consumer} uses unexpected axiom {dependency}"
    IO.println s!"orchard-action-proof: {consumer}"

end Tests.OrchardActionConsumers
