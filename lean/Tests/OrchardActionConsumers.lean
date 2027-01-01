module

import Lean
import Lean.Util.CollectAxioms
import Zcash.Chain.Historical.ActionCompositionProofs
import Zcash.Chain.Historical.ShieldedCheckedTreeProofs
import Zcash.Runtime.Historical.ShieldedPublicationProofs
import Tests.OrchardActionStatement
import all Tests.ConcreteBlakeDependencies

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Tests.ConcreteBlakeDependencies
import all Tests.OrchardActionStatement
import all Tests.PrivateHistory
import all Zcash.Accounting.PoolEffects.Spec
import all Zcash.Chain.Historical.ActionCompositionProofs
import all Zcash.Chain.Historical.Domain
import all Zcash.Chain.Historical.LedgerProofs
import all Zcash.Chain.Historical.NoteTreeActionProofs
import all Zcash.Chain.Historical.NoteTreeProofs
import all Zcash.Chain.Historical.NoteTreeSpec
import all Zcash.Chain.Historical.PoolCompositionProofs
import all Zcash.Chain.Historical.PoolLedgerSpec
import all Zcash.Chain.Historical.ShieldedCheckedTreeProofs
import all Zcash.Chain.Historical.ShieldedHistoryProofs
import all Zcash.Chain.Historical.ShieldedHistorySpec
import all Zcash.Chain.Historical.ShieldedMixedProofs
import all Zcash.Primitives.Blake2b.CompressionProofs
import all Zcash.Primitives.Blake2b.Proofs
import all Zcash.Primitives.Blake2b256.Compression.Proofs
import all Zcash.Primitives.Blake2b256.Proofs
import all Zcash.Runtime.Historical.CompactJson
import all Zcash.Runtime.Historical.Frames
import all Zcash.Runtime.Historical.History
import all Zcash.Runtime.Historical.ScriptBackendSchema
import all Zcash.Runtime.Historical.ShieldedPublicationProofs
import all Zcash.Runtime.LegacyIdentity.Sha256
import all Zcash.Runtime.SignatureDigest.Blake2b
import all Zcash.Validation.Historical.ActionAuthorizationExec
import all Zcash.Validation.Historical.ActionAuthorizationOwnership
import all Zcash.Validation.Historical.ActionAuthorizationProofs
import all Zcash.Validation.Historical.ConcreteBlakeExec
import all Zcash.Validation.Historical.ConcreteBlakeProofs
import all Zcash.Validation.Historical.NoteTreeNativeSpec
import all Zcash.Validation.Historical.NoteTreeOccurrenceProofs
import all Zcash.Validation.Historical.PoolEffectsProofs
import all Zcash.Validation.Historical.PoolEffectsSpec
import all Zcash.Validation.Historical.PoolReceiptOwnership
import all Zcash.Validation.Historical.PoolStateEffectsProofs
import all Zcash.Validation.Historical.ShieldedEvents
import all Zcash.Validation.Historical.ShieldedInventory
import all Zcash.Validation.Historical.V5PreparedContextProofs
-- END generated private audit imports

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

/-- Independently select one original Action in each pool of the same V6
transaction. The witness for each conditional delta supplies that Action's
verified installed leaf at its own pool's global position. -/
theorem shielded_both {Transcript : Type} {group decoder algorithms native primitives
    sha hash sinsemilla blocks before raw receivedAt result}
    (history : FixedNoteHistory sha hash sinsemilla blocks before)
    (step : FixedNoteStep sha hash sinsemilla before raw receivedAt result)
    (initial : NoteTreeValidation.InitialRootAgreement sinsemilla)
    {transactionIndex : Nat} {index : Pool → Nat} {tx : Transaction}
    {bundle : Pool → Zcash.Pools.Orchard.Historical.Bundle}
    {action : Pool → Zcash.Pools.Orchard.Historical.Action}
    (atTx : result.commitments.projection.block.transactions[transactionIndex]? = some tx)
    (selected : ∀ pool, pool.projected tx = some (bundle pool))
    (atAction : ∀ pool, (bundle pool).actions[index pool]? = some (action pool))
    (meaning : ∀ pool, SelectedVerifierMeaning native before raw result pool transactionIndex)
    (adapter : AdapterMeaning group decoder hash algorithms native before raw result.prepared
      result.commitments.projection) (laws : GroupLaws group)
    (security : ∀ (source : Occurrence) plan, source.job.txIndex = transactionIndex →
      AcceptedUse group decoder hash algorithms source result.prepared result.commitments.projection raw result.receipts plan →
      ∃ (transcript : Transcript), Nonempty (FiniteExtraction group primitives algorithms source plan transcript)) :
    PoolLedger.SourceInstalledBalances before result.prepared result.after ∧
    ∀ pool, CheckedAnchorOrigin sha hash sinsemilla pool blocks before (bundle pool).anchor ∧
      ∃ (source : Occurrence) (use : ActionUse) (witnesses : List AuxiliaryInputs) (leaves : List BaseField),
        source.pool = pool ∧ source.job.txIndex = transactionIndex ∧
        NoteTreeValidation.TreeRepresents sinsemilla leaves
          (ShieldedHistory.poolState pool result.after).current ∧
        leaves[(ShieldedHistory.events pool blocks).length +
          ((ShieldedEvents.blockEventsFrom pool (before.height + 1) 0
            (result.commitments.projection.block.transactions.take transactionIndex)).length + index pool)]? =
              some use.inputs.cmx ∧
        (pool.flow (PoolEffects.sourceContributions tx source.job.previousOutputs)).delta = -totalNet witnesses := by
  have joined := fun pool => step.checkedActionContribution history initial pool
    atTx (selected pool) (atAction pool) (meaning pool) adapter laws
    (fun source plan _ ordinal accepted => security source plan ordinal accepted)
  refine ⟨(joined .orchard).2.2.1, fun pool => ?_⟩
  obtain ⟨_, anchor, _, source, _, use, _, witnesses, leaves, owner, ordinal, _, _, _, _, _, tree, _, position, _, delta⟩ :=
    joined pool
  exact ⟨anchor, source, use, witnesses, leaves, owner, ordinal, tree, position, delta⟩

-- A V5 Orchard selection uses the same public endpoint; no Ironwood bundle
-- or extracted witness is needed just to recover the checked public input.
example {group decoder algorithms native sha hash sinsemilla blocks before raw receivedAt result}
    (history : FixedNoteHistory sha hash sinsemilla blocks before)
    (step : FixedNoteStep sha hash sinsemilla before raw receivedAt result)
    (initial : NoteTreeValidation.InitialRootAgreement sinsemilla)
    {ordinal index : Nat} {tx : Transaction} {bundle : Zcash.Pools.Orchard.Historical.Bundle}
    {action : Zcash.Pools.Orchard.Historical.Action}
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (selected : tx.orchard = some bundle) (atAction : bundle.actions[index]? = some action)
    (meaning : SelectedVerifierMeaning native before raw result .orchard ordinal)
    (adapter : AdapterMeaning group decoder hash algorithms native before raw result.prepared result.commitments.projection) :
    CheckedAnchorOrigin sha hash sinsemilla .orchard blocks before bundle.anchor :=
  (step.verifiedCheckedActionAt history initial .orchard atTx selected atAction meaning adapter).2.1

open Lean Elab Command

private meta def exactDependencies : List (Name × List Name) := [
  (``original_action, [``AcceptedUse.verifiedActionAt, ``ordered_action_at]),
  (``ordinary_both, [``MixedStepObservation.actionComposition, ``MixedStepObservation.poolContext,
    ``ordinary_action_composition]),
  (``installed_both, [``MixedStepObservation.actionInstalledDeltas]),
  (``shielded_both, [``FixedNoteStep.checkedActionContribution]),
  (``MixedExecutionHistory.sourceShieldedHistory, []),
  (``MixedExecutionHistory.shieldedInventories, [``MixedExecutionHistory.sourceShieldedHistory]),
  (``FixedNoteHistory.checkedTrees, [``MixedBlockValidation.finish_preserves_noteTree]),
  (``FixedNoteHistory.anchorTree, [``FixedNoteHistory.recordedTree]),
  (``FixedNoteHistory.acceptedCut, [``FixedNoteHistory.checkedTrees]),
  (``FixedNoteStep.verifiedCheckedActionAt, [``MixedStepObservation.verifiedShieldedActionAt]),
  (``FixedNoteStep.checkedActionContribution, [``MixedStepObservation.shieldedActionContribution]),
  (``FixedNoteStep.installedLeaf, [``MixedBlockValidation.finish_leaf_matches_installed]),
  (``FixedNoteHistory.checkedPublication_refusal, [``Zcash.Runtime.Historical.History.publish_failure]),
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

private meta def separatingModels : List Name := [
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
    -- Balance is a semantic obligation of the accepted use, including
    -- delegated verification. The other entries constrain direct proof roles.
    let used := if consumer == ``AcceptedUse.hiddenBalance then
        Tests.ConcreteBlakeDependencies.dependencies env consumer
      else (ConstantInfo.thmInfo info).getUsedConstantsAsSet
    for dependency in required do
      unless used.contains dependency do
        throwError "{consumer} does not use {dependency}"
    for dependency in ← collectAxioms consumer do
      unless allowedAxioms.contains dependency do
        throwError "{consumer} uses unexpected axiom {dependency}"
    -- Only the receipt uses the source name; audit the exact kernel constant above.
    IO.println s!"orchard-action-proof: {(privateToUserName? consumer).getD consumer}"

end Tests.OrchardActionConsumers
