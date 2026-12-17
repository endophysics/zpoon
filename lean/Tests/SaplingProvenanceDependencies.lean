module

import Lean
import Lean.Util.CollectAxioms
import Zcash.Chain.Historical.SaplingProvenanceProofs

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Tests.PrivateHistory
import all Zcash.Accounting.PoolEffects.Spec
import all Zcash.Chain.Historical.ActionCompositionProofs
import all Zcash.Chain.Historical.Domain
import all Zcash.Chain.Historical.LedgerProofs
import all Zcash.Chain.Historical.NoteTreeProofs
import all Zcash.Chain.Historical.NoteTreeSpec
import all Zcash.Chain.Historical.PoolCompositionProofs
import all Zcash.Chain.Historical.PoolLedgerSpec
import all Zcash.Chain.Historical.SaplingBalanceProofs
import all Zcash.Chain.Historical.SaplingCompositionProofs
import all Zcash.Chain.Historical.SaplingFixedProofs
import all Zcash.Chain.Historical.SaplingHistoryProofs
import all Zcash.Chain.Historical.SaplingHistorySpec
import all Zcash.Chain.Historical.SaplingProvenanceProofs
import all Zcash.Chain.Historical.SaplingReadbackProofs
import all Zcash.Chain.Historical.SaplingTreeProofs
import all Zcash.Chain.Historical.SaplingTreeSpec
import all Zcash.Chain.Historical.ShieldedHistoryProofs
import all Zcash.Chain.Historical.ShieldedMixedProofs
import all Zcash.Pools.Sapling.NoteTree.CodecProofs
import all Zcash.Pools.Sapling.NoteTree.Compression
import all Zcash.Pools.Sapling.NoteTree.CompressionProofs
import all Zcash.Pools.Sapling.Statement.Balance
import all Zcash.Pools.Sapling.Statement.Proofs
import all Zcash.Primitives.Blake2b256.Compression.Constants
import all Zcash.Primitives.Blake2b256.Compression.Exec
import all Zcash.Primitives.Blake2b256.Compression.Proofs
import all Zcash.Primitives.Blake2b256.Compression.Spec
import all Zcash.Primitives.Blake2b256.Exec
import all Zcash.Primitives.Blake2b256.Model
import all Zcash.Primitives.Blake2b256.Proofs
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
import all Zcash.Validation.Historical.SaplingAuthorizationProofs
import all Zcash.Validation.Historical.SaplingBalanceProofs
import all Zcash.Validation.Historical.SaplingBalanceSpec
import all Zcash.Validation.Historical.SaplingConstructionProofs
import all Zcash.Validation.Historical.SaplingOwnership
import all Zcash.Validation.Historical.SaplingTreeOccurrenceProofs
import all Zcash.Validation.Historical.SaplingTreePreparationProofs
import all Zcash.Validation.Historical.SaplingTreeValidationProofs
import all Zcash.Validation.Historical.ShieldedEvents
import all Zcash.Validation.Historical.ShieldedInventory
import all Zcash.Validation.Historical.V5PreparedContextProofs
-- END generated private audit imports

namespace Tests.SaplingProvenanceDependencies

open Lean Elab Command Meta
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Chain.Historical SaplingHistory UtxoProvenance
open Zcash.Pools.Sapling.NoteTree (Pedersen)
open SaplingTreeValidation (TreeRepresents InitialRootAgreement)

private meta def dependencies (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen := ({} : NameSet).insert root
  let mut pending := #[root]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if let some info := env.find? name then
      for dependency in info.getUsedConstantsAsSet do
        if !seen.contains dependency then
          seen := seen.insert dependency
          pending := pending.push dependency
  return seen

/-- Compare an elaborated signature including implicit parameters and the
conclusion. A hidden additional antecedent is not definitionally equal. -/
private def expected : Prop := ∀ {sha hash p blocks state},
  FixedSaplingHistory sha hash p blocks state → InitialRootAgreement p state.profile →
  MixedExecutionHistory sha hash blocks state ∧ CheckedHistory.Chronological blocks ∧
  SaplingHistory.Inventory blocks state ∧ SaplingTreeAt p blocks state

private def importedTree : Prop := ∃ p leaves tree, TreeRepresents p leaves tree
private def appendOracle : Prop := ∀ primitives raw before block prepared receipts,
  HistoricalProviderContract primitives raw before block prepared receipts

/-- Check the interpreter *argument*, not just occurrence of a constant name.
The constructor telescope has been opened, so a different free variable of
exactly the same type (or a step-local function) cannot pass this check. -/
private meta def fixed (domains : Array Expr) (conclusion : Expr) (target : Name) (argument : Nat) : Bool := Id.run do
  let p := conclusion.getAppArgs[2]!
  for domain in domains do
    if let some use := domain.find? (fun e => e.isAppOf target && e.getAppNumArgs > argument) then
      return use.getAppArgs[argument]! == p
  return false

-- Traverse the full private proof closure, including all generated auxiliaries.
set_option maxHeartbeats 1000000 in
run_cmd do
  let env ← getEnv
  let forbidden := [``HistoricalPrimitives.saplingAppend, ``HistoricalPrimitives.orchardAppend,
    ``HistoricalPrimitives.ironwoodAppend, ``HistoricalPrimitives.historyAppend, ``HistoricalProviderContract,
    ``SourceNativeJob, ``ExactNativeMeanings, ``CheckedHistory.ExactRemainingNativeMeanings,
    ``NoteTreeValidation.ExactNonTreeNativeMeanings, ``SourceAcceptedHistory]
  let checks := [
    (``sourceStreams, [``sourceSpends, ``sourceCommitments]),
    (``historicalSpendReadback, [``spendReadback, ``SpendBytes, ``ShieldedHistory.SourceHistory.originalAt]),
    (``historicalOutputReadback, [``outputReadback, ``SaplingTreeOccurrences.OriginalSite]),
    (``spendSite_to_dto, [``SpendSite]), (``outputSite_to_dto, [``OutputSite]),
    (``modernEmptySpends, []),
    (``SaplingHistory.inventory, [``map_inventory, ``leaf_count, ``ShieldedInventory.Exact, ``SourceFreshEntries]),
    (``SaplingHistory.unrelated_nullifier, [``SourceFreshEntries]),
    (``SaplingHistory.unrelated_anchor, [``SourceCompletionEffects]),
    (``inactive_prefix, [``inactive_step]), (``saplingPosition_lt, [``commitment_at_next]),
    (``FixedSaplingStep.exact, [``MixedBlockValidation.validateExact]),
    (``FixedSaplingStep.concrete, [``ConcreteBlake.exchange_truth, ``ConcreteBlake.history_truth]),
    (``FixedSaplingStep.installation, [``MixedBlockValidation.finishM_success_truthful,
      ``MixedBlockValidation.finish_saplingInstallation, ``MixedBlockValidation.compareSapling]),
    (``FixedSaplingHistory.dormant, [``FixedSaplingStep.inactive, ``SaplingTreeValidation.build_empty]),
    (``FixedSaplingStep.emptyAppend, [``MixedBlockValidation.SaplingInstallation.extendsTree]),
    (``FixedSaplingHistory.refused, [``MixedBlockValidation.publishState]),
    (``FixedSaplingHistory.acceptedCut, [``FixedSaplingHistory.mixed, ``initializeGenesis_success_origin,
      ``SaplingTreeValidation.initialTree_represents, ``FixedSaplingHistory.tree, ``FixedSaplingStep.installation,
      ``SaplingTreeOccurrences.fromOriginal_commitments, ``MixedBlockValidation.SaplingInstallation.extendsTree,
      ``SaplingHistory.inventory, ``SaplingTreeValidation.build_represents, ``SaplingTreeStaged.Truthful]),
    (``FixedSaplingHistory.recordedTree, [``FixedSaplingHistory.acceptedCut, ``anchorValues]),
    (``FixedSaplingHistory.anchorTree, [``FixedSaplingHistory.recordedTree]),
    (``FixedSaplingHistory.outputAt, [``historicalOutputReadback, ``commitment_at_next, ``FixedSaplingHistory.tree]),
    (``FixedSaplingStep.verifiedSpend, [``FixedSaplingHistory.anchorTree, ``spendReadback, ``modernSpendAt,
      ``accepted_parent_anchor, ``accepted_nullifier_cut, ``SaplingAuthorization.SourcePlan.spendAt,
      ``MixedStepObservation.saplingAccounting, ``MixedStepObservation.saplingUse, ``SaplingAuthorization.AcceptedUse]),
    (``FixedSaplingStep.verifiedOutput, [``FixedSaplingHistory.outputAt, ``modernOutputAt,
      ``SaplingAuthorization.SourcePlan.outputAt, ``MixedStepObservation.saplingAccounting,
      ``MixedStepObservation.saplingUse, ``SaplingAuthorization.AcceptedUse])]
  for (claim, needed) in checks do
    let some (.thmInfo info) := env.find? claim | throwError "not a theorem: {claim}"
    let used := dependencies env claim
    for symbol in forbidden do
      if used.contains symbol then throwError "opaque prerequisite {symbol}: {claim}"
    for symbol in needed do
      unless used.contains symbol do throwError "missing dependency {symbol}: {claim}"
    let axioms ← collectAxioms claim
    for name in axioms do
      unless [``Classical.choice, ``propext, ``Quot.sound].contains name do throwError "axiom {name}: {claim}"
    logInfo m!"SAPLING_TYPE {claim}: {info.type}"
    IO.println s!"SAPLING_PROOF {claim} {info.type.hash} axioms {axioms} needs {needed}"
  -- Inspect constructor premises too: an inductive's type by itself says
  -- nothing about fields supplied to the genesis or successor constructors.
  for (name, arity) in [(``FixedSaplingHistory.genesis, 8), (``FixedSaplingHistory.step, 10),
      (``FixedSaplingStep.pure, 12), (``FixedSaplingStep.staged, 28)] do
    let info ← getConstInfo name
    unless info.type.getForallArity == arity do throwError "changed constructor: {name}"
    let used := dependencies env name
    for symbol in ``TreeRepresents :: ``SaplingTreeAt :: ``SaplingHistory.Inventory :: forbidden do
      if used.contains symbol then throwError "supplied conclusion {symbol}: {name}"
    logInfo m!"SAPLING_CONSTRUCTOR {name}: {info.type}"
  liftTermElabM do
    let headline := (← getConstInfo ``FixedSaplingHistory.acceptedCut).type
    let contract ← unfoldDefinition (mkConst ``expected)
    unless ← isDefEq headline contract do throwError "history contract changed"
    for bad in [``importedTree, ``appendOracle] do
      let mutant ← mkArrow (mkConst bad) headline
      if ← isDefEq mutant contract then throwError "accepted extra premise {bad}"
    for (name, target, arg) in [(``FixedSaplingHistory.step, ``FixedSaplingHistory, 2),
        (``FixedSaplingHistory.step, ``FixedSaplingStep, 2),
        (``FixedSaplingStep.pure, ``MixedBlockValidation.finish, 2),
        (``FixedSaplingStep.staged, ``SaplingTreeStaged.Truthful, 0)] do
      let ctor := (← getConstInfo name).type
      forallTelescope ctor fun xs body => do
        let domains ← xs.mapM fun x => liftMetaM (inferType x)
        unless fixed domains body target arg do throwError "different Pedersen at {target}"
        withLocalDeclD `foreign (mkConst ``Pedersen) fun other => do
          let drift := domains.map (·.replaceFVar body.getAppArgs[2]! other)
          if fixed drift body target arg then throwError "undetected drift at {target}"
  IO.println "SAPLING_GUARDS exact-headline supplied-parent native-append pedersen-drift"

end Tests.SaplingProvenanceDependencies
