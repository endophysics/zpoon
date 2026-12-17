module

import Lean
import Lean.Util.CollectAxioms
import Zcash.Chain.Historical.PoolCompositionProofs

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Tests.PrivateHistory
import all Zcash.Accounting.PoolEffects.Spec
import all Zcash.Chain.Historical.Domain
import all Zcash.Chain.Historical.LedgerProofs
import all Zcash.Chain.Historical.PoolCompositionProofs
import all Zcash.Chain.Historical.PoolLedgerSpec
import all Zcash.Validation.Historical.PoolEffectsProofs
import all Zcash.Validation.Historical.PoolEffectsSpec
import all Zcash.Validation.Historical.PoolReceiptOwnership
import all Zcash.Validation.Historical.PoolStateEffectsProofs
-- END generated private audit imports

namespace Tests.CrossPoolDependencies

open Lean Elab Command
open Zcash.Chain.Historical
open Zcash.Validation.Historical
open Zcash.Validation.Historical.UtxoProvenance

/-- The selected consumers must actually use the checked local law and both
original-byte and checked-installation bridges. These dependencies are on
checked declarations rather than on source tokens or file names. -/
private meta def direct : List (Name × List Name) := [
  (``SourcePreparedStep.ledgerDelta, [``PoolEffects.ordinary_cancel, ``SourcePreparedStep.installedBalances]),
  (``SourcePreparedStep.poolComposition, [``PoolEffects.prepared_composition,
    ``SourcePreparedStep.coinbaseAccounting, ``SourcePreparedStep.poolStateEffects, ``SourcePreparedStep.ledgerDelta]),
  (``PoolStateEffects.sourceInstalledPoolEffects_of_source, [``PoolStateEffects.orchard_append_readback,
    ``PoolStateEffects.ironwood_append_readback]),
  (``SourcePreparedStep.orchard_empty, [``PoolStateEffects.SourceOrchardInstalledSlice.noBundles,
    ``PoolStateEffects.SourceOrchardInstalledSlice.activeEmpty, ``prepared_orchard_absent_delta]),
  (``SourcePreparedStep.ironwood_empty, [``PoolStateEffects.SourceIronwoodInstalledSlice.noBundles,
    ``PoolStateEffects.SourceIronwoodInstalledSlice.activeEmpty, ``prepared_ironwood_absent_delta]),
  (``MixedStepObservation.poolComposition, [``MixedStepObservation.source,
    ``CheckedHistory.finalize_prepared_step, ``SourcePreparedStep.poolComposition]),
  (``MixedBlockValidation.validateExact_success_poolComposition, [``MixedStepObservation.poolComposition]),
  (``MixedBlockValidation.staged_success_poolComposition, [``MixedStepObservation.poolComposition]),
  (``MixedStepObservation.poolContext, [``MixedStepObservation.source,
    ``prepared_certified_parent_context, ``mixed_history_certified_parent, ``MixedStepObservation.poolComposition,
    ``PoolLedger.SourceMixedPoolComposition.eventsAt, ``PoolEffects.SourcePreparedComposition.ordinaryAt,
    ``PoolEffects.SourceOrdinaryEffect.negative_fee])]

private meta def closure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen := ({} : NameSet).insert root
  let mut pending := #[root]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if let some information := env.find? name then
      for dependency in information.getUsedConstantsAsSet do
        if !seen.contains dependency then
          seen := seen.insert dependency
          pending := pending.push dependency
  return seen

run_cmd do
  let env ← getEnv
  let allowedAxioms : NameSet := [``propext, ``Classical.choice, ``Quot.sound].foldl
    (fun allowed name => allowed.insert name) {}
  for (consumer, required) in direct do
    let some (.thmInfo information) := env.find? consumer
      | throwError "cross-pool: missing kernel-checked theorem {consumer}"
    let dependencies := (ConstantInfo.thmInfo information).getUsedConstantsAsSet
    for dependency in required do
      unless dependencies.contains dependency do
        throwError "cross-pool: {consumer} does not use {dependency}"
    for name in ← collectAxioms consumer do
      unless allowedAxioms.contains name do
        throwError "cross-pool: {consumer} uses unexpected axiom {name}"
    IO.println s!"cross-pool-proof: {consumer}"
  let history := ``MixedExecutionHistory.poolHistory
  let dependencies := closure env history
  for dependency in [``CheckedHistory.finalize_epoch_step, ``SourcePreparedStep.monetary,
      ``SourcePreparedStep.ledgerDelta, ``mixed_history_certified_parent, ``MixedStepObservation.poolComposition] do
    unless dependencies.contains dependency do
      throwError "cross-pool: the same history must supply {dependency}"
  for name in ← collectAxioms history do
    unless allowedAxioms.contains name do
      throwError "cross-pool: {history} uses unexpected axiom {name}"
  IO.println s!"cross-pool-proof: {history}"

end Tests.CrossPoolDependencies
