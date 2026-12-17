module

import Lean
import Lean.Util.CollectAxioms
import Zcash.Chain.Historical.SaplingTreeProofs

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Tests.PrivateHistory
import all Zcash.Accounting.PoolEffects.Spec
import all Zcash.Chain.Historical.Domain
import all Zcash.Chain.Historical.LedgerProofs
import all Zcash.Chain.Historical.NoteTreeProofs
import all Zcash.Chain.Historical.NoteTreeSpec
import all Zcash.Chain.Historical.PoolCompositionProofs
import all Zcash.Chain.Historical.PoolLedgerSpec
import all Zcash.Chain.Historical.SaplingTreeProofs
import all Zcash.Chain.Historical.SaplingTreeSpec
import all Zcash.Pools.Sapling.NoteTree.CodecProofs
import all Zcash.Pools.Sapling.NoteTree.Compression
import all Zcash.Pools.Sapling.NoteTree.CompressionProofs
import all Zcash.Pools.Sapling.Statement.Proofs
import all Zcash.Validation.Historical.NoteTreeNativeSpec
import all Zcash.Validation.Historical.NoteTreeOccurrenceProofs
import all Zcash.Validation.Historical.PoolEffectsProofs
import all Zcash.Validation.Historical.PoolEffectsSpec
import all Zcash.Validation.Historical.PoolReceiptOwnership
import all Zcash.Validation.Historical.PoolStateEffectsProofs
import all Zcash.Validation.Historical.SaplingTreeOccurrenceProofs
import all Zcash.Validation.Historical.SaplingTreePreparationProofs
import all Zcash.Validation.Historical.SaplingTreeValidationProofs
-- END generated private audit imports

namespace Tests.SaplingTreeDependencies

open Lean Elab Command
open Zcash.Validation.Historical Zcash.Validation.Historical.MixedBlockValidation
open Zcash.Primitives.Historical
open Zcash.Pools.Sapling.NoteTree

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

run_cmd do
  let env ← getEnv
  let forbidden := [``HistoricalPrimitives.saplingAppend, ``HistoricalPrimitives.orchardAppend,
    ``HistoricalPrimitives.ironwoodAppend, ``HistoricalPrimitives.historyAppend, ``HistoricalProviderContract,
    ``SourceNativeJob, ``ExactNativeMeanings, ``CheckedHistory.ExactRemainingNativeMeanings,
    ``NoteTreeValidation.ExactNonTreeNativeMeanings, ``Zcash.Chain.Historical.SourceAcceptedHistory]
  let checks := [
    (``validateExact_saplingTree, [``validateExact, ``prepare_success_source, ``finish,
      ``finish_saplingInstallation, ``compareSapling, ``SaplingTreeValidation.build_checkedRoot,
      ``SaplingTreeValidation.build_represents, ``SaplingTreeValidation.prepare_sound,
      ``Zcash.Pools.Orchard.NoteTree.appendMany_represents, ``Codec.Format, ``referenceRoot,
      ``SaplingTreeOccurrences.orderedSource, ``SaplingTreeOccurrences.fromOriginal,
      ``SourceHeaderCommitment, ``CheckedHistory.candidateLeaf, ``CheckedHistory.install,
      ``ScriptExecution.check, ``SaplingAuthorization.check, ``IronwoodRecovery.check,
      ``Sigops.agrees, ``NoteTreeValidation.plan]),
    (``SaplingInstallation.atOutput, [``SaplingTreeOccurrences.fromOriginal_wire,
      ``SaplingTreeOccurrences.fromOriginal_at, ``SaplingInstallation.extendsTree]),
    (``staged_success_saplingTree, [``finishM_success_truthful, ``staged_success_source,
      ``finish_saplingInstallation, ``SaplingInstallation.extendsTree]),
    (``finishM_success_truthful, [``finishM, ``SaplingTreeStaged.Truthful, ``SaplingTreeStaged.run_sound,
      ``SaplingTreeStaged.checkReply, ``SaplingTreeValidation.plan, ``compareSapling, ``planHistory])]
  for (claim, needed) in checks do
    let some (.thmInfo info) := env.find? claim | throwError "not a theorem: {claim}"
    let used := dependencies env claim
    for symbol in forbidden do
      if used.contains symbol then throwError "Sapling consumer regained opaque meaning {symbol}: {claim}"
    for symbol in needed do
      unless used.contains symbol do throwError "Sapling consumer omitted {symbol}: {claim}"
    for axiomName in ← collectAxioms claim do
      unless [``Classical.choice, ``propext, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName}: {claim}"
    IO.println s!"Sapling consumer: {claim}; type {info.type.hash}; no opaque append or history meaning"
  -- The residual certificate intentionally mentions SourceNativeJob. Its
  -- replacement theorem, not absence from syntax, discharges noninterference.
  for claim in [``finish_nonTreeNativeMeanings, ``NoteTreeValidation.exactNonTreeNativeMeanings_replace] do
    let used := dependencies env claim
    unless used.contains ``NoteTreeValidation.ExactNonTreeNativeMeanings &&
        used.contains ``ExactNativeReceiptShapes && used.contains ``SourceNativeJob do
      throwError "incomplete residual certificate: {claim}"
    IO.println s!"Sapling residual: {claim}"

#print axioms Zcash.Validation.Historical.MixedBlockValidation.validateExact_saplingTree
#print axioms Zcash.Validation.Historical.NoteTreeValidation.exactNonTreeNativeMeanings_replace

end Tests.SaplingTreeDependencies
