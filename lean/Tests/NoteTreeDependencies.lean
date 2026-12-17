module

import Lean
import Lean.Util.CollectAxioms
import Zcash.Chain.Historical.NoteTreeActionProofs

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Tests.PrivateHistory
import all Zcash.Accounting.PoolEffects.Spec
import all Zcash.Chain.Historical.Domain
import all Zcash.Chain.Historical.LedgerProofs
import all Zcash.Chain.Historical.NoteTreeActionProofs
import all Zcash.Chain.Historical.NoteTreeProofs
import all Zcash.Chain.Historical.NoteTreeSpec
import all Zcash.Chain.Historical.PoolCompositionProofs
import all Zcash.Chain.Historical.PoolLedgerSpec
import all Zcash.Validation.Historical.ActionAuthorizationExec
import all Zcash.Validation.Historical.ActionAuthorizationOwnership
import all Zcash.Validation.Historical.ActionAuthorizationProofs
import all Zcash.Validation.Historical.NoteTreeNativeSpec
import all Zcash.Validation.Historical.NoteTreeOccurrenceProofs
import all Zcash.Validation.Historical.PoolEffectsProofs
import all Zcash.Validation.Historical.PoolEffectsSpec
import all Zcash.Validation.Historical.PoolReceiptOwnership
import all Zcash.Validation.Historical.PoolStateEffectsProofs
import all Zcash.Validation.Historical.V5PreparedContextProofs
-- END generated private audit imports

namespace Tests.NoteTreeDependencies

open Lean Elab Command
open Zcash.Pools.Orchard.NoteTree
open Zcash.Validation.Historical
open Zcash.Validation.Historical.MixedBlockValidation
open Zcash.Primitives.Historical

private meta def closure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen := ({} : NameSet).insert root
  let mut remaining := #[root]
  while !remaining.isEmpty do
    let name := remaining.back!
    remaining := remaining.pop
    if let some info := env.find? name then
      for dependency in info.getUsedConstantsAsSet do
        if !seen.contains dependency then
          seen := seen.insert dependency
          remaining := remaining.push dependency
  return seen

run_cmd do
  let env ← getEnv
  let claims := [
    (``finish_preserves_noteTree, [``finish_success_plans, ``NoteTreeOccurrences.fromOriginal,
      ``NoteTreeValidation.buildPool_represents, ``NoteTreeValidation.plan_success,
      ``appendMany_represents, ``Tip.Represents, ``Codec.Format]),
    (``finish_noteTree_history, [``finish_success_plans, ``CheckedHistory.candidateLeaf,
      ``CheckedHistory.install, ``NoteTreeValidation.compareTrees]),
    (``finish_leaf_matches_installed, [``finish_noteTree_history, ``CheckedHistory.accepted_leaf_roots,
      ``CheckedHistory.PoolRoots.ofState]),
    (``finishM_success_truthful, [``finishM, ``NoteTreeStaged.run_sound,
      ``NoteTreeStaged.checkReply, ``NoteTreeStaged.Truthful]),
    (``SourceTreeExtension.original_at, [``NoteTreeOccurrences.fromOriginal_at, ``NoteTreeOccurrences.fromOriginal_wire,
      ``Zcash.Pools.Orchard.Statement.decodeBase]),
    (``SourceTreeExtension.verified_action_at, [``SourceTreeExtension.original_at,
      ``NoteTreeOccurrences.fromOriginal_complete, ``ActionAuthorization.AcceptedUse.verifiedActionAt,
      ``ActionAuthorization.Occurrence.Original]),
    (``publishState_error, [``publishState])]
  let forbidden := [``HistoricalPrimitives.orchardAppend, ``HistoricalPrimitives.ironwoodAppend,
    ``HistoricalPrimitives.historyAppend, ``CheckedHistory.ExactRemainingNativeMeanings,
    ``HistoricalProviderContract]
  for (claim, needed) in claims do
    let some (.thmInfo _) := env.find? claim | throwError "note-tree claim is not a kernel theorem: {claim}"
    let used := closure env claim
    for symbol in needed do
      unless used.contains symbol do throwError "note-tree consumer {claim} omits {symbol}"
    for symbol in forbidden do
      if used.contains symbol then throwError "note-tree consumer {claim} regained opaque meaning {symbol}"
    for assumption in ← collectAxioms claim do
      unless [``Classical.choice, ``propext, ``Quot.sound].contains assumption do
        throwError "note-tree consumer {claim} has unexpected axiom {assumption}"
    IO.println s!"note-tree-proof: {claim}"
  let remaining := closure env ``finish_nonTreeNativeMeanings
  for needed in [``NoteTreeValidation.ExactNonTreeNativeMeanings, ``SourceNativeJob,
    ``finalizePrepared_success_exact_shapes, ``finish_success_steps] do
    unless remaining.contains needed do throwError "remaining native meaning certificate omits {needed}"
  if remaining.contains ``CheckedHistory.ExactRemainingNativeMeanings then
    throwError "remaining native meaning certificate regained opaque modern append meaning"
  IO.println "note-tree-proof: residual native meanings"
  let authorization := closure env ``UtxoProvenance.MixedStepObservation.actionAuthorizationFromNonTree
  for needed in [``ActionAuthorization.accepted_use_of_receipt,
    ``UtxoProvenance.MixedStepObservation.actionAuthorizationOwner, ``NoteTreeValidation.ExactNonTreeNativeMeanings] do
    unless authorization.contains needed do throwError "joined verifier certificate omits {needed}"
  for old in [``HistoricalProviderContract, ``CheckedHistory.ExactRemainingNativeMeanings,
    ``UtxoProvenance.MixedStepObservation.actionAuthorization, ``ActionAuthorization.FiniteExtraction] do
    if authorization.contains old then throwError "joined verifier certificate regained old premise {old}"
  IO.println "note-tree-proof: residual native Action ownership"

end Tests.NoteTreeDependencies
