module

import Lean
import Lean.Util.CollectAxioms
import Zcash.Chain.Historical.ScriptExecutionProofs
import Zcash.Pools.Transparent.Script.VM.Witness

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Tests.PrivateHistory
import all Zcash.Accounting.PoolEffects.Spec
import all Zcash.Chain.Historical.ActionCompositionProofs
import all Zcash.Chain.Historical.BranchHistoryProofs
import all Zcash.Chain.Historical.BranchSpec
import all Zcash.Chain.Historical.Domain
import all Zcash.Chain.Historical.LedgerProofs
import all Zcash.Chain.Historical.NoteTreeActionProofs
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
import all Zcash.Chain.Historical.ScriptExecutionProofs
import all Zcash.Chain.Historical.ShieldedCheckedTreeProofs
import all Zcash.Chain.Historical.ShieldedHistoryProofs
import all Zcash.Chain.Historical.ShieldedHistorySpec
import all Zcash.Chain.Historical.ShieldedMixedProofs
import all Zcash.Chain.Historical.SigopsProofs
import all Zcash.Chain.Historical.SigopsSpec
import all Zcash.Pools.Sapling.NoteTree.CodecProofs
import all Zcash.Pools.Sapling.NoteTree.Compression
import all Zcash.Pools.Sapling.NoteTree.CompressionProofs
import all Zcash.Pools.Sapling.Statement.Balance
import all Zcash.Pools.Sapling.Statement.Proofs
import all Zcash.Pools.Transparent.Script.Proofs
import all Zcash.Pools.Transparent.Script.VM.CoreProofs
import all Zcash.Pools.Transparent.Script.VM.CryptoProofs
import all Zcash.Pools.Transparent.Script.VM.DemandProofs
import all Zcash.Pools.Transparent.Script.VM.EndProofs
import all Zcash.Pools.Transparent.Script.VM.IfProofs
import all Zcash.Pools.Transparent.Script.VM.LocalProofs
import all Zcash.Pools.Transparent.Script.VM.PlainProofs
import all Zcash.Pools.Transparent.Script.VM.Proofs
import all Zcash.Pools.Transparent.Script.VM.PushProofs
import all Zcash.Pools.Transparent.Script.VM.SigningProofs
import all Zcash.Pools.Transparent.Script.VM.SkipProofs
import all Zcash.Pools.Transparent.Script.VM.TimeProofs
import all Zcash.Pools.Transparent.Script.VM.Witness
import all Zcash.Primitives.Blake2b.CompressionProofs
import all Zcash.Primitives.Blake2b.Proofs
import all Zcash.Primitives.Blake2b256.Compression.Proofs
import all Zcash.Primitives.Blake2b256.Proofs
import all Zcash.Transaction.EffectiveV2.LayoutProofs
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
import all Zcash.Validation.Historical.ScriptExecutionProofs
import all Zcash.Validation.Historical.ShieldedEvents
import all Zcash.Validation.Historical.ShieldedInventory
import all Zcash.Validation.Historical.SigopsProofs
import all Zcash.Validation.Historical.SigopsWireProofs
import all Zcash.Validation.Historical.V5PreparedContextProofs
-- END generated private audit imports

namespace Tests.ScriptVMDependencies
open Lean Elab Command Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Pools.Transparent.Script

#check ScriptExecution.policy_selection
#check ScriptExecution.retained_history
#check ScriptExecution.concrete_input
#check ScriptDigest.message_iff
#check ScriptExecution.AcceptedInput.instruction
#check Zcash.Transaction.SignatureDigest.Sprout.preimage_iff
#check Zcash.Transaction.SignatureDigest.Sprout.digest_iff
#check Zcash.Transaction.SignatureDigest.Sprout.rawHashType_included
#check Zcash.Transaction.SignatureDigest.Sprout.version_included
#check Zcash.Transaction.SignatureDigest.Sprout.joinSignature_preimage_ignored
#check Zcash.Transaction.SignatureDigest.Sprout.single_selected_output
#check VM.modern_candidate
#print axioms VM.modern_candidate
#check VM.evaluation_event_location
#check VM.located_attempt
#check Zcash.Transaction.SignatureDigest.ScriptZip.digestM_progress
#check ScriptExecution.accepted_input
#check ScriptExecution.InputSource.complete
#check ScriptExecution.checkM_script_error_sound
#check ScriptExecution.checkM_script_error_replayed
#check ScriptExecution.failed_outcome
#check ScriptExecution.failed_outcome_source
#check ScriptExecution.failed_prefix_message
#check ScriptExecution.rejection_retains
#print axioms ScriptExecution.failed_outcome
#print axioms ScriptExecution.failed_prefix_message
#check ScriptExecution.replayInputs_failed
#check ScriptExecution.accepted_history
#check ScriptExecution.AcceptedInput.trial
#print axioms ScriptExecution.accepted_history
#print axioms ScriptExecution.AcceptedInput.trial
#print axioms ScriptExecution.rejection_retains
#print axioms VM.execute_iff
#print axioms VM.realize

run_cmd do
  let env ← getEnv
  for root in [``ScriptExecution.accepted_history, ``ScriptExecution.accepted_input,
      ``ScriptExecution.AcceptedInput.trial, ``ScriptExecution.rejection_retains,
      ``ScriptExecution.AcceptedInput.instruction, ``ScriptExecution.policy_selection,
      ``ScriptExecution.retained_history, ``ScriptExecution.concrete_input,
      ``ScriptDigest.message_iff, ``Zcash.Transaction.SignatureDigest.Sprout.preimage_iff,
      ``Zcash.Transaction.SignatureDigest.ScriptZip.digestM_progress,
      ``Zcash.Transaction.SignatureDigest.Sprout.digest_iff,
      ``Zcash.Transaction.SignatureDigest.Sprout.rawHashType_included,
      ``Zcash.Transaction.SignatureDigest.Sprout.version_included,
      ``Zcash.Transaction.SignatureDigest.Sprout.joinSignature_preimage_ignored,
      ``Zcash.Transaction.SignatureDigest.Sprout.single_selected_output,
      ``VM.evaluation_event_location, ``VM.located_attempt, ``VM.modern_single_equivalence,
      ``VM.evaluation_trial_location, ``VM.evaluation_trial_attempt, ``VM.located_trial_demand,
      ``VM.modern_candidate, ``VM.execute_iff, ``VM.realize, ``ScriptExecution.replay_exact,
      ``ScriptExecution.InputSource.complete,
      ``ScriptExecution.checkM_script_error_sound, ``ScriptExecution.failed_outcome_source,
      ``ScriptExecution.failed_prefix_message, ``ScriptExecution.replayInputs_failed,
      ``ScriptExecution.checkM_script_error_replayed, ``ScriptExecution.failed_outcome] do
    let mut seen : NameSet := {}
    let mut stack := #[root]
    while !stack.isEmpty do
      let name := stack.back!
      stack := stack.pop
      if seen.contains name then continue
      seen := seen.insert name
      if let some info := env.find? name then
        for dep in info.getUsedConstantsAsSet do stack := stack.push dep
    for old in [``HistoricalPrimitives.scripts, ``Sigops.ValidScriptReplies, ``Sigops.ScriptValidity,
        ``ExactNativeMeanings, ``CheckedHistory.ExactRemainingNativeMeanings,
        ``SourceNativeJob, ``HistoricalProviderContract] do
      if seen.contains old then throwError "{root} depends on {old}"
    if root == ``ScriptExecution.accepted_history || root == ``ScriptExecution.accepted_input then
      for symbol in [``MixedBlockValidation.finish_scripts, ``MixedBlockValidation.finishM,
          ``MixedBlockValidation.finishM_success_truthful, ``MixedBlockValidation.planNotes,
          ``VM.execute_iff, ``VM.signing_iff, ``VM.replay_iff, ``ScriptExecution.input_source,
          ``ScriptExecution.checkM_sound, ``ScriptDigest.messageM_sound, ``ScriptDigest.check_sound,
          ``ScriptDigest.message_iff, ``Zcash.Transaction.SignatureDigest.Sprout.preimage_iff,
          ``Zcash.Transaction.SignatureDigest.ScriptZip.digest_iff,
          ``Zcash.Transaction.SignatureDigest.ScriptZip.digestM_sound,
          ``Sigops.accepted_source, ``acceptPrepared] do
        unless seen.contains symbol do throwError "{root} omits {symbol}"
    for axiomName in ← collectAxioms root do
      unless [``Classical.choice, ``propext, ``Quot.sound].contains axiomName do
        throwError "{root} unexpected axiom: {axiomName}"
    IO.println s!"script-vm-proof: {root}"

end Tests.ScriptVMDependencies
