module

import Lean
import Lean.Util.CollectAxioms
import Zcash.Chain.Historical.ScriptExecutionProofs
import Zcash.Pools.Transparent.Script.VM.Witness

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Tests.PrivateHistory
import all Zcash.Accounting.PoolEffects.Spec
import all Zcash.Chain.Historical.ScriptExecutionProofs
import all Zcash.Chain.Historical.SigopsProofs
import all Zcash.Chain.Historical.SigopsSpec
import all Zcash.Pools.Transparent.Script.Proofs
import all Zcash.Pools.Transparent.Script.VM.CoreProofs
import all Zcash.Pools.Transparent.Script.VM.CryptoProofs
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
import all Zcash.Transaction.EffectiveV2.LayoutProofs
import all Zcash.Transaction.V3.LayoutProofs
import all Zcash.Transaction.V4.LayoutProofs
import all Zcash.Validation.Historical.PoolEffectsProofs
import all Zcash.Validation.Historical.PoolEffectsSpec
import all Zcash.Validation.Historical.ScriptExecutionProofs
import all Zcash.Validation.Historical.SigopsProofs
import all Zcash.Validation.Historical.SigopsWireProofs
-- END generated private audit imports

namespace Tests.ScriptVMDependencies
open Lean Elab Command Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Pools.Transparent.Script

#check ScriptExecution.accepted_input
#check ScriptExecution.InputSource.complete
#check ScriptExecution.checkM_script_error_sound
#check ScriptExecution.checkM_script_error_replayed
#check ScriptExecution.failed_outcome
#check ScriptExecution.failed_outcome_source
#check ScriptExecution.failed_prefix_message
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
      ``VM.execute_iff, ``VM.realize, ``ScriptExecution.replay_exact, ``ScriptExecution.InputSource.complete,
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
          ``Sigops.accepted_source, ``acceptPrepared] do
        unless seen.contains symbol do throwError "{root} omits {symbol}"
    for axiomName in ← collectAxioms root do
      unless [``Classical.choice, ``propext, ``Quot.sound].contains axiomName do
        throwError "{root} unexpected axiom: {axiomName}"
    IO.println s!"script-vm-proof: {root}"

end Tests.ScriptVMDependencies
