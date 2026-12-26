module

import Lean
import Lean.Util.CollectAxioms
import Tests.SaplingRecoveryWitness
import Zcash.Chain.Historical.SaplingRecoveryProofs
meta import Tests.SaplingRecoveryWitness
meta import Zcash.Chain.Historical.SaplingRecoveryProofs

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Tests.HistoricalGenesisFixtures
import all Tests.PrivateHistory
import all Tests.SaplingRecoveryWitness
import all Zcash.Accounting.PoolEffects.Spec
import all Zcash.Chain.Historical.ActionCompositionProofs
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Chain.Historical.BranchHistoryProofs
import all Zcash.Chain.Historical.BranchJournal
import all Zcash.Chain.Historical.BranchLedgerProofs
import all Zcash.Chain.Historical.BranchProofs
import all Zcash.Chain.Historical.BranchSpec
import all Zcash.Chain.Historical.Domain
import all Zcash.Chain.Historical.IronwoodRecoveryProofs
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
import all Zcash.Chain.Historical.SaplingRecoveryProofs
import all Zcash.Chain.Historical.SaplingTreeProofs
import all Zcash.Chain.Historical.SaplingTreeSpec
import all Zcash.Chain.Historical.ShieldedCheckedTreeProofs
import all Zcash.Chain.Historical.ShieldedHistoryProofs
import all Zcash.Chain.Historical.ShieldedHistorySpec
import all Zcash.Chain.Historical.ShieldedMixedProofs
import all Zcash.Chain.Retained
import all Zcash.Pools.Orchard.Recovery.Proofs
import all Zcash.Pools.Orchard.Recovery.ReplayProofs
import all Zcash.Pools.Sapling.NoteTree.CodecProofs
import all Zcash.Pools.Sapling.NoteTree.Compression
import all Zcash.Pools.Sapling.NoteTree.CompressionProofs
import all Zcash.Pools.Sapling.Recovery.Proofs
import all Zcash.Pools.Sapling.Recovery.ReplayProofs
import all Zcash.Pools.Sapling.Statement.Balance
import all Zcash.Pools.Sapling.Statement.Proofs
import all Zcash.Primitives.Blake2b.CompressionProofs
import all Zcash.Primitives.Blake2b.Proofs
import all Zcash.Primitives.Blake2b256.Compression.Proofs
import all Zcash.Primitives.Blake2b256.Proofs
import all Zcash.Validation.Historical.ActionAuthorizationExec
import all Zcash.Validation.Historical.ActionAuthorizationOwnership
import all Zcash.Validation.Historical.ActionAuthorizationProofs
import all Zcash.Validation.Historical.ConcreteBlakeExec
import all Zcash.Validation.Historical.ConcreteBlakeProofs
import all Zcash.Validation.Historical.IronwoodRecoveryOwnership
import all Zcash.Validation.Historical.IronwoodRecoveryProofs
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
import all Zcash.Validation.Historical.SaplingRecoveryProofs
import all Zcash.Validation.Historical.SaplingTreeOccurrenceProofs
import all Zcash.Validation.Historical.SaplingTreePreparationProofs
import all Zcash.Validation.Historical.SaplingTreeValidationProofs
import all Zcash.Validation.Historical.ShieldedEvents
import all Zcash.Validation.Historical.ShieldedInventory
import all Zcash.Validation.Historical.V5PreparedContextProofs
-- END generated private audit imports

namespace Tests.SaplingRecovery

open Lean Elab Command Zcash.Validation.Historical Zcash.Primitives.Historical Zcash.Pools.Sapling

#guard SaplingRecoveryWitness.outcomes == ["ok", "authenticationFailure", "transcript", "outgoingScalar",
  "ok", "outgoingPoint", "outgoingPoint", "authenticationFailure", "transcript", "plaintextVersion",
  "transcript", "eskMismatch", "exceptional", "commitmentMismatch", "ephemeralKeyMismatch"]
#guard SaplingRecoveryWitness.fundingCounts == [1, 1, 0, 0]

/- Follow elaborated types *and* bodies, through the ledger and actual retained
branch, rather than auditing the spelling of a theorem's immediate premise. -/
run_cmd do
  let env ← getEnv
  let roots := [``Zcash.Validation.Historical.SaplingRecovery.accepted,
    ``Zcash.Validation.Historical.SaplingRecovery.AcceptedBundle.fundingAt,
    ``Zcash.Chain.Historical.Branch.switch_saplingRecovery,
    ``Zcash.Chain.Historical.Branch.retry_saplingRecovery]
  let mut seen := ({} : NameSet)
  let mut todo := roots.toArray
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some info := env.find? n then
      for dep in info.getUsedConstantsAsSet do
        if !seen.contains dep then todo := todo.push dep
  for n in [``HistoricalPrimitives.coinbaseRecovery, ``ExactNativeMeanings, ``SourceNativeJob,
      ``HistoricalProviderContract, ``CheckedHistory.ExactRemainingNativeMeanings,
      ``Zcash.Chain.Historical.SourceAcceptedHistory] do
    if seen.contains n then throwError "whole native premise reached: {n}"
  for n in [``Recovery.Related, ``Recovery.Truthful, ``Recovery.Plan.replay_sound, ``Recovery.run_sound,
      ``MixedBlockValidation.finish_sapling_recovery, ``MixedBlockValidation.finishM_success_truthful,
      ``Zcash.Validation.Historical.SaplingRecovery.checkRows, ``SaplingAuthorization.owner_from_outputs,
      ``SourceFundingSatisfied, ``UtxoProvenance.MixedStepObservation.poolComposition,
      ``Zcash.Chain.Historical.Branch.BranchHistory.saplingRecovery] do
    unless seen.contains n do throwError "missing actual recovery dependency: {n}"
  for root in roots ++ [``Recovery.related_complete, ``Recovery.related_encoding,
      ``Zcash.Validation.Historical.SaplingRecovery.refusal_retains] do
    for assumption in ← collectAxioms root do
      unless [``Classical.choice, ``propext, ``Quot.sound].contains assumption do
        throwError "unexpected recovery axiom {assumption}"

end Tests.SaplingRecovery
