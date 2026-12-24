module

import Lean
meta import Zcash.Meta.CompilerLowering
import Zcash.Runtime.Historical.MixedBlockProbe

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Zcash.Accounting.Amount
import all Zcash.Accounting.Arithmetic
import all Zcash.Accounting.Historical
import all Zcash.Accounting.Historical.Exec
import all Zcash.Accounting.Historical.Nsm
import all Zcash.Accounting.Historical.Spec
import all Zcash.Block.Framing.Exec
import all Zcash.Block.Framing.Spec
import all Zcash.Block.Legacy.Spec
import all Zcash.Block.Supported.Exec
import all Zcash.Block.Supported.Spec
import all Zcash.Block.V1.Spec
import all Zcash.Commitments.AuthorizationMerkle.Batches
import all Zcash.Commitments.AuthorizationMerkle.Exec
import all Zcash.Commitments.AuthorizationMerkle.Spec
import all Zcash.Commitments.Historical
import all Zcash.Commitments.History.CacheExec
import all Zcash.Commitments.History.CacheSpec
import all Zcash.Commitments.History.FrontierExec
import all Zcash.Commitments.History.FrontierSpec
import all Zcash.Commitments.History.NodeExec
import all Zcash.Commitments.History.NodeSpec
import all Zcash.Commitments.History.Plan
import all Zcash.Commitments.HistoryAuthorization.Exec
import all Zcash.Commitments.HistoryAuthorization.Spec
import all Zcash.Commitments.TransactionMerkle.Batches
import all Zcash.Commitments.TransactionMerkle.Exec
import all Zcash.Commitments.TransactionMerkle.Spec
import all Zcash.Encoding.Fields.CompositionExec
import all Zcash.Encoding.Fields.CompositionSpec
import all Zcash.Encoding.Fields.Exec
import all Zcash.Encoding.Fields.LittleEndian
import all Zcash.Encoding.Fields.Spec
import all Zcash.Encoding.Words.Exec
import all Zcash.Encoding.Words.Spec
import all Zcash.Header.Compact
import all Zcash.Header.Historical
import all Zcash.Header.Historical.Arithmetic
import all Zcash.Header.Historical.Context
import all Zcash.Header.Historical.Exec
import all Zcash.Header.Historical.Spec
import all Zcash.Header.Wire.Exec
import all Zcash.Header.Wire.Spec
import all Zcash.Network.Historical
import all Zcash.Network.Public
import all Zcash.Pools.Orchard.Historical
import all Zcash.Pools.Orchard.NoteTree.Codec
import all Zcash.Pools.Orchard.NoteTree.CodecSpec
import all Zcash.Pools.Orchard.NoteTree.Compression
import all Zcash.Pools.Orchard.NoteTree.Exec
import all Zcash.Pools.Orchard.NoteTree.Spec
import all Zcash.Pools.Orchard.Recovery.Concrete
import all Zcash.Pools.Orchard.Recovery.Exec
import all Zcash.Pools.Orchard.Recovery.Replay
import all Zcash.Pools.Orchard.Recovery.Spec
import all Zcash.Pools.Orchard.Recovery.Types
import all Zcash.Pools.Orchard.Statement.Balance
import all Zcash.Pools.Orchard.Statement.Spec
import all Zcash.Pools.Orchard.WireV5.Exec
import all Zcash.Pools.Orchard.WireV5.Spec
import all Zcash.Pools.Sapling
import all Zcash.Pools.Sapling.HistoricalExec
import all Zcash.Pools.Sapling.NoteTree.Codec
import all Zcash.Pools.Sapling.NoteTree.CodecSpec
import all Zcash.Pools.Sapling.NoteTree.Compression
import all Zcash.Pools.Sapling.NoteTree.Spec
import all Zcash.Pools.Sapling.Recovery.Concrete
import all Zcash.Pools.Sapling.Recovery.Exec
import all Zcash.Pools.Sapling.Recovery.Replay
import all Zcash.Pools.Sapling.Recovery.Spec
import all Zcash.Pools.Sapling.Recovery.Types
import all Zcash.Pools.Sapling.Statement.Coordinates
import all Zcash.Pools.Sapling.Statement.Spec
import all Zcash.Pools.Sapling.WireV4.Exec
import all Zcash.Pools.Sapling.WireV4.Spec
import all Zcash.Pools.Sapling.WireV5.Exec
import all Zcash.Pools.Sapling.WireV5.Spec
import all Zcash.Pools.Sprout
import all Zcash.Pools.Sprout.Fields
import all Zcash.Pools.Sprout.FieldsExec
import all Zcash.Pools.Sprout.Groth16Wire.Exec
import all Zcash.Pools.Sprout.Groth16Wire.Spec
import all Zcash.Pools.Sprout.HistoricalExec
import all Zcash.Pools.Sprout.Wire.Exec
import all Zcash.Pools.Sprout.Wire.Spec
import all Zcash.Pools.Transparent.Historical
import all Zcash.Pools.Transparent.Historical.Exec
import all Zcash.Pools.Transparent.Script.Exec
import all Zcash.Pools.Transparent.Script.Spec
import all Zcash.Pools.Transparent.Script.VM.Exec
import all Zcash.Pools.Transparent.Script.VM.Local
import all Zcash.Pools.Transparent.Script.VM.Meaning
import all Zcash.Pools.Transparent.Script.VM.Plan
import all Zcash.Pools.Transparent.Script.VM.Replay
import all Zcash.Pools.Transparent.Script.VM.SigningExec
import all Zcash.Pools.Transparent.Script.VM.SigningSpec
import all Zcash.Pools.Transparent.Script.VM.Spec
import all Zcash.Pools.Transparent.Script.VM.Types
import all Zcash.Pools.Transparent.Script.VM.Values
import all Zcash.Primitives.Blake2b
import all Zcash.Primitives.Blake2b.Compression
import all Zcash.Primitives.Blake2b.CompressionModel
import all Zcash.Primitives.Blake2b.Constants
import all Zcash.Primitives.Blake2b.Digest
import all Zcash.Primitives.Blake2b.Model
import all Zcash.Primitives.Blake2b256.Batch.Exec
import all Zcash.Primitives.Blake2b256.Batch.Spec
import all Zcash.Primitives.Blake2b256.Compression.Constants
import all Zcash.Primitives.Blake2b256.Compression.Exec
import all Zcash.Primitives.Blake2b256.Compression.Spec
import all Zcash.Primitives.Blake2b256.Exec
import all Zcash.Primitives.Blake2b256.Model
import all Zcash.Primitives.Blake2b256.Spec
import all Zcash.Primitives.Blake2b512.Exec
import all Zcash.Primitives.Blake2b512.Model
import all Zcash.Primitives.Blake2b512.Spec
import all Zcash.Primitives.Historical
import all Zcash.Primitives.Historical.Types
import all Zcash.Primitives.Sha256.Batch.Exec
import all Zcash.Primitives.Sha256.Batch.Local
import all Zcash.Primitives.Sha256.Batch.Spec
import all Zcash.Primitives.Sha256.Exec
import all Zcash.Primitives.Sha256.Fips.Fast
import all Zcash.Primitives.Sha256.Fips.Impl
import all Zcash.Primitives.Sha256.Fips.Lengths
import all Zcash.Primitives.Sha256.Fips.Spec
import all Zcash.Primitives.Sha256.Fips.Vec
import all Zcash.Primitives.Sha256.Spec
import all Zcash.Runtime.Historical.Frames
import all Zcash.Runtime.Historical.History
import all Zcash.Runtime.Historical.MixedBlockProbe
import all Zcash.Runtime.Historical.NoteTree
import all Zcash.Runtime.Historical.Protocol
import all Zcash.Runtime.Historical.SaplingTree
import all Zcash.Runtime.Historical.SaplingTreePureReplay
import all Zcash.Runtime.Historical.ScriptBackend
import all Zcash.Runtime.Historical.ScriptProbe
import all Zcash.Runtime.Historical.ScriptTrace
import all Zcash.Runtime.LegacyIdentity.Sha256
import all Zcash.Runtime.SignatureDigest.Blake2b
import all Zcash.Transaction.AuthorizationCommitment.V5.Exec
import all Zcash.Transaction.AuthorizationCommitment.V5.Spec
import all Zcash.Transaction.AuthorizationCommitment.V6.Exec
import all Zcash.Transaction.AuthorizationCommitment.V6.Spec
import all Zcash.Transaction.Digest.V5.EffectsExec
import all Zcash.Transaction.Digest.V5.EffectsSpec
import all Zcash.Transaction.Digest.V5.Fields
import all Zcash.Transaction.Digest.V5.Staged
import all Zcash.Transaction.Digest.V5.StagedSpec
import all Zcash.Transaction.Digest.V5.Tree
import all Zcash.Transaction.Digest.V6.Exec
import all Zcash.Transaction.Digest.V6.Fields
import all Zcash.Transaction.Digest.V6.Spec
import all Zcash.Transaction.Digest.V6.Staged
import all Zcash.Transaction.EffectiveV2.Exec
import all Zcash.Transaction.EffectiveV2.Spec
import all Zcash.Transaction.Envelope.Exec
import all Zcash.Transaction.Envelope.Spec
import all Zcash.Transaction.Historical
import all Zcash.Transaction.Identity.PreV5.Exec
import all Zcash.Transaction.Identity.PreV5.Spec
import all Zcash.Transaction.Identity.V5.Exec
import all Zcash.Transaction.Identity.V5.Spec
import all Zcash.Transaction.Identity.V6.Exec
import all Zcash.Transaction.Identity.V6.Spec
import all Zcash.Transaction.JoinSplitAuthorization.Exec
import all Zcash.Transaction.JoinSplitAuthorization.Spec
import all Zcash.Transaction.Legacy.Exec
import all Zcash.Transaction.Legacy.Spec
import all Zcash.Transaction.SignatureDigest.Context
import all Zcash.Transaction.SignatureDigest.ScriptZipExec
import all Zcash.Transaction.SignatureDigest.ScriptZipSpec
import all Zcash.Transaction.SignatureDigest.Sprout.Context
import all Zcash.Transaction.SignatureDigest.Sprout.Exec
import all Zcash.Transaction.SignatureDigest.Sprout.Spec
import all Zcash.Transaction.SignatureDigest.Staged
import all Zcash.Transaction.SignatureDigest.V3.Context
import all Zcash.Transaction.SignatureDigest.V3.Exec
import all Zcash.Transaction.SignatureDigest.V3.Spec
import all Zcash.Transaction.SignatureDigest.V4.Context
import all Zcash.Transaction.SignatureDigest.V4.Exec
import all Zcash.Transaction.SignatureDigest.V4.Spec
import all Zcash.Transaction.SignatureDigest.V5.Exec
import all Zcash.Transaction.SignatureDigest.V5.Spec
import all Zcash.Transaction.SignatureDigest.V6.Exec
import all Zcash.Transaction.SignatureDigest.V6.Spec
import all Zcash.Transaction.Supported.Exec
import all Zcash.Transaction.Supported.Spec
import all Zcash.Transaction.Transparent.Wire.Exec
import all Zcash.Transaction.Transparent.Wire.Spec
import all Zcash.Transaction.V1.Exec
import all Zcash.Transaction.V1.Spec
import all Zcash.Transaction.V3.Exec
import all Zcash.Transaction.V3.Spec
import all Zcash.Transaction.V4.Exec
import all Zcash.Transaction.V4.Spec
import all Zcash.Transaction.V5.Exec
import all Zcash.Transaction.V5.Spec
import all Zcash.Transaction.V6.Exec
import all Zcash.Transaction.V6.Spec
import all Zcash.Transaction.VersionWord.Exec
import all Zcash.Transaction.VersionWord.Spec
import all Zcash.Types
import all Zcash.Upgrades.Historical
import all Zcash.Upgrades.HistoricalShieldedLimits
import all Zcash.Validation.Historical.ActionAuthorizationSpec
import all Zcash.Validation.Historical.AdmissionSpec
import all Zcash.Validation.Historical.BlockProjectionSpec
import all Zcash.Validation.Historical.CompletionSpec
import all Zcash.Validation.Historical.ConcreteBlakeExec
import all Zcash.Validation.Historical.ConcreteRecovery
import all Zcash.Validation.Historical.ConcreteShaExec
import all Zcash.Validation.Historical.Exec
import all Zcash.Validation.Historical.HistoryExec
import all Zcash.Validation.Historical.HistorySpec
import all Zcash.Validation.Historical.HistoryStaged
import all Zcash.Validation.Historical.Integration
import all Zcash.Validation.Historical.IronwoodRecoveryExec
import all Zcash.Validation.Historical.IronwoodRecoverySpec
import all Zcash.Validation.Historical.LegacyProjectionSpec
import all Zcash.Validation.Historical.MixedBlockCommitmentsExec
import all Zcash.Validation.Historical.MixedBlockCommitmentsSpec
import all Zcash.Validation.Historical.MixedBlockCommitmentsStaged
import all Zcash.Validation.Historical.MixedBlockCommitmentsStagedSpec
import all Zcash.Validation.Historical.MixedBlockProjectionExec
import all Zcash.Validation.Historical.MixedBlockProjectionSpec
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.MixedBlockValidationSpec
import all Zcash.Validation.Historical.NativeSpec
import all Zcash.Validation.Historical.NoteTreeOccurrenceSpec
import all Zcash.Validation.Historical.NoteTreeOccurrences
import all Zcash.Validation.Historical.NoteTreeStaged
import all Zcash.Validation.Historical.NoteTreeStagedSpec
import all Zcash.Validation.Historical.NoteTreeValidation
import all Zcash.Validation.Historical.NoteTreeValidationSpec
import all Zcash.Validation.Historical.SaplingAuthorizationExec
import all Zcash.Validation.Historical.SaplingAuthorizationSpec
import all Zcash.Validation.Historical.SaplingPlanSpec
import all Zcash.Validation.Historical.SaplingRecoveryExec
import all Zcash.Validation.Historical.SaplingRecoverySpec
import all Zcash.Validation.Historical.SaplingTreeOccurrenceSpec
import all Zcash.Validation.Historical.SaplingTreeOccurrences
import all Zcash.Validation.Historical.SaplingTreeStaged
import all Zcash.Validation.Historical.SaplingTreeStagedSpec
import all Zcash.Validation.Historical.SaplingTreeValidation
import all Zcash.Validation.Historical.SaplingTreeValidationSpec
import all Zcash.Validation.Historical.ScriptDigestExec
import all Zcash.Validation.Historical.ScriptDigestSpec
import all Zcash.Validation.Historical.ScriptExecutionExec
import all Zcash.Validation.Historical.ScriptExecutionSpec
import all Zcash.Validation.Historical.ScriptShaExec
import all Zcash.Validation.Historical.SigopsExec
import all Zcash.Validation.Historical.SigopsSpec
import all Zcash.Validation.Historical.Spec
import all Zcash.Validation.Historical.StateInvariantSpec
import all Zcash.Validation.Historical.SupportedBlockProjectionSpec
import all Zcash.Validation.Historical.SupportedProjectionSpec
import all Zcash.Validation.Historical.TreeRounds
import all Zcash.Validation.Historical.Types
import all Zcash.Validation.Historical.V5ComputedProjectionExec
import all Zcash.Validation.Historical.V5ComputedProjectionSpec
import all Zcash.Validation.Historical.V5PrefixSpec
import all Zcash.Validation.Historical.V5ProjectionSpec
import all Zcash.Validation.Historical.V5SignatureDigestSpec
import all Zcash.Validation.Historical.V6ComputedProjectionExec
import all Zcash.Validation.Historical.V6ComputedProjectionSpec
import all Zcash.Validation.Historical.V6PrefixSpec
import all Zcash.Validation.Historical.V6PreparedContextSpec
import all Zcash.Validation.Historical.V6ProjectionSpec
import all Zcash.Validation.Historical.V6SignatureDigestSpec
-- END generated private audit imports

namespace Tests.ConcreteBlakeRuntime
open Lean Elab Command
open Zcash.Runtime.Historical Zcash.Validation.Historical
open Zcash.Primitives.Blake2b256

private meta def visible (name : Name) : Name := (privateToUserName? name).getD name

/-- Follow the actual bodies, not imports or declaration types alone. Lean's
IO and scalar primitives remain trusted, not alternative Zcash hash providers. -/
private meta def calls (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some (.defnInfo d) := env.find? n then
      for dep in d.value.getUsedConstants do
        if (`Zcash).isPrefixOf (visible dep) then
          stack := stack.push dep
  return seen

run_cmd do
  let env ← getEnv
  let used := calls env ``MixedBlockProbe.run
  for n in used do
    let some info := env.find? n | throwError "missing runtime dependency: {n}"
    if Zcash.Meta.unreviewedRuntime env n info then
      throwError "unreviewed Zcash runtime substitution: {n}"
    if let .defnInfo d := info then
      if d.value.hasSorry then throwError "admitted runtime body: {n}"
  let checks := [
    (`Zcash.Runtime.Historical.MixedBlockProbe.serveCheckedHistory,
      [``MixedBlockValidation.prepareExactM, ``MixedBlockValidation.publishState,
       ``SaplingTreePureReplay.concreteExact, ``ConcreteBlake.validateExact,
       `Zcash.Runtime.Historical.MixedBlockProbe.localBatch, `Zcash.Runtime.Historical.MixedBlockProbe.finish]),
    (`Zcash.Runtime.Historical.MixedBlockProbe.localBatch,
      [``ConcreteBlake.exchange, ``Zcash.Runtime.SignatureDigest.envelope]),
    (`Zcash.Runtime.Historical.MixedBlockProbe.finish,
      [``MixedBlockValidation.finishM, ``History.concreteExchange, ``History.Backend.exchange,
       ``ScriptTrace.capture, ``ScriptTrace.Capture.exchange, ``ScriptTrace.Capture.exhausted,
       ``ScriptExecution.checkM, ``SaplingAuthorization.checkM, ``IronwoodRecovery.check,
       ``SaplingRecovery.check, ``Zcash.Pools.Sapling.Recovery.check, ``Zcash.Primitives.Blake2b256.hash,
       ``SaplingTreeValidation.plan, ``SaplingTreeStaged.run, ``MixedBlockValidation.compareSapling,
       ``NoteTreeStaged.run, ``HistoryStaged.run, ``Batch.check]),
    (``MixedBlockValidation.finishMConcreteRecovery, [``MixedBlockValidation.checkConcreteRecovery,
       ``Zcash.Pools.Sapling.Recovery.checkConcrete, ``Zcash.Pools.Orchard.Recovery.checkConcrete,
       ``Zcash.Primitives.Blake2b.hash512, ``Zcash.Primitives.Blake2b.hash256]),
    (``ScriptTrace.answer, [``ScriptBackend.Backend.call, ``ScriptBackend.Backend.blake,
       ``ScriptBackend.Backend.localBlake, ``ConcreteBlake.exchange]),
    (``ScriptTrace.Capture.exchange, [``ScriptBackend.Backend.localBlake, ``ConcreteBlake.exchange]),
    (``ScriptBackend.Backend.localBlake, [``ConcreteBlake.exchange]),
    (``History.concreteExchange, [``ConcreteBlake.historyExchange, ``ConcreteBlake.exchange]),
    (``ConcreteBlake.exchange, [``Zcash.Primitives.Blake2b256.hash,
      ``Zcash.Primitives.Blake2b.hash256, ``Zcash.Primitives.Blake2b.compress])]
  for (root, required) in checks do
    let some entry := used.toList.find? (fun n => visible n == root)
      | throwError "checked actor does not reach {root}"
    let deps := (calls env entry).toList.map visible
    for dep in required do
      unless deps.contains dep do throwError "concrete runtime omits {dep} from {root}"
    if [``ConcreteBlake.exchange, ``History.concreteExchange, ``ScriptBackend.Backend.localBlake,
        `Zcash.Runtime.Historical.MixedBlockProbe.localBatch].contains root then
      for forbidden in [``History.Backend.exchange, ``ScriptBackend.Backend.blake,
                         ``Zcash.Runtime.SignatureDigest.exchange] do
        if deps.contains forbidden then throwError "local hash reaches {forbidden}"
    IO.println s!"CONCRETE_BLAKE_RUNTIME {root} -> {required}"
  IO.println "CONCRETE_BLAKE_RUNTIME checked Zcash bodies: no unreviewed runtime substitution or sorry"

end Tests.ConcreteBlakeRuntime
