module

import Lean
import Lean.Util.CollectAxioms
import Zcash.Experimental.NU8.Authorization.PQ.Proofs
import Zcash.Runtime.V7PQProbe

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Zcash.Accounting.Amount
import all Zcash.Accounting.Arithmetic
import all Zcash.Accounting.ArithmeticProofs
import all Zcash.Accounting.Historical
import all Zcash.Accounting.Historical.Exec
import all Zcash.Accounting.Historical.Nsm
import all Zcash.Accounting.Historical.Proofs
import all Zcash.Accounting.Historical.Spec
import all Zcash.Accounting.PoolEffects.Spec
import all Zcash.Block.Framing.Exec
import all Zcash.Block.Framing.Proofs
import all Zcash.Block.Framing.Spec
import all Zcash.Block.Legacy.Exec
import all Zcash.Block.Legacy.Proofs
import all Zcash.Block.Legacy.Spec
import all Zcash.Block.Supported.Exec
import all Zcash.Block.Supported.Proofs
import all Zcash.Block.Supported.Spec
import all Zcash.Block.V1.Exec
import all Zcash.Block.V1.Proofs
import all Zcash.Block.V1.Spec
import all Zcash.Commitments.Historical
import all Zcash.Encoding.Fields.CompositionExec
import all Zcash.Encoding.Fields.CompositionProofs
import all Zcash.Encoding.Fields.CompositionSpec
import all Zcash.Encoding.Fields.Exec
import all Zcash.Encoding.Fields.LittleEndian
import all Zcash.Encoding.Fields.LocalityProofs
import all Zcash.Encoding.Fields.Proofs
import all Zcash.Encoding.Fields.ReconstructionProofs
import all Zcash.Encoding.Fields.Spec
import all Zcash.Encoding.Words.Exec
import all Zcash.Encoding.Words.Proofs
import all Zcash.Encoding.Words.Spec
import all Zcash.Experimental.NU8.Authorization.Legacy
import all Zcash.Experimental.NU8.Authorization.LegacySpec
import all Zcash.Experimental.NU8.Authorization.PQ.Bonsai
import all Zcash.Experimental.NU8.Authorization.PQ.Bounded
import all Zcash.Experimental.NU8.Authorization.PQ.Concrete
import all Zcash.Experimental.NU8.Authorization.PQ.Coverage
import all Zcash.Experimental.NU8.Authorization.PQ.Instruction
import all Zcash.Experimental.NU8.Authorization.PQ.InstructionProofs
import all Zcash.Experimental.NU8.Authorization.PQ.Proofs
import all Zcash.Experimental.NU8.Authorization.PQ.ReplayProofs
import all Zcash.Experimental.NU8.Authorization.PQ.RunProofs
import all Zcash.Experimental.NU8.Authorization.PQ.Source
import all Zcash.Experimental.NU8.Authorization.PQ.SourceProofs
import all Zcash.Experimental.NU8.Authorization.PQ.Spec
import all Zcash.Experimental.NU8.Authorization.PQ.VM
import all Zcash.Experimental.NU8.Authorization.PQ.VMProofs
import all Zcash.Experimental.NU8.Authorization.PQ.Values
import all Zcash.Experimental.NU8.Authorization.Scope
import all Zcash.Experimental.NU8.Authorization.ScopeProofs
import all Zcash.Experimental.NU8.Coins.CompositionProofs
import all Zcash.Experimental.NU8.Coins.EconomicsExec
import all Zcash.Experimental.NU8.Coins.EconomicsProofs
import all Zcash.Experimental.NU8.Coins.EconomicsSpec
import all Zcash.Experimental.NU8.Coins.Exec
import all Zcash.Experimental.NU8.Coins.Failure
import all Zcash.Experimental.NU8.Coins.FrameExec
import all Zcash.Experimental.NU8.Coins.FrameProofs
import all Zcash.Experimental.NU8.Coins.FrameSpec
import all Zcash.Experimental.NU8.Coins.InventoryExec
import all Zcash.Experimental.NU8.Coins.InventoryProofs
import all Zcash.Experimental.NU8.Coins.InventorySpec
import all Zcash.Experimental.NU8.Coins.ResidualProofs
import all Zcash.Experimental.NU8.Coins.Signing
import all Zcash.Experimental.NU8.Coins.SigningExec
import all Zcash.Experimental.NU8.Coins.SigningProofs
import all Zcash.Experimental.NU8.Coins.Types
import all Zcash.Experimental.NU8.Economics.Streams
import all Zcash.Experimental.NU8.Fees.BatchExec
import all Zcash.Experimental.NU8.Fees.BatchProofs
import all Zcash.Experimental.NU8.Fees.BatchSpec
import all Zcash.Experimental.NU8.Fees.CompositionProofs
import all Zcash.Experimental.NU8.Fees.LegacyExec
import all Zcash.Experimental.NU8.Fees.LegacyProofs
import all Zcash.Experimental.NU8.Fees.LegacySpec
import all Zcash.Experimental.NU8.Fees.ModernExec
import all Zcash.Experimental.NU8.Fees.ModernProofs
import all Zcash.Experimental.NU8.Fees.ModernSpec
import all Zcash.Experimental.NU8.Fees.ReserveExec
import all Zcash.Experimental.NU8.Fees.ReserveProofs
import all Zcash.Experimental.NU8.Fees.ReserveSpec
import all Zcash.Experimental.NU8.Zip219.BalanceExec
import all Zcash.Experimental.NU8.Zip219.BalanceProofs
import all Zcash.Experimental.NU8.Zip219.BalanceSpec
import all Zcash.Experimental.NU8.Zip219.BatchExec
import all Zcash.Experimental.NU8.Zip219.BatchProofs
import all Zcash.Experimental.NU8.Zip219.BatchSpec
import all Zcash.Experimental.NU8.Zip219.Facts
import all Zcash.Experimental.NU8.Zip219.LegacyBlockProofs
import all Zcash.Experimental.NU8.Zip219.LegacyExec
import all Zcash.Experimental.NU8.Zip219.LegacyProofs
import all Zcash.Experimental.NU8.Zip219.LegacySpec
import all Zcash.Experimental.NU8.Zip219.ModernExec
import all Zcash.Experimental.NU8.Zip219.ModernProofs
import all Zcash.Experimental.NU8.Zip219.ModernSpec
import all Zcash.Experimental.NU8.Zip219.RuleExec
import all Zcash.Experimental.NU8.Zip219.RuleProofs
import all Zcash.Experimental.NU8.Zip219.RuleSpec
import all Zcash.Header.Compact
import all Zcash.Header.Historical
import all Zcash.Header.Historical.Arithmetic
import all Zcash.Header.Historical.ArithmeticProofs
import all Zcash.Header.Historical.Context
import all Zcash.Header.Historical.ContextProofs
import all Zcash.Header.Historical.Exec
import all Zcash.Header.Historical.Proofs
import all Zcash.Header.Historical.Spec
import all Zcash.Header.Wire.Exec
import all Zcash.Header.Wire.RefinementProofs
import all Zcash.Header.Wire.Spec
import all Zcash.Network.Historical
import all Zcash.Network.NU8
import all Zcash.Network.Public
import all Zcash.Pools.Orchard.Historical
import all Zcash.Pools.Orchard.Recovery.Types
import all Zcash.Pools.Orchard.WireV5.Exec
import all Zcash.Pools.Orchard.WireV5.Proofs
import all Zcash.Pools.Orchard.WireV5.ReaderProofs
import all Zcash.Pools.Orchard.WireV5.SourceBytesProofs
import all Zcash.Pools.Orchard.WireV5.Spec
import all Zcash.Pools.Orchard.WireV5.ValueReadbackProofs
import all Zcash.Pools.Sapling
import all Zcash.Pools.Sapling.HistoricalExec
import all Zcash.Pools.Sapling.Recovery.Types
import all Zcash.Pools.Sapling.WireV4.Exec
import all Zcash.Pools.Sapling.WireV4.Proofs
import all Zcash.Pools.Sapling.WireV4.Spec
import all Zcash.Pools.Sapling.WireV5.Exec
import all Zcash.Pools.Sapling.WireV5.ExtentProofs
import all Zcash.Pools.Sapling.WireV5.LocalityProofs
import all Zcash.Pools.Sapling.WireV5.Proofs
import all Zcash.Pools.Sapling.WireV5.ReaderProofs
import all Zcash.Pools.Sapling.WireV5.RefinementProofs
import all Zcash.Pools.Sapling.WireV5.Spec
import all Zcash.Pools.Sapling.WireV5.ValueReadbackProofs
import all Zcash.Pools.Sprout
import all Zcash.Pools.Sprout.Fields
import all Zcash.Pools.Sprout.FieldsExec
import all Zcash.Pools.Sprout.FieldsProofs
import all Zcash.Pools.Sprout.Groth16Wire.Exec
import all Zcash.Pools.Sprout.Groth16Wire.Proofs
import all Zcash.Pools.Sprout.Groth16Wire.Spec
import all Zcash.Pools.Sprout.HistoricalExec
import all Zcash.Pools.Sprout.Wire.Exec
import all Zcash.Pools.Sprout.Wire.Proofs
import all Zcash.Pools.Sprout.Wire.Spec
import all Zcash.Pools.Transparent.Historical
import all Zcash.Pools.Transparent.Historical.Exec
import all Zcash.Pools.Transparent.Script.Exec
import all Zcash.Pools.Transparent.Script.Proofs
import all Zcash.Pools.Transparent.Script.Spec
import all Zcash.Pools.Transparent.Script.VM.CoreProofs
import all Zcash.Pools.Transparent.Script.VM.Exec
import all Zcash.Pools.Transparent.Script.VM.Local
import all Zcash.Pools.Transparent.Script.VM.Meaning
import all Zcash.Pools.Transparent.Script.VM.Plan
import all Zcash.Pools.Transparent.Script.VM.SigningExec
import all Zcash.Pools.Transparent.Script.VM.SigningProofs
import all Zcash.Pools.Transparent.Script.VM.SigningSpec
import all Zcash.Pools.Transparent.Script.VM.Spec
import all Zcash.Pools.Transparent.Script.VM.Types
import all Zcash.Pools.Transparent.Script.VM.Values
import all Zcash.Primitives.Blake2b
import all Zcash.Primitives.Blake2b.Compression
import all Zcash.Primitives.Blake2b.CompressionModel
import all Zcash.Primitives.Blake2b.CompressionProofs
import all Zcash.Primitives.Blake2b.Constants
import all Zcash.Primitives.Blake2b.Digest
import all Zcash.Primitives.Blake2b.Model
import all Zcash.Primitives.Blake2b.Proofs
import all Zcash.Primitives.Blake2b256.Batch.Exec
import all Zcash.Primitives.Blake2b256.Batch.Proofs
import all Zcash.Primitives.Blake2b256.Batch.Spec
import all Zcash.Primitives.Blake2b256.Compression.Constants
import all Zcash.Primitives.Blake2b256.Compression.Exec
import all Zcash.Primitives.Blake2b256.Compression.Proofs
import all Zcash.Primitives.Blake2b256.Compression.Spec
import all Zcash.Primitives.Blake2b256.Exec
import all Zcash.Primitives.Blake2b256.Model
import all Zcash.Primitives.Blake2b256.Proofs
import all Zcash.Primitives.Blake2b256.Spec
import all Zcash.Primitives.Blake2b512.Exec
import all Zcash.Primitives.Blake2b512.Spec
import all Zcash.Primitives.Blake2s256.Compression.Constants
import all Zcash.Primitives.Blake2s256.Compression.Exec
import all Zcash.Primitives.Blake2s256.Exec
import all Zcash.Primitives.Blake2s256.Spec
import all Zcash.Primitives.Historical.Types
import all Zcash.Primitives.Sha256.Batch.Exec
import all Zcash.Primitives.Sha256.Batch.Spec
import all Zcash.Primitives.Sha256.Exec
import all Zcash.Primitives.Sha256.Fips.Fast
import all Zcash.Primitives.Sha256.Fips.Impl
import all Zcash.Primitives.Sha256.Fips.Lengths
import all Zcash.Primitives.Sha256.Fips.Spec
import all Zcash.Primitives.Sha256.Fips.Vec
import all Zcash.Primitives.Sha256.Spec
import all Zcash.Runtime.FeesProfile
import all Zcash.Runtime.Historical.Frames
import all Zcash.Runtime.Historical.Protocol
import all Zcash.Runtime.LegacyIdentity.Sha256
import all Zcash.Runtime.NU8Compact
import all Zcash.Runtime.NU8Framing
import all Zcash.Runtime.NU8Report
import all Zcash.Runtime.Report
import all Zcash.Runtime.ReportProducer
import all Zcash.Runtime.TypedCoinInput
import all Zcash.Runtime.TypedCoinReport
import all Zcash.Runtime.V7PQDriver
import all Zcash.Runtime.V7PQProbe
import all Zcash.Runtime.WireV7.DigestObservation
import all Zcash.Runtime.WireV7.Transport
import all Zcash.Transaction.Digest.V5.EffectsExec
import all Zcash.Transaction.Digest.V5.EffectsOrchardProofs
import all Zcash.Transaction.Digest.V5.EffectsProofs
import all Zcash.Transaction.Digest.V5.EffectsSaplingPayloadProofs
import all Zcash.Transaction.Digest.V5.EffectsSpec
import all Zcash.Transaction.Digest.V5.EffectsTransparentProofs
import all Zcash.Transaction.Digest.V5.EffectsUniqueProofs
import all Zcash.Transaction.Digest.V5.Fields
import all Zcash.Transaction.Digest.V5.Tree
import all Zcash.Transaction.Digest.V6.Exec
import all Zcash.Transaction.Digest.V6.Proofs
import all Zcash.Transaction.Digest.V6.Spec
import all Zcash.Transaction.Digest.V7.Build
import all Zcash.Transaction.Digest.V7.Context
import all Zcash.Transaction.Digest.V7.ContextProofs
import all Zcash.Transaction.Digest.V7.Exec
import all Zcash.Transaction.Digest.V7.Plan
import all Zcash.Transaction.Digest.V7.Proofs
import all Zcash.Transaction.Digest.V7.Reconstruction
import all Zcash.Transaction.Digest.V7.ReconstructionProofs
import all Zcash.Transaction.Digest.V7.Source
import all Zcash.Transaction.Digest.V7.SourceProofs
import all Zcash.Transaction.Digest.V7.Spec
import all Zcash.Transaction.Digest.V7.SpentProofs
import all Zcash.Transaction.Digest.V7.Staged
import all Zcash.Transaction.Digest.V7.StagedProofs
import all Zcash.Transaction.Digest.V7.TreeProofs
import all Zcash.Transaction.Digest.V7.Types
import all Zcash.Transaction.EffectiveV2.Exec
import all Zcash.Transaction.EffectiveV2.LocalityProofs
import all Zcash.Transaction.EffectiveV2.Proofs
import all Zcash.Transaction.EffectiveV2.Spec
import all Zcash.Transaction.Envelope.Exec
import all Zcash.Transaction.Envelope.Proofs
import all Zcash.Transaction.Envelope.Spec
import all Zcash.Transaction.Historical
import all Zcash.Transaction.Identity.V5.Exec
import all Zcash.Transaction.Identity.V5.Proofs
import all Zcash.Transaction.Identity.V5.Properties
import all Zcash.Transaction.Identity.V5.Spec
import all Zcash.Transaction.Identity.V6.Exec
import all Zcash.Transaction.Identity.V6.Proofs
import all Zcash.Transaction.Identity.V6.Spec
import all Zcash.Transaction.JoinSplitAuthorization.Exec
import all Zcash.Transaction.JoinSplitAuthorization.Proofs
import all Zcash.Transaction.JoinSplitAuthorization.Spec
import all Zcash.Transaction.Legacy.Exec
import all Zcash.Transaction.Legacy.Proofs
import all Zcash.Transaction.Legacy.Spec
import all Zcash.Transaction.SignatureDigest.Context
import all Zcash.Transaction.SignatureDigest.Staged
import all Zcash.Transaction.SignatureDigest.V3.Context
import all Zcash.Transaction.SignatureDigest.V3.Exec
import all Zcash.Transaction.SignatureDigest.V3.FinalProofs
import all Zcash.Transaction.SignatureDigest.V3.Spec
import all Zcash.Transaction.Supported.Exec
import all Zcash.Transaction.Supported.Proofs
import all Zcash.Transaction.Supported.Spec
import all Zcash.Transaction.Transparent.Wire.Exec
import all Zcash.Transaction.Transparent.Wire.LocalityProofs
import all Zcash.Transaction.Transparent.Wire.Proofs
import all Zcash.Transaction.Transparent.Wire.SourceBytesProofs
import all Zcash.Transaction.Transparent.Wire.Spec
import all Zcash.Transaction.Transparent.Wire.ValueReadbackProofs
import all Zcash.Transaction.V1.Exec
import all Zcash.Transaction.V1.LocalityProofs
import all Zcash.Transaction.V1.Proofs
import all Zcash.Transaction.V1.Spec
import all Zcash.Transaction.V3.Exec
import all Zcash.Transaction.V3.Proofs
import all Zcash.Transaction.V3.Spec
import all Zcash.Transaction.V4.Exec
import all Zcash.Transaction.V4.Proofs
import all Zcash.Transaction.V4.Spec
import all Zcash.Transaction.V5.Exec
import all Zcash.Transaction.V5.LayoutProofs
import all Zcash.Transaction.V5.LocalityProofs
import all Zcash.Transaction.V5.Proofs
import all Zcash.Transaction.V5.Spec
import all Zcash.Transaction.V5.ValueReadbackProofs
import all Zcash.Transaction.V6.Exec
import all Zcash.Transaction.V6.LayoutProofs
import all Zcash.Transaction.V6.LocalityProofs
import all Zcash.Transaction.V6.Proofs
import all Zcash.Transaction.V6.Spec
import all Zcash.Transaction.V6.ValueReadbackProofs
import all Zcash.Transaction.V7.Coinbase.Exec
import all Zcash.Transaction.V7.Coinbase.Proofs
import all Zcash.Transaction.V7.Coinbase.Raw
import all Zcash.Transaction.V7.Coinbase.RawProofs
import all Zcash.Transaction.V7.Coinbase.Spec
import all Zcash.Transaction.V7.Envelope.Basics
import all Zcash.Transaction.V7.Envelope.Exec
import all Zcash.Transaction.V7.Envelope.Layout
import all Zcash.Transaction.V7.Envelope.LayoutProofs
import all Zcash.Transaction.V7.Envelope.MapProofs
import all Zcash.Transaction.V7.Envelope.Maps
import all Zcash.Transaction.V7.Envelope.Payload
import all Zcash.Transaction.V7.Envelope.PayloadProofs
import all Zcash.Transaction.V7.Envelope.Proofs
import all Zcash.Transaction.V7.Envelope.Spec
import all Zcash.Transaction.V7.Envelope.Writer
import all Zcash.Transaction.V7.Envelope.WriterProofs
import all Zcash.Transaction.V7.Shielded.Exec
import all Zcash.Transaction.V7.Shielded.IndexProofs
import all Zcash.Transaction.V7.Shielded.Projection
import all Zcash.Transaction.V7.Shielded.ProjectionProofs
import all Zcash.Transaction.V7.Shielded.ProjectionSpec
import all Zcash.Transaction.V7.Shielded.ReaderProofs
import all Zcash.Transaction.V7.Shielded.ReconstructionProofs
import all Zcash.Transaction.V7.Shielded.SiteProofs
import all Zcash.Transaction.V7.Shielded.Sites
import all Zcash.Transaction.V7.Shielded.Spec
import all Zcash.Transaction.V7.Shielded.Writer
import all Zcash.Transaction.V7.Transparent.Assembly
import all Zcash.Transaction.V7.Transparent.Exec
import all Zcash.Transaction.V7.Transparent.IndexProofs
import all Zcash.Transaction.V7.Transparent.Projection
import all Zcash.Transaction.V7.Transparent.ProjectionProofs
import all Zcash.Transaction.V7.Transparent.ProjectionSpec
import all Zcash.Transaction.V7.Transparent.ReaderProofs
import all Zcash.Transaction.V7.Transparent.ReconstructionProofs
import all Zcash.Transaction.V7.Transparent.SiteProofs
import all Zcash.Transaction.V7.Transparent.Sites
import all Zcash.Transaction.V7.Transparent.Spec
import all Zcash.Transaction.V7.Transparent.Writer
import all Zcash.Transaction.VersionWord.Exec
import all Zcash.Transaction.VersionWord.Proofs
import all Zcash.Transaction.VersionWord.Spec
import all Zcash.Types
import all Zcash.Upgrades.Historical
import all Zcash.Upgrades.HistoricalShieldedLimits
import all Zcash.Validation.Historical.AdmissionSpec
import all Zcash.Validation.Historical.CompletionSpec
import all Zcash.Validation.Historical.Exec
import all Zcash.Validation.Historical.OrchardEffects
import all Zcash.Validation.Historical.PoolEffectsProofs
import all Zcash.Validation.Historical.PoolEffectsSpec
import all Zcash.Validation.Historical.Proofs
import all Zcash.Validation.Historical.Spec
import all Zcash.Validation.Historical.StateInvariant
import all Zcash.Validation.Historical.StateInvariantSpec
import all Zcash.Validation.Historical.Types
import all Zcash.Validation.Historical.V5ProjectionExec
import all Zcash.Validation.Historical.V5ProjectionProofs
import all Zcash.Validation.Historical.V5ProjectionSpec
import all Zcash.Validation.Historical.V6ProjectionExec
import all Zcash.Validation.Historical.V6ProjectionProofs
import all Zcash.Validation.Historical.V6ProjectionSpec
-- END generated private audit imports

namespace Tests.V7PQDependencies
open Lean Elab Command Zcash.Experimental.NU8.Authorization.PQ

private meta def requireDeps (env : Environment) (root : Name) (required : List Name)
    (forbidden : List Name := []) : CommandElabM Unit := do
  let mut seen : NameSet := {}
  let mut pending := #[root]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some info := env.find? n then
      for dep in info.getUsedConstantsAsSet do
        unless seen.contains dep do pending := pending.push dep
  for n in required do
    unless (env.find? n).isSome && seen.contains n do throwError "{root} omits {n}"
    logInfo m!"pq: {root} uses {n}"
  for n in forbidden do
    if seen.contains n then throwError "{root} depends on {n}"
    logInfo m!"pq: {root} independent of {n}"

run_cmd do
  let env ← getEnv
  for root in [``Bonsai.verify_iff, ``Bonsai.qualifying_chain_cost, ``Bonsai.signature_fields_exact,
      ``Bonsai.signature_readback, ``VM.parse_source, ``VM.parse_pushes_valid, ``VM.parse_framing,
      ``VM.checks_eq_countP, ``Authorized.empty, ``Execution.cost, ``retained,
      ``VM.execute_success, ``VM.replay_iff, ``VM.parse_commitment, ``every_input, ``every_output,
      ``VM.local_preserved, ``VM.execute_body, ``input_execution,
      ``OriginalJob.signing, ``check_iff, ``check_refusal, ``verified, ``hashed, ``pending, ``interval_cost] do
    for n in ← collectAxioms root do
      unless [``Classical.choice, ``propext, ``Quot.sound].contains n do
        throwError "{root} has unexpected axiom {n}"
    logInfo m!"pq: audited {root}"
  requireDeps env ``Zcash.Runtime.V7PQ.evaluate [``Zcash.Experimental.NU8.Authorization.submit,
    ``Zcash.Runtime.V7PQ.drive, ``Zcash.Runtime.V7PQ.binding, ``VM.parse, ``VM.execute, ``VM.dispatch,
    ``VM.bodyCommitment, ``finish, ``jobs, ``supported, ``replay, ``VM.replay, ``Record.resource]
  requireDeps env ``every_input [``Zcash.Experimental.NU8.Authorization.bound, ``OriginalJob.coin,
    ``OriginalJob.source, ``VM.parse_commitment, ``check_iff, ``job_at]
  requireDeps env ``input_execution [``every_input, ``Execution.ran, ``VM.execute_body, ``VM.advance_sound,
    ``VM.execute_success, ``VM.BodyRun, ``Zcash.Pools.Transparent.Script.step_spec]
  let excluded := [``VM.execute, ``VM.loop, ``VM.advance, ``VM.dispatch, ``VM.replay, ``VM.Runs,
    ``VM.stackFailure, ``VM.operandLimit, ``VM.finishCheck, ``VM.finish, ``VM.forbidden]
  requireDeps env ``VM.BodyRun.mk [``VM.initial, ``VM.Fits, ``VM.Steps, ``Zcash.Pools.Transparent.Script.VM.truth] excluded
  requireDeps env ``VM.Steps.next [``Zcash.Pools.Transparent.Script.InstructionSpec, ``VM.Allowed, ``VM.Effect, ``VM.Fits] excluded
  requireDeps env ``VM.Effect.check [``VM.Answer, ``VM.CheckStack] excluded
  requireDeps env ``VM.Effect.time [``VM.Operands, ``VM.Context.sequence, ``VM.Context.lockTime] excluded
  requireDeps env ``VM.Local.mk [``Zcash.Pools.Transparent.Script.VM.localOp, ``VM.Operands, ``VM.Banned] excluded
  requireDeps env ``VM.local_preserved [``Zcash.Pools.Transparent.Script.VM.InstructionEffect.localSuccess,
    ``Zcash.Pools.Transparent.Script.VM.InstructionRun.effect]
  for n in [``VM.Allowed, ``VM.Operands, ``VM.Effect, ``VM.Answer, ``VM.CheckStack, ``VM.Steps] do
    let some (.inductInfo decl) := env.find? n | throwError "expected inductive {n}"
    for ctor in decl.ctors do requireDeps env ctor [] excluded
  requireDeps env ``verified [``Refines.verify, ``Bonsai.Valid, ``VM.execute_success, ``Authentic]
  requireDeps env ``Bonsai.Valid [``Bonsai.ForsRel, ``Bonsai.LayerRel, ``Bonsai.ChainRel, ``Bonsai.PathRel,
    ``Bonsai.messagePrefix, ``Bonsai.digitsOK, ``Bonsai.digest, ``Bonsai.Hashes.blake2s, ``Bonsai.Hashes.blake2b]
    [``Bonsai.verify, ``Bonsai.reconstruct, ``Adapter.verify]
  requireDeps env ``Bonsai.verify [``Bonsai.reconstruct, ``Bonsai.forsPublic, ``Bonsai.climb, ``Bonsai.chain]

#print VM.Fits
#print VM.Allowed
#print VM.Operands
#print VM.limitedItems
#print VM.numericCount
#print VM.Local
#print VM.Answer
#print VM.CheckStack
#print VM.Effect
#print VM.Steps
#print VM.BodyRun
#check VM.local_preserved
#check VM.execute_body
#check input_execution
#print Refines
#print Authentic
#print Bonsai.Valid
#print Bonsai.verify
#print VM.dispatch
#print Zcash.Runtime.V7PQ.drive
#check every_input
#check every_output
#check OriginalJob.signing
#check Zcash.Experimental.NU8.Authorization.Bound.accounting
#check Execution.cost
#check interval_cost
#check verified
#check hashed
#check check_iff
#check check_refusal
#check VM.parse_framing
#check VM.checks_eq_countP
#check Bonsai.verify_iff
#check Bonsai.signature_fields_exact
#check Bonsai.signature_readback
#check Bonsai.qualifying_chain_cost
#check VM.parse_source
#check VM.parse_pushes_valid
#check VM.parse_commitment
#check VM.replay_iff
#check VM.execute_success
#check retained
#check Authorized.empty
#check pending

end Tests.V7PQDependencies
