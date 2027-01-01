module

import Lean
import Lean.Util.CollectAxioms
import Zcash.Experimental.NU8.Authorization.Shielded.VerifiedInputs
import Zcash.Runtime.WireV7.AuthorizationProbe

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
import all Zcash.Commitments.AuthorizationMerkle.Spec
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
import all Zcash.Experimental.NU8.Authorization.Scope
import all Zcash.Experimental.NU8.Authorization.ScopeProofs
import all Zcash.Experimental.NU8.Authorization.Shielded.Action
import all Zcash.Experimental.NU8.Authorization.Shielded.ActionCheck
import all Zcash.Experimental.NU8.Authorization.Shielded.CompositionProofs
import all Zcash.Experimental.NU8.Authorization.Shielded.Coverage
import all Zcash.Experimental.NU8.Authorization.Shielded.Exec
import all Zcash.Experimental.NU8.Authorization.Shielded.Plan
import all Zcash.Experimental.NU8.Authorization.Shielded.PlanProofs
import all Zcash.Experimental.NU8.Authorization.Shielded.Sapling
import all Zcash.Experimental.NU8.Authorization.Shielded.SaplingCheck
import all Zcash.Experimental.NU8.Authorization.Shielded.Spec
import all Zcash.Experimental.NU8.Authorization.Shielded.Types
import all Zcash.Experimental.NU8.Authorization.Shielded.VerifiedInputs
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
import all Zcash.Pools.Orchard.Statement.Balance
import all Zcash.Pools.Orchard.Statement.Spec
import all Zcash.Pools.Orchard.WireV5.Exec
import all Zcash.Pools.Orchard.WireV5.Proofs
import all Zcash.Pools.Orchard.WireV5.ReaderProofs
import all Zcash.Pools.Orchard.WireV5.SourceBytesProofs
import all Zcash.Pools.Orchard.WireV5.Spec
import all Zcash.Pools.Orchard.WireV5.ValueReadbackProofs
import all Zcash.Pools.Sapling
import all Zcash.Pools.Sapling.HistoricalExec
import all Zcash.Pools.Sapling.Recovery.Types
import all Zcash.Pools.Sapling.Statement.Balance
import all Zcash.Pools.Sapling.Statement.Coordinates
import all Zcash.Pools.Sapling.Statement.Spec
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
import all Zcash.Pools.Transparent.Script.Spec
import all Zcash.Pools.Transparent.Script.VM.Types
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
import all Zcash.Primitives.Historical
import all Zcash.Primitives.Historical.Types
import all Zcash.Primitives.Sha256.Batch.Exec
import all Zcash.Primitives.Sha256.Batch.Spec
import all Zcash.Primitives.Sha256.Spec
import all Zcash.Runtime.FeesProfile
import all Zcash.Runtime.Historical.Protocol
import all Zcash.Runtime.LegacyIdentity.Sha256
import all Zcash.Runtime.NU8Compact
import all Zcash.Runtime.NU8Report
import all Zcash.Runtime.Report
import all Zcash.Runtime.ReportProducer
import all Zcash.Runtime.TypedCoinInput
import all Zcash.Runtime.TypedCoinReport
import all Zcash.Runtime.WireV7.AuthorizationProbe
import all Zcash.Runtime.WireV7.AuthorizationWire
import all Zcash.Runtime.WireV7.DigestObservation
import all Zcash.Runtime.WireV7.Transport
import all Zcash.Transaction.AuthorizationCommitment.V5.Spec
import all Zcash.Transaction.AuthorizationCommitment.V6.Spec
import all Zcash.Transaction.Digest.V5.EffectsExec
import all Zcash.Transaction.Digest.V5.EffectsOrchardProofs
import all Zcash.Transaction.Digest.V5.EffectsProofs
import all Zcash.Transaction.Digest.V5.EffectsSaplingPayloadProofs
import all Zcash.Transaction.Digest.V5.EffectsSpec
import all Zcash.Transaction.Digest.V5.EffectsTransparentProofs
import all Zcash.Transaction.Digest.V5.EffectsUniqueProofs
import all Zcash.Transaction.Digest.V5.Fields
import all Zcash.Transaction.Digest.V5.Staged
import all Zcash.Transaction.Digest.V5.StagedSpec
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
import all Zcash.Transaction.Identity.PreV5.Spec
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
import all Zcash.Transaction.SignatureDigest.V5.Exec
import all Zcash.Transaction.SignatureDigest.V5.Spec
import all Zcash.Transaction.SignatureDigest.V6.Exec
import all Zcash.Transaction.SignatureDigest.V6.Spec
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
import all Zcash.Validation.Historical.ActionAuthorizationSpec
import all Zcash.Validation.Historical.AdmissionSpec
import all Zcash.Validation.Historical.BlockProjectionSpec
import all Zcash.Validation.Historical.CompletionSpec
import all Zcash.Validation.Historical.Exec
import all Zcash.Validation.Historical.LegacyProjectionSpec
import all Zcash.Validation.Historical.MixedBlockProjectionSpec
import all Zcash.Validation.Historical.NativeSpec
import all Zcash.Validation.Historical.OrchardEffects
import all Zcash.Validation.Historical.PoolEffectsProofs
import all Zcash.Validation.Historical.PoolEffectsSpec
import all Zcash.Validation.Historical.Proofs
import all Zcash.Validation.Historical.SaplingAuthorizationExec
import all Zcash.Validation.Historical.SaplingAuthorizationSpec
import all Zcash.Validation.Historical.SaplingBalanceSpec
import all Zcash.Validation.Historical.SaplingPlanSpec
import all Zcash.Validation.Historical.Spec
import all Zcash.Validation.Historical.StateInvariant
import all Zcash.Validation.Historical.StateInvariantSpec
import all Zcash.Validation.Historical.SupportedBlockProjectionSpec
import all Zcash.Validation.Historical.SupportedProjectionSpec
import all Zcash.Validation.Historical.Types
import all Zcash.Validation.Historical.V5ComputedProjectionSpec
import all Zcash.Validation.Historical.V5PrefixSpec
import all Zcash.Validation.Historical.V5ProjectionExec
import all Zcash.Validation.Historical.V5ProjectionProofs
import all Zcash.Validation.Historical.V5ProjectionSpec
import all Zcash.Validation.Historical.V5SignatureDigestSpec
import all Zcash.Validation.Historical.V6ComputedProjectionSpec
import all Zcash.Validation.Historical.V6PrefixSpec
import all Zcash.Validation.Historical.V6PreparedContextSpec
import all Zcash.Validation.Historical.V6ProjectionExec
import all Zcash.Validation.Historical.V6ProjectionProofs
import all Zcash.Validation.Historical.V6ProjectionSpec
import all Zcash.Validation.Historical.V6SignatureDigestSpec
-- END generated private audit imports

namespace Tests.V7AuthorizationDependencies
open Lean Elab Command
open Zcash.Experimental.NU8.Authorization.Shielded

-- Index encoding only: 65,536 Spends or Actions would violate the separate
-- protocol count bound. These are not purported maximum-size transactions.
#guard Zcash.Transaction.Digest.V7.indexBytes 65535 == some (ByteArray.mk #[255,255])
#guard Zcash.Transaction.Digest.V7.indexBytes 65536 == none
#guard Zcash.Transaction.V7.Shielded.context (some 0) (some 65535) == some (ByteArray.mk #[255,255])
#guard Zcash.Transaction.V7.Shielded.context (some 0) (some 65536) == none
#guard Zcash.Transaction.V7.Shielded.context (some 0) none == some ByteArray.empty
#guard Zcash.Transaction.V7.Shielded.context (some 0) (some 0) == some (ByteArray.mk #[0,0])

private meta def requireDeps (root : Name) (required : List Name) : CommandElabM Unit := do
  let env ← getEnv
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
    logInfo m!"{root} -> {n}"

run_cmd do
  requireDeps ``Zcash.Runtime.WireV7.AuthorizationProbe.run [
    ``Zcash.Runtime.TypedCoinInput.decodeRequest, ``Zcash.Experimental.NU8.Authorization.submit,
    ``Zcash.Experimental.NU8.Coins.submit, ``Zcash.Experimental.NU8.Coins.signCached,
    ``Zcash.Experimental.NU8.Coins.assess, ``prepare, ``allocate, ``finish,
    ``Zcash.Runtime.WireV7.AuthorizationWire.decode, ``Zcash.Runtime.WireV7.AuthorizationWire.request,
    ``checkSapling, ``checkAction, ``actionRowsValid, ``saplingBindingKey, ``SignedSite.signature]
  requireDeps ``prepare_modern [``construct, ``Zcash.Experimental.NU8.Authorization.bound, ``allocate_complete]
  requireDeps ``Planned.sapling [``Planned.coverage, ``checkSapling_sound, ``saplingVerified_of_receipts]
  requireDeps ``Planned.actions [``Planned.coverage, ``checkAction_sound, ``actionVerified_of_receipts]
  for n in [``prepare_iff, ``prepare_modern, ``Planned.message_at, ``Planned.accounting,
      ``Planned.balance, ``finish_iff, ``Planned.sapling, ``Planned.actions,
      ``SaplingVerified.statements, ``SaplingVerified.balance, ``ActionVerified.hiddenBalance] do
    for axiomName in ← collectAxioms n do
      unless [``Classical.choice, ``propext, ``Quot.sound].contains axiomName do
        throwError "{n} depends on {axiomName}"
    logInfo m!"axioms checked: {n}"

end Tests.V7AuthorizationDependencies
