module

import Lean
import Lean.Util.CollectAxioms
meta import Zcash.Meta.CompilerLowering
import Zcash.Experimental.NU8.Economics
import Zcash.Runtime.NU8EconomicsProbe
meta import Zcash.Experimental.NU8.Economics.Payouts

-- BEGIN generated private audit imports (tools/module_audits.py)
import all EthLib.Cryptography.Hash.Blake2b
import all EthLib.Cryptography.Hash.Blake2b.Digest
import all EthLib.Cryptography.Hash.Padding
import all EthLib.Cryptography.Hash.Sha512
import all EthLib.Cryptography.Proofs.Hash.Blake2b.Compression
import all EthLib.Cryptography.Proofs.Hash.Blake2b.Digest
import all EthLib.Cryptography.Proofs.Hash.Blake2b.Model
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
import all Zcash.Block.Framing.LocalityProofs
import all Zcash.Block.Framing.Proofs
import all Zcash.Block.Framing.Spec
import all Zcash.Block.Framing.ValueProofs
import all Zcash.Block.Legacy.Exec
import all Zcash.Block.Legacy.Proofs
import all Zcash.Block.Legacy.Spec
import all Zcash.Block.Supported.Exec
import all Zcash.Block.Supported.Identity.Exec
import all Zcash.Block.Supported.Identity.Proofs
import all Zcash.Block.Supported.Identity.Spec
import all Zcash.Block.Supported.LocalityProofs
import all Zcash.Block.Supported.Proofs
import all Zcash.Block.Supported.Spec
import all Zcash.Block.V1.Exec
import all Zcash.Block.V1.Proofs
import all Zcash.Block.V1.Spec
import all Zcash.Chain.Historical
import all Zcash.Chain.Historical.AcceptanceProofs
import all Zcash.Chain.Historical.BranchSpec
import all Zcash.Chain.Historical.Domain
import all Zcash.Chain.Historical.LedgerProofs
import all Zcash.Chain.Historical.PoolLedgerSpec
import all Zcash.Chain.Historical.SeedCheckpointSpec
import all Zcash.Chain.Historical.SeedExec
import all Zcash.Chain.Historical.SeedIssuanceSpec
import all Zcash.Chain.Historical.SeedProofs
import all Zcash.Chain.Historical.SeedSpec
import all Zcash.Chain.Historical.SeedTraceProofs
import all Zcash.Chain.Historical.Spec
import all Zcash.Commitments.AuthorizationMerkle.BatchProofs
import all Zcash.Commitments.AuthorizationMerkle.Batches
import all Zcash.Commitments.AuthorizationMerkle.Exec
import all Zcash.Commitments.AuthorizationMerkle.Proofs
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
import all Zcash.Commitments.HistoryAuthorization.Proofs
import all Zcash.Commitments.HistoryAuthorization.Spec
import all Zcash.Commitments.TransactionMerkle.BatchProofs
import all Zcash.Commitments.TransactionMerkle.Batches
import all Zcash.Commitments.TransactionMerkle.Exec
import all Zcash.Commitments.TransactionMerkle.Proofs
import all Zcash.Commitments.TransactionMerkle.Spec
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
import all Zcash.Experimental.NU8.Acceptance.Contract
import all Zcash.Experimental.NU8.Acceptance.Spec
import all Zcash.Experimental.NU8.Authorization.Legacy
import all Zcash.Experimental.NU8.Authorization.LegacyExec
import all Zcash.Experimental.NU8.Authorization.LegacyProofs
import all Zcash.Experimental.NU8.Authorization.LegacyReplayProofs
import all Zcash.Experimental.NU8.Authorization.LegacySpec
import all Zcash.Experimental.NU8.Authorization.PQ.Bonsai
import all Zcash.Experimental.NU8.Authorization.PQ.Bounded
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
import all Zcash.Experimental.NU8.Block.BatchCommon
import all Zcash.Experimental.NU8.Block.BatchPrimitive
import all Zcash.Experimental.NU8.Block.BatchStaged
import all Zcash.Experimental.NU8.Block.BatchTrees
import all Zcash.Experimental.NU8.Block.Exec
import all Zcash.Experimental.NU8.Block.ProjectionProofs
import all Zcash.Experimental.NU8.Block.Proofs
import all Zcash.Experimental.NU8.Block.Resolver
import all Zcash.Experimental.NU8.Block.ResolverProofs
import all Zcash.Experimental.NU8.Block.ResolverSource
import all Zcash.Experimental.NU8.Block.Spec
import all Zcash.Experimental.NU8.Block.Staged
import all Zcash.Experimental.NU8.Block.StagedProofs
import all Zcash.Experimental.NU8.Block.Types
import all Zcash.Experimental.NU8.Block.WireExec
import all Zcash.Experimental.NU8.Block.WireLocalityProofs
import all Zcash.Experimental.NU8.Block.WireProofs
import all Zcash.Experimental.NU8.Block.WireSpec
import all Zcash.Experimental.NU8.Block.WireValueProofs
import all Zcash.Experimental.NU8.Coins.AccountingProofs
import all Zcash.Experimental.NU8.Coins.CompositionProofs
import all Zcash.Experimental.NU8.Coins.EconomicsExec
import all Zcash.Experimental.NU8.Coins.EconomicsProofs
import all Zcash.Experimental.NU8.Coins.EconomicsSpec
import all Zcash.Experimental.NU8.Coins.Exec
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
import all Zcash.Experimental.NU8.Economics
import all Zcash.Experimental.NU8.Economics.Exec
import all Zcash.Experimental.NU8.Economics.History
import all Zcash.Experimental.NU8.Economics.Payouts
import all Zcash.Experimental.NU8.Economics.PreparationProofs
import all Zcash.Experimental.NU8.Economics.Proofs
import all Zcash.Experimental.NU8.Economics.Recovery
import all Zcash.Experimental.NU8.Economics.RecoveryProofs
import all Zcash.Experimental.NU8.Economics.Schedule
import all Zcash.Experimental.NU8.Economics.ScheduleProofs
import all Zcash.Experimental.NU8.Economics.Spec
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
import all Zcash.Experimental.NU8.Policy.AdmissionExec
import all Zcash.Experimental.NU8.Policy.AdmissionProofs
import all Zcash.Experimental.NU8.Policy.AdmissionSpec
import all Zcash.Experimental.NU8.Policy.Exec
import all Zcash.Experimental.NU8.Policy.LimitsExec
import all Zcash.Experimental.NU8.Policy.LimitsProofs
import all Zcash.Experimental.NU8.Policy.LimitsSpec
import all Zcash.Experimental.NU8.Policy.Preflight
import all Zcash.Experimental.NU8.Policy.PreflightProofs
import all Zcash.Experimental.NU8.Policy.Proofs
import all Zcash.Experimental.NU8.Policy.SelectionExec
import all Zcash.Experimental.NU8.Policy.SelectionProofs
import all Zcash.Experimental.NU8.Policy.SelectionSpec
import all Zcash.Experimental.NU8.Policy.SigopsExec
import all Zcash.Experimental.NU8.Policy.SigopsProofs
import all Zcash.Experimental.NU8.Policy.SigopsSpec
import all Zcash.Experimental.NU8.Policy.Spec
import all Zcash.Experimental.NU8.Policy.StructuralProofs
import all Zcash.Experimental.NU8.Policy.Types
import all Zcash.Experimental.NU8.ShieldedState.EventSpec
import all Zcash.Experimental.NU8.ShieldedState.Spec
import all Zcash.Experimental.NU8.ShieldedState.Types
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
import all Zcash.Header.Wire.LocalityProofs
import all Zcash.Header.Wire.Proofs
import all Zcash.Header.Wire.RefinementProofs
import all Zcash.Header.Wire.Spec
import all Zcash.Network.Historical
import all Zcash.Network.NU8
import all Zcash.Network.Public
import all Zcash.Pools.Orchard.Historical
import all Zcash.Pools.Orchard.NoteTree.Codec
import all Zcash.Pools.Orchard.NoteTree.CodecSpec
import all Zcash.Pools.Orchard.NoteTree.Exec
import all Zcash.Pools.Orchard.NoteTree.Spec
import all Zcash.Pools.Orchard.Recovery.Concrete
import all Zcash.Pools.Orchard.Recovery.Exec
import all Zcash.Pools.Orchard.Recovery.Proofs
import all Zcash.Pools.Orchard.Recovery.Replay
import all Zcash.Pools.Orchard.Recovery.ReplayProofs
import all Zcash.Pools.Orchard.Recovery.Spec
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
import all Zcash.Pools.Sapling.NoteTree.Codec
import all Zcash.Pools.Sapling.NoteTree.CodecSpec
import all Zcash.Pools.Sapling.NoteTree.Spec
import all Zcash.Pools.Sapling.Recovery.Exec
import all Zcash.Pools.Sapling.Recovery.Replay
import all Zcash.Pools.Sapling.Recovery.Spec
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
import all Zcash.Pools.Sprout.Wire.SourceBytesProofs
import all Zcash.Pools.Sprout.Wire.Spec
import all Zcash.Pools.Sprout.Wire.ValueReadbackProofs
import all Zcash.Pools.Transparent.Historical
import all Zcash.Pools.Transparent.Historical.Exec
import all Zcash.Pools.Transparent.Script.Exec
import all Zcash.Pools.Transparent.Script.Proofs
import all Zcash.Pools.Transparent.Script.Spec
import all Zcash.Pools.Transparent.Script.VM.CoreProofs
import all Zcash.Pools.Transparent.Script.VM.CryptoProofs
import all Zcash.Pools.Transparent.Script.VM.EndProofs
import all Zcash.Pools.Transparent.Script.VM.Exec
import all Zcash.Pools.Transparent.Script.VM.IfProofs
import all Zcash.Pools.Transparent.Script.VM.Local
import all Zcash.Pools.Transparent.Script.VM.LocalProofs
import all Zcash.Pools.Transparent.Script.VM.Meaning
import all Zcash.Pools.Transparent.Script.VM.PlainProofs
import all Zcash.Pools.Transparent.Script.VM.Plan
import all Zcash.Pools.Transparent.Script.VM.Proofs
import all Zcash.Pools.Transparent.Script.VM.PushProofs
import all Zcash.Pools.Transparent.Script.VM.Replay
import all Zcash.Pools.Transparent.Script.VM.SigningExec
import all Zcash.Pools.Transparent.Script.VM.SigningProofs
import all Zcash.Pools.Transparent.Script.VM.SigningSpec
import all Zcash.Pools.Transparent.Script.VM.SkipProofs
import all Zcash.Pools.Transparent.Script.VM.Spec
import all Zcash.Pools.Transparent.Script.VM.TimeProofs
import all Zcash.Pools.Transparent.Script.VM.Types
import all Zcash.Pools.Transparent.Script.VM.Values
import all Zcash.Primitives.Blake2b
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
import all Zcash.Primitives.Blake2b512.Model
import all Zcash.Primitives.Blake2b512.Proofs
import all Zcash.Primitives.Blake2b512.Spec
import all Zcash.Primitives.Historical
import all Zcash.Primitives.Historical.Types
import all Zcash.Primitives.Sha256.Batch.Exec
import all Zcash.Primitives.Sha256.Batch.Proofs
import all Zcash.Primitives.Sha256.Batch.Spec
import all Zcash.Primitives.Sha256.Spec
import all Zcash.Runtime.FeesProfile
import all Zcash.Runtime.Historical.Frames
import all Zcash.Runtime.Historical.Protocol
import all Zcash.Runtime.LegacyIdentity.Sha256
import all Zcash.Runtime.NU8EconomicsProbe
import all Zcash.Runtime.NU8Recovery
import all Zcash.Runtime.TypedCoinInput
import all Zcash.Runtime.WireV7.DigestObservation
import all Zcash.Runtime.WireV7.Transport
import all Zcash.Transaction.AuthorizationCommitment.V5.Exec
import all Zcash.Transaction.AuthorizationCommitment.V5.Proofs
import all Zcash.Transaction.AuthorizationCommitment.V5.Spec
import all Zcash.Transaction.AuthorizationCommitment.V6.Exec
import all Zcash.Transaction.AuthorizationCommitment.V6.Proofs
import all Zcash.Transaction.AuthorizationCommitment.V6.Spec
import all Zcash.Transaction.Digest.V5.EffectsExec
import all Zcash.Transaction.Digest.V5.EffectsOrchardProofs
import all Zcash.Transaction.Digest.V5.EffectsProofs
import all Zcash.Transaction.Digest.V5.EffectsSaplingPayloadProofs
import all Zcash.Transaction.Digest.V5.EffectsSpec
import all Zcash.Transaction.Digest.V5.EffectsTransparentProofs
import all Zcash.Transaction.Digest.V5.EffectsUniqueProofs
import all Zcash.Transaction.Digest.V5.Fields
import all Zcash.Transaction.Digest.V5.FieldsReconstruction
import all Zcash.Transaction.Digest.V5.Staged
import all Zcash.Transaction.Digest.V5.StagedProofs
import all Zcash.Transaction.Digest.V5.StagedSpec
import all Zcash.Transaction.Digest.V5.Tree
import all Zcash.Transaction.Digest.V6.AuthorizationProperties
import all Zcash.Transaction.Digest.V6.EffectProperties
import all Zcash.Transaction.Digest.V6.Exec
import all Zcash.Transaction.Digest.V6.Fields
import all Zcash.Transaction.Digest.V6.FieldsReconstruction
import all Zcash.Transaction.Digest.V6.Proofs
import all Zcash.Transaction.Digest.V6.Properties
import all Zcash.Transaction.Digest.V6.Spec
import all Zcash.Transaction.Digest.V6.Staged
import all Zcash.Transaction.Digest.V6.StagedProofs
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
import all Zcash.Transaction.EffectiveV2.SourceBytesProofs
import all Zcash.Transaction.EffectiveV2.Spec
import all Zcash.Transaction.EffectiveV2.ValueReadbackProofs
import all Zcash.Transaction.Envelope.Exec
import all Zcash.Transaction.Envelope.Proofs
import all Zcash.Transaction.Envelope.Spec
import all Zcash.Transaction.Historical
import all Zcash.Transaction.Identity.PreV5.Exec
import all Zcash.Transaction.Identity.PreV5.Proofs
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
import all Zcash.Transaction.Legacy.ValueReadbackProofs
import all Zcash.Transaction.SignatureDigest.Context
import all Zcash.Transaction.SignatureDigest.ScriptZipExec
import all Zcash.Transaction.SignatureDigest.ScriptZipSpec
import all Zcash.Transaction.SignatureDigest.Sprout.Context
import all Zcash.Transaction.SignatureDigest.Sprout.Exec
import all Zcash.Transaction.SignatureDigest.Sprout.Spec
import all Zcash.Transaction.SignatureDigest.Staged
import all Zcash.Transaction.SignatureDigest.V3.Context
import all Zcash.Transaction.SignatureDigest.V3.Exec
import all Zcash.Transaction.SignatureDigest.V3.FinalProofs
import all Zcash.Transaction.SignatureDigest.V3.Spec
import all Zcash.Transaction.SignatureDigest.V4.Context
import all Zcash.Transaction.SignatureDigest.V4.Exec
import all Zcash.Transaction.SignatureDigest.V4.Spec
import all Zcash.Transaction.SignatureDigest.V5.Exec
import all Zcash.Transaction.SignatureDigest.V5.Proofs
import all Zcash.Transaction.SignatureDigest.V5.Spec
import all Zcash.Transaction.SignatureDigest.V6.Exec
import all Zcash.Transaction.SignatureDigest.V6.NoninterferenceProofs
import all Zcash.Transaction.SignatureDigest.V6.Proofs
import all Zcash.Transaction.SignatureDigest.V6.Spec
import all Zcash.Transaction.Supported.Exec
import all Zcash.Transaction.Supported.LocalityProofs
import all Zcash.Transaction.Supported.Proofs
import all Zcash.Transaction.Supported.Spec
import all Zcash.Transaction.Supported.ValueReadbackProofs
import all Zcash.Transaction.Transparent.Wire.Exec
import all Zcash.Transaction.Transparent.Wire.LocalityProofs
import all Zcash.Transaction.Transparent.Wire.Proofs
import all Zcash.Transaction.Transparent.Wire.SourceBytesProofs
import all Zcash.Transaction.Transparent.Wire.Spec
import all Zcash.Transaction.Transparent.Wire.ValueReadbackProofs
import all Zcash.Transaction.V1.Exec
import all Zcash.Transaction.V1.LocalityProofs
import all Zcash.Transaction.V1.Proofs
import all Zcash.Transaction.V1.SourceBytesProofs
import all Zcash.Transaction.V1.Spec
import all Zcash.Transaction.V1.ValueReadbackProofs
import all Zcash.Transaction.V3.Exec
import all Zcash.Transaction.V3.LocalityProofs
import all Zcash.Transaction.V3.Proofs
import all Zcash.Transaction.V3.SourceBytesProofs
import all Zcash.Transaction.V3.Spec
import all Zcash.Transaction.V3.ValueReadbackProofs
import all Zcash.Transaction.V4.Exec
import all Zcash.Transaction.V4.LocalityProofs
import all Zcash.Transaction.V4.Proofs
import all Zcash.Transaction.V4.SourceBytesProofs
import all Zcash.Transaction.V4.Spec
import all Zcash.Transaction.V4.ValueReadbackProofs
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
import all Zcash.Transaction.V7.Envelope.LocalityProofs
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
import all Zcash.Validation.Historical.AdmissionProofs
import all Zcash.Validation.Historical.AdmissionSpec
import all Zcash.Validation.Historical.BlockProjectionProofs
import all Zcash.Validation.Historical.BlockProjectionSpec
import all Zcash.Validation.Historical.CompletionProofs
import all Zcash.Validation.Historical.CompletionSpec
import all Zcash.Validation.Historical.Contracts
import all Zcash.Validation.Historical.Exec
import all Zcash.Validation.Historical.HistoryChainSpec
import all Zcash.Validation.Historical.HistoryExec
import all Zcash.Validation.Historical.HistorySpec
import all Zcash.Validation.Historical.HistoryStaged
import all Zcash.Validation.Historical.Integration
import all Zcash.Validation.Historical.IronwoodRecoveryExec
import all Zcash.Validation.Historical.IronwoodRecoverySpec
import all Zcash.Validation.Historical.LegacyBlockProjectionExec
import all Zcash.Validation.Historical.LegacyBlockProjectionProofs
import all Zcash.Validation.Historical.LegacyBlockProjectionSpec
import all Zcash.Validation.Historical.LegacyProjectionExec
import all Zcash.Validation.Historical.LegacyProjectionProofs
import all Zcash.Validation.Historical.LegacyProjectionSpec
import all Zcash.Validation.Historical.MixedBlockCommitmentsExec
import all Zcash.Validation.Historical.MixedBlockCommitmentsProofs
import all Zcash.Validation.Historical.MixedBlockCommitmentsSpec
import all Zcash.Validation.Historical.MixedBlockCommitmentsStaged
import all Zcash.Validation.Historical.MixedBlockCommitmentsStagedProofs
import all Zcash.Validation.Historical.MixedBlockCommitmentsStagedSpec
import all Zcash.Validation.Historical.MixedBlockProjectionExec
import all Zcash.Validation.Historical.MixedBlockProjectionProofs
import all Zcash.Validation.Historical.MixedBlockProjectionRepresentationProofs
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
import all Zcash.Validation.Historical.OrchardEffects
import all Zcash.Validation.Historical.PoolEffectsProofs
import all Zcash.Validation.Historical.PoolEffectsSpec
import all Zcash.Validation.Historical.PoolStateEffectsSpec
import all Zcash.Validation.Historical.Proofs
import all Zcash.Validation.Historical.SaplingAuthorizationExec
import all Zcash.Validation.Historical.SaplingAuthorizationSpec
import all Zcash.Validation.Historical.SaplingBalanceSpec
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
import all Zcash.Validation.Historical.SigopsExec
import all Zcash.Validation.Historical.SigopsSpec
import all Zcash.Validation.Historical.Spec
import all Zcash.Validation.Historical.StateInvariant
import all Zcash.Validation.Historical.StateInvariantSpec
import all Zcash.Validation.Historical.SupportedBlockProjectionExec
import all Zcash.Validation.Historical.SupportedBlockProjectionProofs
import all Zcash.Validation.Historical.SupportedBlockProjectionSpec
import all Zcash.Validation.Historical.SupportedIdentityExec
import all Zcash.Validation.Historical.SupportedIdentityProofs
import all Zcash.Validation.Historical.SupportedIdentitySpec
import all Zcash.Validation.Historical.SupportedProjectionExec
import all Zcash.Validation.Historical.SupportedProjectionProofs
import all Zcash.Validation.Historical.SupportedProjectionSpec
import all Zcash.Validation.Historical.TreeRounds
import all Zcash.Validation.Historical.Types
import all Zcash.Validation.Historical.V5ComputedProjectionExec
import all Zcash.Validation.Historical.V5ComputedProjectionProofs
import all Zcash.Validation.Historical.V5ComputedProjectionSpec
import all Zcash.Validation.Historical.V5PrefixSpec
import all Zcash.Validation.Historical.V5ProjectionExec
import all Zcash.Validation.Historical.V5ProjectionProofs
import all Zcash.Validation.Historical.V5ProjectionSpec
import all Zcash.Validation.Historical.V5SignatureDigestSpec
import all Zcash.Validation.Historical.V6ComputedProjectionExec
import all Zcash.Validation.Historical.V6ComputedProjectionProofs
import all Zcash.Validation.Historical.V6ComputedProjectionSpec
import all Zcash.Validation.Historical.V6PrefixSpec
import all Zcash.Validation.Historical.V6PreparedContextSpec
import all Zcash.Validation.Historical.V6ProjectionExec
import all Zcash.Validation.Historical.V6ProjectionProofs
import all Zcash.Validation.Historical.V6ProjectionSpec
import all Zcash.Validation.Historical.V6SignatureDigestSpec
-- END generated private audit imports

namespace Tests.NU8EconomicsDependencies
open Lean Elab Command Zcash.Experimental.NU8 Zcash.Experimental.NU8.Economics
open Zcash.Validation.Historical

-- A post-NU6 research group cannot contain two simultaneous direct streams.
-- Exercise the occurrence semantics without pretending to activate such a group.
private meta def multiplicity : Bool :=
  let script := ByteArray.mk #[0x51]
  let a : CoinbaseOutputObligation := .funding ⟨0,⟨.transparent,"first",script⟩,7⟩
  let b : CoinbaseOutputObligation := .funding ⟨1,⟨.transparent,"second",script⟩,7⟩
  let o : Output := ⟨7,script⟩
  let wrong : Output := ⟨7,ByteArray.mk #[0x52]⟩
  consume [o] [a,b] == [b] && consume [wrong,o] [a,b] == [b] &&
    (consume [o,o] [a,b]).isEmpty && (consume [wrong,o,o,o] [a,b]).isEmpty &&
    consume [o,o] [a,.funding ⟨1,⟨.sapling,"shielded",script⟩,7⟩] ==
      [.funding ⟨1,⟨.sapling,"shielded",script⟩,7⟩]

private meta def visit (env : Environment) (root : Name) (runtime : Bool) : CommandElabM NameSet := do
  let mut seen : NameSet := {}
  let mut pending := #[root]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    let some info := env.find? n | throwError "missing private dependency {n} of {root}"
    if Zcash.Meta.unreviewedRuntime env n info then
      throwError "unreviewed project substitution: {n}"
    seen := seen.insert n
    let deps := if runtime then
        match info with
        | .defnInfo d => d.value.getUsedConstants
        | _ => #[]
      else info.getUsedConstantsAsSet.toArray
    for dep in deps do
      if (`Zcash).isPrefixOf ((privateToUserName? dep).getD dep) then pending := pending.push dep
  return seen

set_option maxHeartbeats 6000000 in
run_cmd do
  unless multiplicity do throwError "a distinct payment occurrence was lost or reused"
  logInfo "nu8-economics: payment multiplicity, recipient kind and surplus checked"
  let env ← getEnv
  for root in [``plan_iff,``independent,``Schedule.coherent,``Schedule.period,``Schedule.no_reseed,
      ``Schedule.deposits_exact,``Schedule.activation,``no_extension,``consume_iff,``paid_iff,
      ``checkRecovery_sound,``checkRecovery_complete,``recoveryJob_v6_original,``recoveryJob_v7_original,
      ``recoveryJob_prepared_ready,``prepare_sound,``prepare_complete,``staged_sound,``finish_sound,
      ``complete,``checked,``checked_staged,``assessment_iff,``settlement_iff,``Source.settlement,
      ``Source.original,``Source.ordered,
      ``Source.coinbase,``Source.coordinates,``Source.aggregate,``Source.accounting,``Source.combined,
      ``Source.fdldf,``Source.no_withdrawal,``Source.gap_eq,``History.conservation,``History.supply,
      ``Fees.blockDeltas_iff,``Fees.poolLoop_iff,``Fees.settleBy_iff,``Fees.settle_iff,
      ``Coins.economicSettle_iff,``Coins.assess_iff,``retained,``failed] do
    let axioms ← collectAxioms root
    for n in axioms do
      unless [``Classical.choice,``propext,``Quot.sound].contains n do throwError "unexpected axiom {n} at {root}"
    let some info := env.find? root | throwError "missing {root}"
    logInfo m!"nu8-economics: audited {root}: {info.type}; axioms {axioms}"
  let tests := [
    (``Settlement,[``FundingSchedule,``obligations,``Coins.Assessed,``Payouts,``sourcePayments,``sourceFuture],
      [``plan,``paid,``finish,``prepare,``Coins.assess]),
    (``Transition,[``Schedule,``Coins.Assessed,``Coins.EconomicRows,``Payouts,``RecoverySource,
      ``Block.Source,``Coins.Component],[``plan,``paid,``finish,``prepare,``checkRecovery,``Coins.assess]),
    (``checked_staged,[``Policy.prepare_staged,``plan_iff,``checkRecovery_sound,``finish_iff,
      ``paid_iff,``Coins.submit_iff,``Source.transition],[]),
    (``Source.accounting,[``Coins.public_accounting,``Fees.ReserveSource.subsidy_agreement,
      ``Schedule.no_reseed,``Coins.EconomicReadback],[]),
    (``Source.original,[``Policy.PreparedFrom.original,``Coins.EconomicRows.index],[]),
    (``Source.coordinates,[``Coins.EconomicPoolSteps.sum,``Fees.SignedSteps,``Fees.Installed.sum,
      ``SourceSignedPoolAmounts,``credits,``Schedule.deposits_exact],[]),
    (``History.supply,[``Source.gap_eq,``Source.combined,``Zcash.Chain.Historical.Seed.Certificate.logical_supply],[])]
  for (root,required,forbidden) in tests do
    let seen ← visit env root false
    for n in required do unless seen.contains n do throwError "{root} omits {n}"
    for n in forbidden do if seen.contains n then throwError "{root} depends on {n}"
    logInfo m!"nu8-economics: private closure {root}: {seen.toList.length}; requires {required}; excludes {forbidden}"
  let runtime ← visit env ``Zcash.Runtime.NU8EconomicsProbe.run true
  for n in [``Economics.prepare,``Economics.staged,``plan,``future,``payments,``Policy.prepare,
      ``Authorization.submit,``Coins.assess,``Fees.oldClaim,``Fees.reserve,``Fees.settleBy,
      ``Fees.blockDeltas,``signedPoolAmounts,``Fees.issuedOk,``finish,
      ``recoveryJob,``checkRecovery,``replayLocal,``localAnswer,``Zcash.Primitives.Blake2b256.hash,
      ``Zcash.Runtime.NU8Recovery.collect,``Zcash.Runtime.NU8Recovery.decode,``consumeCoinbaseOutputMatch] do
    unless runtime.contains n do throwError "runtime bypasses {n}"
    logInfo m!"nu8-economics: executed closure contains {n}"
  logInfo m!"nu8-economics: checked {runtime.toList.length} runtime declarations for substitutions"

#print Fees.SignedSteps
#print Fees.Installed
#print Fees.IssuedRange
#print Coins.EconomicSettlement
#print Fees.ReserveSource
#print Fees.blockDeltas
#print Fees.settleBy
#print FundingSchedule
#print Settlement
#print PreparedFrom
#print Schedule
#print Transition
#print Source
#print truthful
#print checkRecovery
#print finish
#print checked_staged
#print Source.accounting
#print History.supply
end Tests.NU8EconomicsDependencies
