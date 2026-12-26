module

import Lean
import Lean.Util.CollectAxioms
-- The private stableRoots traversal below loads the full umbrella directly.
-- Keep the digest declaration environment independent of concrete Pallas.
import Zcash.Spec
import Zcash.Exec
import Zcash.Proofs
import Zcash.Transaction.Supported.Spec
import Zcash.Transaction.Supported.Exec
import Zcash.Validation.Historical.MixedBlockProjectionExec
import Zcash.Transaction.Digest.V7.Proofs
import Zcash.Transaction.Digest.V7.ReconstructionProofs
import Zcash.Runtime.WireV7.DigestProbe

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Tests.PrivateHistory
import all Zcash.Accounting.Exec
import all Zcash.Accounting.Historical.PublicReserve
import all Zcash.Accounting.Offline
import all Zcash.Accounting.OfflineExec
import all Zcash.Accounting.OfflineProofs
import all Zcash.Accounting.PoolEffects.Spec
import all Zcash.Accounting.Proofs
import all Zcash.Accounting.Seeded
import all Zcash.Accounting.Spec
import all Zcash.Block.Framing.ValueProofs
import all Zcash.Block.Legacy.LocalityProofs
import all Zcash.Block.Legacy.ValueProofs
import all Zcash.Block.Supported.Identity.BatchProofs
import all Zcash.Block.Supported.Identity.Batches
import all Zcash.Block.Supported.ValueProofs
import all Zcash.Block.V1.LocalityProofs
import all Zcash.Block.V1.ValueProofs
import all Zcash.Chain.Historical.ActionCompositionProofs
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Chain.Historical.BranchHistoryProofs
import all Zcash.Chain.Historical.BranchJournal
import all Zcash.Chain.Historical.BranchLedgerProofs
import all Zcash.Chain.Historical.BranchProofs
import all Zcash.Chain.Historical.BranchSourceProofs
import all Zcash.Chain.Historical.BranchSpec
import all Zcash.Chain.Historical.ConcreteRecoveryProofs
import all Zcash.Chain.Historical.CutProofs
import all Zcash.Chain.Historical.Domain
import all Zcash.Chain.Historical.IronwoodRecoveryProofs
import all Zcash.Chain.Historical.LedgerProofs
import all Zcash.Chain.Historical.Lifecycle
import all Zcash.Chain.Historical.Lifecycle.Action
import all Zcash.Chain.Historical.Lifecycle.Identity
import all Zcash.Chain.Historical.Lifecycle.Origin
import all Zcash.Chain.Historical.Lifecycle.Path
import all Zcash.Chain.Historical.Lifecycle.Structural
import all Zcash.Chain.Historical.NoteTreeActionProofs
import all Zcash.Chain.Historical.NoteTreeProofs
import all Zcash.Chain.Historical.NoteTreeSpec
import all Zcash.Chain.Historical.PoolCompositionProofs
import all Zcash.Chain.Historical.PoolLedgerSpec
import all Zcash.Chain.Historical.PreferenceExec
import all Zcash.Chain.Historical.PreferenceProofs
import all Zcash.Chain.Historical.PreferenceSpec
import all Zcash.Chain.Historical.PublicReserve
import all Zcash.Chain.Historical.RegistryProofs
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
import all Zcash.Chain.Historical.ScriptExecutionProofs
import all Zcash.Chain.Historical.SeedBranchProofs
import all Zcash.Chain.Historical.SeedCheckpointSpec
import all Zcash.Chain.Historical.SeedExec
import all Zcash.Chain.Historical.SeedIssuanceSpec
import all Zcash.Chain.Historical.SeedProofs
import all Zcash.Chain.Historical.SeedSpec
import all Zcash.Chain.Historical.SeedTraceProofs
import all Zcash.Chain.Historical.SelectionExec
import all Zcash.Chain.Historical.SelectionProofs
import all Zcash.Chain.Historical.SelectionSpec
import all Zcash.Chain.Historical.ShieldedCheckedTreeProofs
import all Zcash.Chain.Historical.ShieldedHistoryProofs
import all Zcash.Chain.Historical.ShieldedHistorySpec
import all Zcash.Chain.Historical.ShieldedMixedProofs
import all Zcash.Chain.Historical.SigopsProofs
import all Zcash.Chain.Historical.SigopsSpec
import all Zcash.Chain.Historical.Witness.Exec
import all Zcash.Chain.Historical.Witness.IntervalExec
import all Zcash.Chain.Historical.Witness.IntervalProofs
import all Zcash.Chain.Historical.Witness.IntervalSpec
import all Zcash.Chain.Historical.Witness.ObserverExec
import all Zcash.Chain.Historical.Witness.ObserverProofs
import all Zcash.Chain.Historical.Witness.ObserverSpec
import all Zcash.Chain.Historical.Witness.PathProofs
import all Zcash.Chain.Historical.Witness.Proofs
import all Zcash.Chain.Historical.Witness.Retained
import all Zcash.Chain.Historical.Witness.Spec
import all Zcash.Chain.Historical.WorkProofs
import all Zcash.Chain.Historical.WorkSpec
import all Zcash.Chain.Retained
import all Zcash.Chain.Seeded.Exec
import all Zcash.Chain.Seeded.Spec
import all Zcash.Exec
import all Zcash.Header.Offline.Exec
import all Zcash.Header.Offline.Proofs
import all Zcash.Header.Offline.Spec
import all Zcash.Header.Wire.Proofs
import all Zcash.Network.NU8
import all Zcash.Network.Offline
import all Zcash.Pools.Actions
import all Zcash.Pools.Ironwood
import all Zcash.Pools.Offline.Exec
import all Zcash.Pools.Offline.Proofs
import all Zcash.Pools.Offline.Spec
import all Zcash.Pools.Orchard.NoteTree.Witness.Exec
import all Zcash.Pools.Orchard.NoteTree.Witness.Proofs
import all Zcash.Pools.Orchard.NoteTree.Witness.Spec
import all Zcash.Pools.Orchard.Recovery.Concrete
import all Zcash.Pools.Orchard.Recovery.ConcreteProofs
import all Zcash.Pools.Orchard.Recovery.Proofs
import all Zcash.Pools.Orchard.Recovery.ReplayProofs
import all Zcash.Pools.Orchard.Spec
import all Zcash.Pools.Sapling.NoteTree.CodecGeometryProofs
import all Zcash.Pools.Sapling.NoteTree.CodecProofs
import all Zcash.Pools.Sapling.NoteTree.Compression
import all Zcash.Pools.Sapling.NoteTree.CompressionProofs
import all Zcash.Pools.Sapling.Recovery.Concrete
import all Zcash.Pools.Sapling.Recovery.ConcreteProofs
import all Zcash.Pools.Sapling.Recovery.Proofs
import all Zcash.Pools.Sapling.Recovery.ReplayProofs
import all Zcash.Pools.Sapling.Statement.Balance
import all Zcash.Pools.Sapling.Statement.Proofs
import all Zcash.Pools.Transparent.Exec
import all Zcash.Pools.Transparent.Offline.Exec
import all Zcash.Pools.Transparent.Offline.Proofs
import all Zcash.Pools.Transparent.Offline.Spec
import all Zcash.Pools.Transparent.Proofs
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
import all Zcash.Pools.Transparent.Spec
import all Zcash.Pools.Transparent.Types
import all Zcash.Primitives.Blake2b.CompressionProofs
import all Zcash.Primitives.Blake2b.Proofs
import all Zcash.Primitives.Blake2b256.Compression.Proofs
import all Zcash.Primitives.Blake2b256.Proofs
import all Zcash.Primitives.Blake2b512.Exec
import all Zcash.Primitives.Blake2b512.Model
import all Zcash.Primitives.Blake2b512.Proofs
import all Zcash.Primitives.Blake2b512.Spec
import all Zcash.Primitives.Blake2s256.Compression.Constants
import all Zcash.Primitives.Blake2s256.Compression.Exec
import all Zcash.Primitives.Blake2s256.Compression.Proofs
import all Zcash.Primitives.Blake2s256.Compression.Spec
import all Zcash.Primitives.Blake2s256.Exec
import all Zcash.Primitives.Blake2s256.Model
import all Zcash.Primitives.Blake2s256.Proofs
import all Zcash.Primitives.Blake2s256.Spec
import all Zcash.Primitives.Offline.Contracts
import all Zcash.Primitives.Offline.Types
import all Zcash.Primitives.Pallas.GroupHash.Spec
import all Zcash.Primitives.RedPallas.Spec
import all Zcash.Primitives.Sha256.Batch.Concrete
import all Zcash.Primitives.Sha256.Batch.Local
import all Zcash.Primitives.Sha256.Exec
import all Zcash.Primitives.Sha256.Fips.Bridge
import all Zcash.Primitives.Sha256.Fips.Fast
import all Zcash.Primitives.Sha256.Fips.Impl
import all Zcash.Primitives.Sha256.Fips.Lengths
import all Zcash.Primitives.Sha256.Fips.Spec
import all Zcash.Primitives.Sha256.Fips.Vec
import all Zcash.Primitives.Sha256.Model
import all Zcash.Primitives.Sha256.Proofs
import all Zcash.Primitives.Transparent
import all Zcash.Proofs
import all Zcash.Runtime.WireV7.DigestObservation
import all Zcash.Runtime.WireV7.DigestProbe
import all Zcash.Runtime.WireV7.Transport
import all Zcash.Spec
import all Zcash.Transaction.ContextExec
import all Zcash.Transaction.ContextProofs
import all Zcash.Transaction.ContextSpec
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
import all Zcash.Transaction.EffectiveV2.LayoutProofs
import all Zcash.Transaction.Exec
import all Zcash.Transaction.Identity.PreV5.Concrete
import all Zcash.Transaction.Proofs
import all Zcash.Transaction.SignatureDigest.V3.IndexedOriginalProofs
import all Zcash.Transaction.SignatureDigest.V3.Noninterference
import all Zcash.Transaction.SignatureDigest.V3.Sizes
import all Zcash.Transaction.SignatureDigest.V4.NoninterferenceProofs
import all Zcash.Transaction.SignatureDigest.V4.Sizes
import all Zcash.Transaction.SignatureDigest.V5.NoninterferenceProofs
import all Zcash.Transaction.Spec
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
import all Zcash.Upgrades.Offline
import all Zcash.Upgrades.Seeded
import all Zcash.Validation.Historical.ActionAuthorizationExec
import all Zcash.Validation.Historical.ActionAuthorizationOwnership
import all Zcash.Validation.Historical.ActionAuthorizationProofs
import all Zcash.Validation.Historical.ConcreteBlakeExec
import all Zcash.Validation.Historical.ConcreteBlakeProofs
import all Zcash.Validation.Historical.ConcreteRecovery
import all Zcash.Validation.Historical.ConcreteRecoveryProofs
import all Zcash.Validation.Historical.ConcreteShaExec
import all Zcash.Validation.Historical.ConcreteShaProofs
import all Zcash.Validation.Historical.IronwoodRecoveryOwnership
import all Zcash.Validation.Historical.IronwoodRecoveryProofs
import all Zcash.Validation.Historical.NoteTreeCompleteness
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
import all Zcash.Validation.Historical.SaplingTreeCompleteness
import all Zcash.Validation.Historical.SaplingTreeOccurrenceProofs
import all Zcash.Validation.Historical.SaplingTreePreparationProofs
import all Zcash.Validation.Historical.SaplingTreeValidationProofs
import all Zcash.Validation.Historical.ScriptExecutionProofs
import all Zcash.Validation.Historical.ScriptShaExec
import all Zcash.Validation.Historical.ScriptShaProofs
import all Zcash.Validation.Historical.ShieldedEvents
import all Zcash.Validation.Historical.ShieldedInventory
import all Zcash.Validation.Historical.SigopsProofs
import all Zcash.Validation.Historical.SigopsWireProofs
import all Zcash.Validation.Historical.TreeRoundBounds
import all Zcash.Validation.Historical.UtxoSigningProofs
import all Zcash.Validation.Historical.V1BlockProjectionExec
import all Zcash.Validation.Historical.V1BlockProjectionProofs
import all Zcash.Validation.Historical.V1BlockProjectionSpec
import all Zcash.Validation.Historical.V1ProjectionExec
import all Zcash.Validation.Historical.V1ProjectionProofs
import all Zcash.Validation.Historical.V1ProjectionSpec
import all Zcash.Validation.Historical.V3SignatureDigestExec
import all Zcash.Validation.Historical.V3SignatureDigestProofs
import all Zcash.Validation.Historical.V3SignatureDigestSpec
import all Zcash.Validation.Historical.V4SignatureDigestExec
import all Zcash.Validation.Historical.V4SignatureDigestProofs
import all Zcash.Validation.Historical.V4SignatureDigestSpec
import all Zcash.Validation.Historical.V5PrefixExec
import all Zcash.Validation.Historical.V5PrefixProofs
import all Zcash.Validation.Historical.V5PreparedContextProofs
import all Zcash.Validation.Historical.V5PreparedEndpointProofs
import all Zcash.Validation.Historical.V5PreparedOriginProofs
import all Zcash.Validation.Historical.V5SignatureDigestExec
import all Zcash.Validation.Historical.V5SignatureDigestProofs
import all Zcash.Validation.Historical.V6PrefixExec
import all Zcash.Validation.Historical.V6PrefixProofs
import all Zcash.Validation.Historical.V6PreparedContextExec
import all Zcash.Validation.Historical.V6PreparedContextProofs
import all Zcash.Validation.Historical.V6PreparedSigningStaged
import all Zcash.Validation.Historical.V6PreparedSigningStagedProofs
import all Zcash.Validation.Historical.V6SignatureDigestExec
import all Zcash.Validation.Historical.V6SignatureDigestProofs
import all Zcash.Validation.Offline.Contracts
import all Zcash.Validation.Offline.Exec
import all Zcash.Validation.Offline.Finalize
import all Zcash.Validation.Offline.Proofs
import all Zcash.Validation.Offline.Spec
import all Zcash.Validation.Offline.Types
import all Zcash.Validation.Seeded.Exec
import all Zcash.Validation.Seeded.Proofs
import all Zcash.Validation.Seeded.Spec
-- END generated private audit imports

/-! This is an opt-in audit, not part of the stable Tests facade.  The import
closure and the kernel declaration closure are different checks: importing a
module is not evidence that a theorem actually uses its results. -/
namespace Tests.V7DigestDependencies
open Lean Elab Command

private meta def closure (env : Environment) (root : Name) : NameSet := Id.run do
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
  return seen

private meta def home? (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx]?

private meta def stableRoots : List Name := [
  `Zcash, `Zcash.Spec, `Zcash.Exec, `Zcash.Proofs,
  `Zcash.Transaction.Supported.Spec, `Zcash.Transaction.Supported.Exec,
  `Zcash.Validation.Historical.MixedBlockProjectionExec]

private meta def forbiddenStable : List Name := [
  `Zcash.Transaction.V7, `Zcash.Transaction.Digest.V7,
  `Zcash.Experimental, `Zcash.Runtime]

private meta def proofRoots : List Name := [
  `Zcash.Transaction.Digest.V7.construct_iff,
  `Zcash.Transaction.Digest.V7.concrete_iff,
  `Zcash.Transaction.Digest.V7.Ready.constructs,
  `Zcash.Transaction.Digest.V7.Computation.epoch,
  `Zcash.Transaction.Digest.V7.Computation.all_sites,
  `Zcash.Transaction.Digest.V7.Computation.resolved,
  `Zcash.Transaction.Digest.V7.Computation.authorization_change,
  `Zcash.Transaction.Digest.V7.CoinsMatch.changed_message,
  `Zcash.Transaction.Digest.V7.Meaning.request_injective,
  `Zcash.Transaction.Digest.V7.decode_iff,
  `Zcash.Transaction.Digest.V7.select_iff,
  `Zcash.Transaction.Digest.V7.select_all_inventory,
  `Zcash.Transaction.Digest.V7.transparent_inventory_source,
  `Zcash.Transaction.Digest.V7.sapling_inventory_source,
  `Zcash.Transaction.Digest.V7.protocol_inventory_source,
  `Zcash.Transaction.Digest.V7.Source.reconstruct,
  `Zcash.Transaction.Digest.V7.Source.effect_keys,
  `Zcash.Transaction.Digest.V7.Source.auth_keys,
  `Zcash.Transaction.Digest.V7.Staged.checked_association,
  `Zcash.Transaction.Digest.V7.Staged.checked_success_direct,
  `Zcash.Transaction.Digest.V7.runPlan_success_sound,
  `Zcash.Transaction.Digest.V7.construct_checked_sound,
  `Zcash.Transaction.Digest.V7.context_iff,
  `Zcash.Transaction.Digest.V7.runPlan_truthful,
  `Zcash.Transaction.Digest.V7.concretePlan_model,
  `Zcash.Primitives.Blake2b256.hash_eq_model]

private meta def executionRoots : List Name := [
  `Zcash.Runtime.WireV7.DigestProbe.run,
  `Zcash.Transaction.Digest.V7.construct,
  `Zcash.Transaction.Digest.V7.concrete,
  `Zcash.Transaction.Digest.V7.runPlan,
  `Zcash.Transaction.Digest.V7.Staged.checked,
  `Zcash.Transaction.Digest.V7.concreteExchange,
  `Zcash.Primitives.Blake2b256.Batch.check,
  `Zcash.Primitives.Blake2b256.hash]

private meta def forbiddenAuthority : List Name := [
  `Zcash.Validation, `Zcash.Chain, `Zcash.Network, `Zcash.Upgrades,
  `Zcash.Experimental.NU8.Fees]

private meta def forbiddenSpecModules : List Name := [
  `Zcash.Transaction.Digest.V7.Build, `Zcash.Transaction.Digest.V7.Staged,
  `Zcash.Transaction.Digest.V7.Exec, `Zcash.Primitives.Blake2b256.Exec,
  `Zcash.Primitives.Blake2b256.Batch.Exec]

private meta def requireClosure (env : Environment) (root : Name) (required : List Name) : CommandElabM Unit := do
  unless (env.find? root).isSome do throwError "missing audit root {root}"
  let seen := closure env root
  for n in required do
    unless (env.find? n).isSome do throwError "missing required dependency {n}"
    unless seen.contains n do throwError "{root} omits dependency {n}"

private meta def auditAxioms (root : Name) : CommandElabM Unit := do
  for n in ← collectAxioms root do
    unless [``Classical.choice, ``propext, ``Quot.sound].contains n do
      throwError "{root} has unexpected axiom {n}"

run_cmd do
  let env ← getEnv
  -- Ordinary imports omit private implementation edges in transitive compiler
  -- modules. Read the complete graph, without running any extension initializers.
  let graph ← Lean.importModules (level := .private) (loadExts := false)
    (stableRoots.toArray.map fun module => ({ module, importAll := true } : Import)) {}
  let mut indices : NameMap Nat := {}
  for i in [:graph.header.moduleNames.size] do
    indices := indices.insert graph.header.moduleNames[i]! i
  for root in stableRoots do
    let mut seen : NameSet := {}
    let mut pending := #[root]
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      if forbiddenStable.any (fun ns => ns.isPrefixOf n) then
        throwError "stable module {root} imports protected module {n}"
      let some idx := indices.find? n | throwError "missing imported module {n}"
      let some data := graph.header.moduleData[idx]? | throwError "missing import metadata for {n}"
      for edge in data.imports do pending := pending.push edge.module
    IO.println s!"digest-audit: stable {root}"

  for root in proofRoots do
    requireClosure env root []
    auditAxioms root
    IO.println s!"digest-audit: proof {root}"

  for root in executionRoots do
    requireClosure env root []
    auditAxioms root
    IO.println s!"digest-audit: executable {root}"

  -- These edges bind the public theorem to the source, selection, message
  -- refinement and concrete provider, not merely to similarly named modules.
  let endpoint := `Zcash.Transaction.Digest.V7.construct_iff
  for dep in [`Zcash.Transaction.Digest.V7.decode_iff,
      `Zcash.Transaction.Digest.V7.select_iff,
      `Zcash.Transaction.Digest.V7.Build.plan_fields,
      `Zcash.Transaction.Digest.V7.concretePlan_model] do
    requireClosure env endpoint [dep]
    IO.println s!"digest-audit: dependency {endpoint} -> {dep}"
  let fallible := `Zcash.Transaction.Digest.V7.construct_checked_sound
  for dep in [`Zcash.Transaction.Digest.V7.decode_iff,
      `Zcash.Transaction.Digest.V7.select_iff,
      `Zcash.Transaction.Digest.V7.Build.to_source,
      `Zcash.Transaction.Digest.V7.Meaning.Trees.realize,
      `Zcash.Transaction.Digest.V7.runPlan_success_sound,
      `Zcash.Transaction.Digest.V7.Staged.checked_success_direct,
      `Zcash.Transaction.Digest.V7.Staged.checked_association,
      `Zcash.Primitives.Blake2b256.Batch.check_truthful] do
    requireClosure env fallible [dep]
    IO.println s!"digest-audit: dependency {fallible} -> {dep}"
  let concrete := `Zcash.Transaction.Digest.V7.concrete_iff
  for dep in [`Zcash.Transaction.Digest.V7.construct_iff,
      `Zcash.Primitives.Blake2b256.ideal_hash_truthful,
      `Zcash.Primitives.Blake2b256.hash_eq_model] do
    requireClosure env concrete [dep]
    IO.println s!"digest-audit: dependency {concrete} -> {dep}"
  let construct := `Zcash.Transaction.Digest.V7.construct
  for dep in [`Zcash.Transaction.Digest.V7.decode,
      `Zcash.Transaction.Digest.V7.select,
      `Zcash.Transaction.Digest.V7.contextIndexed,
      `Zcash.Transaction.Digest.V7.Build.plan,
      `Zcash.Transaction.Digest.V7.runPlan,
      `Zcash.Transaction.Digest.V7.Staged.checked,
      `Zcash.Primitives.Blake2b256.Batch.check,
      `Zcash.Transaction.Digest.V7.concreteExchange,
      `Zcash.Primitives.Blake2b256.hash] do
    requireClosure env construct [dep]
    IO.println s!"digest-audit: dependency {construct} -> {dep}"
  let probe := `Zcash.Runtime.WireV7.DigestProbe.run
  requireClosure env probe [construct]
  IO.println s!"digest-audit: dependency {probe} -> {construct}"

  -- Protect the whole semantic module, including helpers and generated
  -- declarations, rather than a hand-picked subset of specification roots.
  let constants := env.toKernelEnv.constants.toList
  let mut specs := 0
  for (n, _) in constants do
    if home? env n == some `Zcash.Transaction.Digest.V7.Spec then
      specs := specs + 1
      for dep in (closure env n).toArray do
        if let some owner := home? env dep then
          if forbiddenSpecModules.contains owner then
            throwError "specification {n} reaches {dep} in {owner}"
  if specs == 0 then throwError "missing V7 specification declarations"
  IO.println "digest-audit: specification independence"

  -- These roots may consume the byte parsers and hash primitives, but must
  -- not acquire deployment, chain, validation or NU8 fee authority.
  for root in [construct, concrete, fallible] do
    for dep in (closure env root).toArray do
      if forbiddenAuthority.any (fun ns => ns.isPrefixOf dep) then
        throwError "{root} crosses authority boundary at {dep}"
    IO.println s!"digest-audit: authority {root}"

end Tests.V7DigestDependencies
