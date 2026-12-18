module

import Lean
import Lean.Util.CollectAxioms
import Zcash.Experimental.NU8.Authorization.Shielded.VerifiedInputs
import Zcash.Runtime.WireV7.AuthorizationProbe

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Tests.PrivateHistory
import all Zcash.Accounting.PoolEffects.Spec
import all Zcash.Chain.Historical.Domain
import all Zcash.Chain.Historical.LedgerProofs
import all Zcash.Chain.Historical.PoolCompositionProofs
import all Zcash.Chain.Historical.PoolLedgerSpec
import all Zcash.Chain.Historical.SaplingCompositionProofs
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
import all Zcash.Network.NU8
import all Zcash.Pools.Sapling.Statement.Balance
import all Zcash.Pools.Sapling.Statement.Proofs
import all Zcash.Primitives.Blake2b256.Compression.Constants
import all Zcash.Primitives.Blake2b256.Compression.Exec
import all Zcash.Primitives.Blake2b256.Compression.Proofs
import all Zcash.Primitives.Blake2b256.Compression.Spec
import all Zcash.Primitives.Blake2b256.Exec
import all Zcash.Primitives.Blake2b256.Model
import all Zcash.Primitives.Blake2b256.Proofs
import all Zcash.Runtime.FeesProfile
import all Zcash.Runtime.Historical.Protocol
import all Zcash.Runtime.TypedCoinInput
import all Zcash.Runtime.TypedCoinReport
import all Zcash.Runtime.WireV7.AuthorizationProbe
import all Zcash.Runtime.WireV7.AuthorizationWire
import all Zcash.Runtime.WireV7.DigestObservation
import all Zcash.Runtime.WireV7.Transport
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
import all Zcash.Validation.Historical.ActionAuthorizationOwnership
import all Zcash.Validation.Historical.PoolEffectsProofs
import all Zcash.Validation.Historical.PoolEffectsSpec
import all Zcash.Validation.Historical.PoolReceiptOwnership
import all Zcash.Validation.Historical.PoolStateEffectsProofs
import all Zcash.Validation.Historical.SaplingAuthorizationProofs
import all Zcash.Validation.Historical.SaplingBalanceProofs
import all Zcash.Validation.Historical.SaplingBalanceSpec
import all Zcash.Validation.Historical.SaplingConstructionProofs
import all Zcash.Validation.Historical.SaplingOwnership
import all Zcash.Validation.Historical.V5PreparedContextProofs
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
