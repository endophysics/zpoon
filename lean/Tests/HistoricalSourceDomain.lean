import Zcash.Chain.Historical.Spec

namespace Tests.HistoricalSourceDomain

open Zcash.Types Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Validation.Historical

-- Only the configured NU6.2 schedule and post-funding monetary coordinates
-- matter here. The full H419 parent and original bytes are checked by replay.
private def configured : Consensus :=
  ⟨⟨0, 0, "", 0, ByteArray.empty, 0, ByteArray.empty⟩,
   ⟨some 2, some 4, some 6, some 8, some 106, some 108,
    some 280, some 296, some 412, some 420⟩,
   ⟨200, 9, 0, 17, 16, 32, 150, 75, false, some 299187⟩,
   ⟨2_100_000_000_000_000, 1_250_000_000, 0, 144, 288, 100, false, #[], 6, #[], #[]⟩,
   ⟨0, none, 0, false, none⟩, some 408⟩

private def coinbase (claimed : Nat) : Transaction :=
  ⟨1, 4, true, 0x892f2085, claimed, 65, 0,
   [⟨⟨Hash32.zero, 0xffffffff⟩, 0xffffffff, bip34Prefix claimed⟩],
   [⟨312_500_000, ⟨#[0x51]⟩⟩], by decide, [], 0, [], [], none, none, none⟩

-- The old selection and the V4/Orchard-independent clauses do not separate
-- these projections from the admitted domain. In particular, the script can
-- claim a supported height without changing the parent's successor.
private theorem transparentSentinelClauses (claimed : Nat) :
    SourceTransactionFormat .unsupportedNu6_3 (coinbase claimed) ∧
    SourceBranchAuthorization .unsupportedNu6_3 (coinbase claimed) ∧
    SourceTransactionContext configured 420 (coinbase claimed) ∧
    SourceBip34 claimed (coinbase claimed) := by
  refine ⟨⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, ⟨rfl, rfl, rfl⟩, fun _ => True.intro, ?_⟩
  refine ⟨_, rfl, Nat.le_refl _, ?_⟩
  simp

example : sourceBlockSubsidy configured 420 = 312_500_000 ∧
    sourceDeferredNetChange configured 420 = 0 := ⟨rfl, rfl⟩

example : eraAt configured 420 = some .unsupportedNu6_3 ∧
    eraAt configured 421 = some .unsupportedNu6_3 := ⟨rfl, rfl⟩

/-- This checks the source domain only. Combined with the selected eras above,
weakening it would admit the sentinel even for the transparent V4 projections
with claims 420, 421, or the misleading 419. -/
theorem configuredCutoffExcluded : ¬ SourceSupportedNext configured 419 .unsupportedNu6_3 ∧
    ¬ SourceSupportedNext configured 420 .unsupportedNu6_3 := by
  dsimp only [SourceSupportedNext, configured]
  decide

example : eraAt configured 419 = some .nu6_2 ∧ SourceSupportedNext configured 418 .nu6_2 := by
  dsimp only [SourceSupportedNext, configured] <;> decide

example : SourceSupportedNext {configured with activations := {configured.activations with nu6_3 := none}}
    420 .nu6_2 := by
  dsimp only [SourceSupportedNext, configured] <;> decide

-- These are supplied projected fields and supplied parent-state projections.
-- They exercise source admission rules only: neither serialized reserved bits
-- nor native proof/recovery validity are represented by these witnesses.
private def continuationInput : TxInput :=
  ⟨⟨1, 0⟩, 0xffffffff, ByteArray.empty⟩

private def continuationOutput : Output :=
  ⟨1, ⟨#[0x51]⟩⟩

private def v5Continuation : Transaction :=
  ⟨2, 5, true, 0x26a7270a, 0, 100, 0,
    [continuationInput], [continuationOutput], by decide, [], 0, [], [],
    some (branchId .nu6_3), some 1, none, none⟩

private def orchardAction (nullifier commitment : Hash32) :
    Zcash.Pools.Orchard.Historical.Action :=
  ⟨nullifier, commitment⟩

private def orchardOne : Zcash.Pools.Orchard.Historical.Bundle :=
  ⟨false, true, 0, 81, [orchardAction 11 101], 4992, false⟩

private def ironwoodTwo : Zcash.Pools.Orchard.Historical.Bundle :=
  ⟨true, false, 0, 81, [orchardAction 11 201, orchardAction 12 202], 7264, true⟩

private def v5OrchardContinuation : Transaction :=
  { v5Continuation with orchard := some orchardOne }

private def v6UnequalBundles : Transaction :=
  { v5Continuation with
    version := 6
    versionGroupId := 0xd884b698
    consensusBranchId := some (branchId .nu6_3)
    orchard := some orchardOne
    ironwood := some ironwoodTwo }

-- V5 remains a valid continuation at H421, but may not use an input-only or
-- output-only projection to bypass the inherited presence rule.
example : SourceTransaction configured .nu6_3 421 900 v5Continuation := by
  simp [SourceTransaction, SourceTransactionContext, SourceTransactionFormat,
    SourceBranchAuthorization, SourceExpiry, SourceSaplingBalance, SourceOrchardBundle,
    SourceIronwoodBundle, SourceTransactionInputs, SourceTransactionOutputs,
    SourceSaplingComponentBounds, SourceMoney, sourceValueOut, sourceShieldedIn, sourceSumMoney,
    sourceCheckedAdd, SourceNullifierDomain, noDuplicates, lockTimeFinal, activeAt,
    SourceOrchardRestriction, Era.hasOrchard, isCoinbase, OutPoint.isNull,
    Zcash.Types.maxBlockBytes, configured, v5Continuation, continuationInput, continuationOutput,
    Zcash.Pools.Orchard.Historical.SourceBundle,
    Zcash.Pools.Orchard.Historical.SourceCanonicalProofLength,
    Zcash.Pools.Orchard.Historical.hasInputs, Zcash.Pools.Orchard.Historical.hasOutputs,
    Zcash.Pools.Orchard.Historical.balance]

example : ¬ SourceTransaction configured .nu6_3 421 900
    { v5Continuation with outputs := [], outputsBounded := by decide } := by
  simp [SourceTransaction, SourceTransactionOutputs, v5Continuation, continuationInput,
    Zcash.Pools.Orchard.Historical.hasOutputs]

example : ¬ SourceTransaction configured .nu6_3 421 900
    { v5Continuation with inputs := [] } := by
  simp [SourceTransaction, SourceTransactionInputs, v5Continuation, continuationOutput,
    Zcash.Pools.Orchard.Historical.hasInputs]

-- The valid V5 Orchard continuation is checked under the post-NU6.3 context.
-- A negative serialized balance is an Orchard inflow and is rejected there.
example : SourceTransaction configured .nu6_3 421 900 v5OrchardContinuation := by
  simp [SourceTransaction, SourceTransactionContext, SourceTransactionFormat,
    SourceBranchAuthorization, SourceExpiry, SourceSaplingBalance, SourceOrchardBundle,
    SourceIronwoodBundle, SourceTransactionInputs, SourceTransactionOutputs,
    SourceSaplingComponentBounds, SourceMoney, sourceValueOut, sourceShieldedIn, sourceSumMoney,
    sourceCheckedAdd, SourceNullifierDomain, noDuplicates, lockTimeFinal, activeAt,
    SourceOrchardRestriction, Era.hasOrchard, isCoinbase, OutPoint.isNull,
    Zcash.Types.maxBlockBytes, configured, v5Continuation, continuationInput, continuationOutput,
    v5OrchardContinuation, orchardOne, Zcash.Pools.Orchard.Historical.SourceBundle,
    Zcash.Pools.Orchard.Historical.SourceCanonicalProofLength,
    Zcash.Pools.Orchard.Historical.SourceProofLength,
    Zcash.Pools.Orchard.Historical.hasInputs, Zcash.Pools.Orchard.Historical.hasOutputs,
    Zcash.Pools.Orchard.Historical.balance]

example : ¬ SourceTransactionContext configured 421
    { v5OrchardContinuation with orchard := some { orchardOne with valueBalance := -1 } } := by
  simp [SourceTransactionContext, activeAt, configured, v5OrchardContinuation, orchardOne,
    Zcash.Pools.Orchard.Historical.SourceCanonicalProofLength,
    Zcash.Pools.Orchard.Historical.SourceProofLength,
    Zcash.Pools.Orchard.Historical.balance]

private def ironwoodCoinbase : Transaction :=
  { coinbase 420 with
    ironwood := some { ironwoodTwo with enableSpends := false, enableOutputs := true } }

-- At activation, the coinbase may carry Ironwood outputs but neither an
-- Orchard bundle nor an Ironwood spend flag.
example : SourceCoinbaseBundles .nu6_3 ironwoodCoinbase := by
  simp [SourceCoinbaseBundles, ironwoodCoinbase, coinbase, ironwoodTwo,
    Zcash.Pools.Orchard.Historical.hasInputs, Era.hasIronwood]

example : ¬ SourceCoinbaseBundles .nu6_3
    { ironwoodCoinbase with orchard := some orchardOne } := by
  simp [SourceCoinbaseBundles, ironwoodCoinbase, coinbase, orchardOne,
    Zcash.Pools.Orchard.Historical.hasInputs, Era.hasIronwood]

example : ¬ SourceCoinbaseBundles .nu6_3
    { ironwoodCoinbase with ironwood := some { ironwoodTwo with enableSpends := true } } := by
  simp [SourceCoinbaseBundles, ironwoodCoinbase, coinbase, ironwoodTwo,
    Zcash.Pools.Orchard.Historical.hasInputs, Era.hasIronwood]

-- The cross-address flag is a pool-specific source projection: it is rejected
-- for Orchard but permitted by the Ironwood bundle rule. Wire reserved bits
-- are deliberately outside this supplied projection.
example : ¬ SourceOrchardBundle configured
    { v5OrchardContinuation with orchard := some { orchardOne with enableCrossAddress := true } } := by
  simp [SourceOrchardBundle, configured, orchardOne, Zcash.Pools.Orchard.Historical.SourceBundle]

example : SourceIronwoodBundle configured v6UnequalBundles := by
  simp [SourceIronwoodBundle, configured, v6UnequalBundles, ironwoodTwo,
    Zcash.Pools.Orchard.Historical.SourceBundle]

example : ¬ SourceIronwoodBundle configured
    { v6UnequalBundles with ironwood := some { ironwoodTwo with
        enableSpends := false, enableOutputs := false } } := by
  simp [SourceIronwoodBundle, configured, ironwoodTwo, Zcash.Pools.Orchard.Historical.SourceBundle]

example : ¬ SourceBranchAuthorization .nu6_3
    { v5Continuation with ironwood := some ironwoodTwo } := by
  simp [SourceBranchAuthorization, v5Continuation]

-- H420 uses the serialised proof length of each pool's own action list.
-- The differing 4992- and 7264-byte fields make a cross-pool count swap
-- observable in the exported source context rule.
example : SourceTransaction configured .nu6_3 420 900 v6UnequalBundles := by
  simp [SourceTransaction, SourceTransactionContext, SourceTransactionFormat,
    SourceBranchAuthorization, SourceExpiry, SourceSaplingBalance, SourceOrchardBundle,
    SourceIronwoodBundle, SourceTransactionInputs, SourceTransactionOutputs,
    SourceSaplingComponentBounds, SourceMoney, sourceValueOut, sourceShieldedIn, sourceSumMoney,
    sourceCheckedAdd, SourceNullifierDomain, noDuplicates, lockTimeFinal, activeAt,
    SourceOrchardRestriction, Era.hasOrchard, isCoinbase, OutPoint.isNull,
    Zcash.Types.maxBlockBytes, configured, v5Continuation, continuationInput, continuationOutput,
    v6UnequalBundles, orchardOne, ironwoodTwo, orchardAction,
    Zcash.Pools.Orchard.Historical.SourceBundle,
    Zcash.Pools.Orchard.Historical.SourceCanonicalProofLength,
    Zcash.Pools.Orchard.Historical.SourceProofLength,
    Zcash.Pools.Orchard.Historical.hasInputs, Zcash.Pools.Orchard.Historical.hasOutputs,
    Zcash.Pools.Orchard.Historical.balance]

example : ¬ SourceTransactionContext configured 420
    { v6UnequalBundles with orchard := some { orchardOne with proofLength := 7264 } } := by
  simp [SourceTransactionContext, activeAt, configured, v6UnequalBundles, orchardOne, ironwoodTwo,
    Zcash.Pools.Orchard.Historical.SourceCanonicalProofLength,
    Zcash.Pools.Orchard.Historical.SourceProofLength,
    Zcash.Pools.Orchard.Historical.balance]

example : ¬ SourceTransactionContext configured 420
    { v6UnequalBundles with ironwood := some { ironwoodTwo with proofLength := 4992 } } := by
  simp [SourceTransactionContext, activeAt, configured, v6UnequalBundles, orchardOne, ironwoodTwo,
    Zcash.Pools.Orchard.Historical.SourceCanonicalProofLength,
    Zcash.Pools.Orchard.Historical.SourceProofLength,
    Zcash.Pools.Orchard.Historical.balance]

example : SourceNullifierDomain .nu6_3 v6UnequalBundles := by
  simp [SourceNullifierDomain, Era.hasOrchard, v5Continuation, v6UnequalBundles, orchardOne,
    ironwoodTwo, orchardAction]

example : ¬ SourceNullifierDomain .nu6_3
    { v6UnequalBundles with orchard := some { orchardOne with
        actions := [orchardAction 11 101, orchardAction 11 102], proofLength := 7264 } } := by
  simp [SourceNullifierDomain, Era.hasOrchard, v5Continuation, v6UnequalBundles, orchardOne,
    ironwoodTwo, orchardAction]

private def configuredProfile : Profile :=
  ⟨"source-domain", "", configured, false⟩

private def sharedAnchor : Hash32 := 77

private def orchardOnlyAnchorState : State :=
  { profile := configuredProfile
    height := 419
    tip := Hash32.zero
    chainWork := 0
    headers := #[]
    utxos := ∅
    sprout := {
      current := ⟨Hash32.zero, ByteArray.empty, 0⟩
      anchors := ∅
      nullifiers := ∅
      valueBalance := 0 }
    sapling := emptyOrchardState
    orchard := { emptyOrchardState with
      active := true
      anchors := (∅ : HashSet).insert sharedAnchor sharedAnchor }
    ironwood := { emptyOrchardState with active := true }
    history := none
    transparentValueBalance := 0
    deferredValueBalance := 0
    «prefix» := ∅ }

private def commonAnchorState : State :=
  { orchardOnlyAnchorState with
    ironwood := { emptyOrchardState with
      active := true
      anchors := (∅ : HashSet).insert sharedAnchor sharedAnchor } }

private def sharedOrchardBundle : Zcash.Pools.Orchard.Historical.Bundle :=
  { orchardOne with anchor := sharedAnchor }

private def sharedIronwoodBundle : Zcash.Pools.Orchard.Historical.Bundle :=
  { ironwoodTwo with anchor := sharedAnchor }

-- These supplied parent states exercise pool-qualified anchor lookup only;
-- they are not history or native proof witnesses.
example : SourceOrchardBundleAnchor orchardOnlyAnchorState (some sharedOrchardBundle) ∧
    ¬ SourceIronwoodBundleAnchor orchardOnlyAnchorState (some sharedIronwoodBundle) := by
  simp [SourceOrchardBundleAnchor, SourceIronwoodBundleAnchor, SourceKnownOrchardBundleAnchor,
    SourceKnownIronwoodBundleAnchor, orchardOnlyAnchorState, sharedOrchardBundle,
    sharedIronwoodBundle, orchardOne, ironwoodTwo, sharedAnchor, emptyOrchardState,
    Zcash.Pools.Orchard.Historical.emptyRoot]

example : SourceOrchardBundleAnchor commonAnchorState (some sharedOrchardBundle) ∧
    SourceIronwoodBundleAnchor commonAnchorState (some sharedIronwoodBundle) := by
  simp [SourceOrchardBundleAnchor, SourceIronwoodBundleAnchor, SourceKnownOrchardBundleAnchor,
    SourceKnownIronwoodBundleAnchor, commonAnchorState, orchardOnlyAnchorState, sharedOrchardBundle,
    sharedIronwoodBundle, orchardOne, ironwoodTwo, sharedAnchor, emptyOrchardState,
    Zcash.Pools.Orchard.Historical.emptyRoot]

end Tests.HistoricalSourceDomain
