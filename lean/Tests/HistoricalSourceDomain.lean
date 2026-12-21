module
import all Zcash.Network.Historical
import all Zcash.Transaction.Historical

public import Zcash.Chain.Historical.Spec
public import Zcash.Runtime.Historical.Protocol
public import Zcash.Validation.Historical.MixedBlockValidationExec
meta import Zcash.Chain.Historical.Spec
meta import Zcash.Runtime.Historical.Protocol
meta import Zcash.Validation.Historical.MixedBlockValidationExec

public section

namespace Tests.HistoricalSourceDomain

open Zcash.Types Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Validation.Historical

-- Only the configured NU6.3/NU7 schedule and post-funding monetary coordinates
-- matter here. The full H419 parent and original bytes are checked by replay.
def configured : Consensus :=
  ⟨⟨0, 0, "", 0, ByteArray.empty, 0, ByteArray.empty⟩,
   ⟨some 2, some 4, some 6, some 8, some 106, some 108,
    some 280, some 296, some 412, some 420, some 480, none⟩,
   ⟨200, 9, 0, 17, 16, 32, 150, 75, false, some 299187⟩,
   ⟨2_100_000_000_000_000, 1_250_000_000, 0, 144, 288, 100, false, #[], 6, #[], #[]⟩,
   ⟨0, none, 0, false, none⟩, some 408, none, none⟩

private def coinbase (claimed : Nat) : Transaction :=
  ⟨1, 4, true, 0x892f2085, claimed, 65, 0,
   [⟨⟨Hash32.zero, 0xffffffff⟩, 0xffffffff, bip34Prefix claimed⟩],
   [⟨312_500_000, ⟨#[0x51]⟩⟩], by decide, [], 0, [], [], none, none, none, none⟩

-- The V4 and bundle-independent clauses do not select an era. In particular,
-- a coinbase claim cannot replace the accepted parent's NU6.3 successor.
private theorem transparentNu63Clauses (claimed : Nat) :
    SourceTransactionFormat .nu6_3 (coinbase claimed) ∧
    SourceBranchAuthorization .nu6_3 (coinbase claimed) ∧
    SourceTransactionContext configured 420 (coinbase claimed) ∧
    SourceBip34 claimed (coinbase claimed) := by
  refine ⟨⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, by simp [SourceBranchAuthorization, coinbase],
    ⟨fun _ => True.intro, True.intro, fun _ => by simp [coinbase, Zcash.Pools.Orchard.Historical.balance]⟩, ?_⟩
  refine ⟨_, rfl, Nat.le_refl _, ?_⟩
  simp

example : sourceBlockSubsidy configured 420 = 312_500_000 ∧
    sourceDeferredNetChange configured 420 312_500_000 = 0 := ⟨rfl, rfl⟩

example : eraAt configured 419 = some .nu6_2 ∧ eraAt configured 420 = some .nu6_3 ∧
    eraAt configured 421 = some .nu6_3 ∧ eraAt configured 479 = some .nu6_3 ∧
    eraAt configured 480 = some .unsupportedNu7 ∧ eraAt configured 481 = some .unsupportedNu7 := by
  decide

/-- Source support is positive at activation, continues through the final
supported candidate, and does not derive from any worker outcome. -/
example : SourceSupportedNext configured 418 .nu6_2 ∧ SourceSupportedNext configured 419 .nu6_3 ∧
    SourceSupportedNext configured 420 .nu6_3 ∧ SourceSupportedNext configured 478 .nu6_3 := by
  dsimp only [SourceSupportedNext, configured]
  decide

theorem configuredNu7Excluded : ¬ SourceSupportedNext configured 479 .nu6_3 ∧
    ¬ SourceSupportedNext configured 480 .nu6_3 ∧
    ¬ SourceSupportedNext configured 479 .unsupportedNu7 := by
  dsimp only [SourceSupportedNext, configured]
  decide

-- This configured-Regtest boundary cannot license a V4 signing context at
-- the first unsupported candidate, nor can the candidate reuse NU6.3's branch.
example : (eraAt configured 479).map branchId = some (branchId .nu6_3) ∧
    ¬ SourceSupportedNext configured 479 .nu6_3 ∧ ¬ SourceSupportedNext configured 479 .unsupportedNu7 := by
  exact ⟨by decide, configuredNu7Excluded.1, configuredNu7Excluded.2.2⟩

private def noNu7 : Consensus :=
  { configured with activations := { configured.activations with nu7 := none } }

example : eraAt noNu7 480 = some .nu6_3 ∧ SourceSupportedNext noNu7 479 .nu6_3 := by
  dsimp only [noNu7, SourceSupportedNext, configured]
  decide

private def optedIn : Consensus :=
  { configured with nu7 := some ⟨12, 600⟩ }

example : validNu7Parameters optedIn = true ∧
    eraAt optedIn 479 = some .nu6_3 ∧ eraAt optedIn 480 = some .nu7 ∧
    SourceSupportedNext optedIn 479 .nu7 ∧ SourceSupportedNext optedIn 600 .nu7 := by
  dsimp only [SourceSupportedNext, optedIn, configured]
  decide

private def nu8Scheduled : Consensus :=
  { optedIn with activations := { optedIn.activations with nu8 := some 600 } }

example : validActivations nu8Scheduled.activations = true ∧
    eraAt nu8Scheduled 599 = some .nu7 ∧
    eraAt nu8Scheduled 600 = none ∧ eraAt nu8Scheduled 601 = none ∧
    sourceEraAt nu8Scheduled 600 = none ∧ sourceEraAt nu8Scheduled 601 = none ∧
    selectAt nu8Scheduled ⟨⟨599⟩, 600⟩ = .unsupportedNu8 ∧
    selectAt nu8Scheduled ⟨⟨600⟩, 601⟩ = .unsupportedNu8 := by
  decide

example : validActivations { nu8Scheduled.activations with nu7 := none } = false ∧
    validActivations { nu8Scheduled.activations with nu8 := some 480 } = false ∧
    validActivations { nu8Scheduled.activations with nu8 := some 479 } = false ∧
    eraAt optedIn 600 = some .nu7 := by
  decide

example :
    selectAt { configured with activations := { configured.activations with nu8 := some 600 } }
      ⟨⟨598⟩, 599⟩ = .unsupportedNu7 ∧
    selectAt { configured with activations := { configured.activations with nu8 := some 600 } }
      ⟨⟨599⟩, 600⟩ = .unsupportedNu8 ∧
    selectAt { nu8Scheduled with activations := { nu8Scheduled.activations with nu7 := none } }
      ⟨⟨599⟩, 600⟩ = .invalidDeployment := by
  decide

example (era : Era) :
    sourceEraAt nu8Scheduled 600 ≠ some era := by
  simp [sourceEraAt_nu8_excluded nu8Scheduled 600 (by decide)]

example : postNu7HalvingInterval optedIn = 864 ∧ nsmFractionNumerator optedIn = 8_022_777 := by
  decide

example : validNu7Parameters { optedIn with nu7 := some ⟨12, 479⟩ } = false ∧
    validNu7Parameters
      { optedIn with subsidy := { optedIn.subsidy with postBlossomHalvingInterval := 6_931_680_001 } } =
        false := by
  decide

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
    SourceBranchAuthorization, SourceModernAuthorization, SourceExpiry, SourceSaplingBalance, SourceOrchardBundle,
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
    SourceBranchAuthorization, SourceModernAuthorization, SourceExpiry, SourceSaplingBalance, SourceOrchardBundle,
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
  simp [SourceBranchAuthorization, SourceModernAuthorization, v5Continuation]

-- H420 uses the serialised proof length of each pool's own action list.
-- The differing 4992- and 7264-byte fields make a cross-pool count swap
-- observable in the exported source context rule.
example : SourceTransaction configured .nu6_3 420 900 v6UnequalBundles := by
  simp [SourceTransaction, SourceTransactionContext, SourceTransactionFormat,
    SourceBranchAuthorization, SourceModernAuthorization, SourceExpiry, SourceSaplingBalance, SourceOrchardBundle,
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

def nu8Parent : State :=
  { commonAnchorState with
    profile := { commonAnchorState.profile with consensus := nu8Scheduled }
    height := 599 }

example : MixedBlockValidation.nu8Preflight nu8Parent = true := by decide

example (block : Zcash.Primitives.Historical.Block) :
    workerPrepare (.ready nu8Parent none) block 0 =
      (.ready nu8Parent none, .unsupported .nu8) := by
  have selected : selectAt nu8Parent.profile.consensus
      ⟨⟨nu8Parent.height⟩, nu8Parent.height + 1⟩ = .unsupportedNu8 := by decide
  simp [workerPrepare, prepareBlock, selected]

example (commitments : MixedBlockCommitments.Result) :
    MixedBlockValidation.prepareFromResult nu8Parent commitments 0 =
      .error (.prepare (.unsupported .nu8)) :=
  MixedBlockValidation.prepareFromResult_nu8 nu8Parent commitments 0 (by decide)

example (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) :
    MixedBlockValidation.prepare sha blake nu8Parent ⟨ByteArray.empty, 0, 0⟩ 0 =
      .error (.prepare (.unsupported .nu8)) :=
  MixedBlockValidation.prepare_nu8 sha blake nu8Parent ⟨ByteArray.empty, 0, 0⟩ 0 (by decide)

example (sha : List Zcash.Primitives.Sha256.Batch.Request →
      List Zcash.Primitives.Sha256.Batch.Reply)
    (blake : List Zcash.Primitives.Blake2b256.Batch.Request →
      List Zcash.Primitives.Blake2b256.Batch.Reply) :
    MixedBlockValidation.prepareExactM (m := Id) sha blake 0 nu8Parent ⟨ByteArray.empty, 0, 0⟩ 0 =
      .error (.prepare (.unsupported .nu8)) :=
  MixedBlockValidation.prepareExactM_nu8 (m := Id) sha blake 0 nu8Parent ⟨ByteArray.empty, 0, 0⟩ 0 (by decide)

example : MixedBlockValidation.publishState nu8Parent
    (.error (.prepare (.unsupported .nu8)) : Except MixedBlockValidation.Error MixedBlockValidation.Accepted) =
      nu8Parent := rfl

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

/- These projections distinguish checked amount and cache geometry rules.
   They do not supply proof validity or an accepted history. -/
def exactIronwoodClaim : Transaction :=
  { ironwoodCoinbase with
    outputs := [⟨312_499_983, ⟨#[0x51]⟩⟩]
    outputsBounded := by decide
    ironwood := some { ironwoodTwo with
      enableSpends := false, enableOutputs := true, valueBalance := -17 } }

theorem exactIronwoodClaim_checked :
    sourceCoinbaseOutputValue configured exactIronwoodClaim = some 312_500_000 ∧
      coinbaseOutputValue configured exactIronwoodClaim = some 312_500_000 := by
  decide

private def installedAmounts (ironwood deferred : Int) : Prepared :=
  { block := ⟨0, 9, 1, 4, 900, 0x0300ffff, 0, 0, 100, []⟩
    before := { orchardOnlyAnchorState with profile := { configuredProfile with zebraCompatible := true } }
    era := .nu6_3
    candidateUtxos := ∅
    candidateSproutNullifiers := ∅
    candidateSaplingNullifiers := ∅
    scriptContexts := []
    feeTotal := 0
    deferredNetChange := deferred
    sproutDelta := 0
    saplingDelta := 0
    transparentDelta := configured.subsidy.maxMoney - 2
    sproutCommitments := 0
    saplingCommitments := 0
    jobs := []
    ironwoodDelta := ironwood }

example : SourceInstalledPoolAmounts (installedAmounts 1 1) := by
  unfold SourceInstalledPoolAmounts SourceZebraPoolScope SourceMoney
  decide

example : ¬ SourceInstalledPoolAmounts (installedAmounts (-1) 1) := by
  unfold SourceInstalledPoolAmounts SourceZebraPoolScope SourceMoney
  decide

example : ¬ SourceInstalledPoolAmounts (installedAmounts 2 1) := by
  unfold SourceInstalledPoolAmounts SourceZebraPoolScope SourceMoney
  decide

private def carriedHistory : Zcash.Commitments.Historical.History :=
  ⟨branchId .nu6_3, 2, 3, 22, #[⟨2, ⟨Array.replicate 326 0⟩⟩]⟩

set_option maxRecDepth 2048 in
example : Zcash.Commitments.Historical.wellFormed carriedHistory = true ∧
    Zcash.Commitments.Historical.wellFormed { carriedHistory with nodeCount := 2 } = false ∧
    Zcash.Commitments.Historical.wellFormed
      { carriedHistory with peaks := #[⟨2, ⟨Array.replicate 253 0⟩⟩] } = false := by
  decide

private def malformedPrepareOutcome (parentHeight : Nat) : String × String :=
  let state := { nu8Parent with height := parentHeight }
  match (Zcash.Runtime.Historical.Protocol.processLine (.ready state none)
      "{\"schemaVersion\":2,\"command\":\"prepare\",\"block\":null,\"receivedAt\":0}").2 with
  | .single frame =>
    ((frame.getObjValAs? String "outcome").toOption.getD "",
      (frame.getObjValAs? String "reasonCode").toOption.getD "")
  | .snapshot _ => ("snapshot", "")

#guard (malformedPrepareOutcome 598).1 == "operational"
#guard malformedPrepareOutcome 599 == ("unsupported", "nu8")
#guard malformedPrepareOutcome 600 == ("unsupported", "nu8")

end Tests.HistoricalSourceDomain
