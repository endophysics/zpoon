module

public import Zcash.Chain.Historical.Spec
public import Zcash.Validation.Historical.PoolEffectsSpec
public import Zcash.Validation.Historical.PoolStateEffectsSpec
public import Zcash.Validation.Historical.MixedBlockValidationSpec

@[expose] public section

namespace Zcash.Chain.Historical.PoolLedger

open Zcash.Accounting.PoolEffects
open Zcash.Network.Historical Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Orchard.Historical (balance)

/-- Read the six issued balances and the separate stored reserve. The transparent
balance tracks all outputs, not the sum of the spendable UTXO table. -/
def balances (state : State) : LedgerBalances :=
  ⟨⟨state.transparentValueBalance, state.sprout.valueBalance, state.sapling.valueBalance,
    state.orchard.valueBalance, state.ironwood.valueBalance, state.deferredValueBalance⟩,
    state.nsmValueBalance⟩

/-- All six installed amounts and their total are bounded in the selected
Zebra-compatible scope. The NSM reserve is deliberately not an argument. -/
def SourceIssuedBounds (consensus : Consensus) (issued : IssuedBalances) : Prop :=
  SourceMoney consensus issued.pools.transparent ∧ SourceMoney consensus issued.pools.sprout ∧
  SourceMoney consensus issued.pools.sapling ∧ SourceMoney consensus issued.pools.orchard ∧
  SourceMoney consensus issued.pools.ironwood ∧ SourceMoney consensus issued.deferred ∧
  issued.total ≤ consensus.subsidy.maxMoney

/-- The selected coinbase schedule starts from all transparent outputs, then
subtracts Sapling, Orchard, and Ironwood balances separately. Keeping the
checked intermediate witnesses is stronger than the final signed equation. -/
def SourceCheckedCoinbaseStages (consensus : Consensus) (coinbase : Transaction) (claimed : Int) : Prop :=
  ∃ transparent throughSapling throughOrchard,
    sourceSumMoney consensus (coinbase.outputs.map Output.value) = some transparent ∧
    sourceCheckedSignedSub consensus transparent coinbase.saplingBalance = some throughSapling ∧
    sourceCheckedSignedSub consensus throughSapling (balance coinbase.orchard) = some throughOrchard ∧
    sourceCheckedSignedSub consensus throughOrchard (balance coinbase.ironwood) = some claimed

/-- Coinbase supplies an initial five-pool contribution without resolving any
ordinary previous outputs or paying an ordinary fee. Deferred funding and NSM
enter the separate checked claim at the block boundary. -/
def SourceCoinbaseAccounting (before : State) (block : Block) (prepared : Prepared) : Prop :=
  ∃ coinbase ordinary claimed flows,
    block.transactions = coinbase :: ordinary ∧
    SourceCoinbaseShape coinbase ∧ SourceBip34 (before.height + 1) coinbase ∧
    SourceCoinbaseBundles prepared.era coinbase ∧
    SourceFoundersPayment before.profile.consensus (before.height + 1) coinbase ∧
    PoolEffects.SourceTransactionContributions coinbase [] flows ∧
    SourceCheckedCoinbaseStages before.profile.consensus coinbase claimed ∧
    flows.deltas.total = claimed ∧
    SourceCheckedCoinbaseClaim before.profile.consensus (before.height + 1) claimed
      prepared.feeTotal before.nsmValueBalance

/-- Exact installed values, not just a net change. The independent historic
turnstile stays separate from the Zebra-scoped individual and total check;
Orchard, Ironwood, deferred, and the reserve also have unconditional checks. -/
structure SourceInstalledBalances (before : State) (prepared : Prepared) (after : State) : Prop where
  transparent : after.transparentValueBalance = before.transparentValueBalance + prepared.transparentDelta
  sprout : after.sprout.valueBalance = before.sprout.valueBalance + prepared.sproutDelta
  sapling : after.sapling.valueBalance = before.sapling.valueBalance + prepared.saplingDelta
  orchard : after.orchard.valueBalance = before.orchard.valueBalance + prepared.orchardDelta
  ironwood : after.ironwood.valueBalance = before.ironwood.valueBalance + prepared.ironwoodDelta
  deferred : after.deferredValueBalance = before.deferredValueBalance + prepared.deferredNetChange
  reserve : after.nsmValueBalance = prepared.nextNsmValueBalance
  turnstile : SourceTurnstile prepared
  orchardMoney : SourceMoney before.profile.consensus after.orchard.valueBalance
  ironwoodMoney : SourceMoney before.profile.consensus after.ironwood.valueBalance
  deferredMoney : SourceMoney before.profile.consensus after.deferredValueBalance
  reserveMoney : SourceMoney before.profile.consensus after.nsmValueBalance
  issuedBounds : SourceZebraPoolScope before.profile (before.height + 1) →
    SourceIssuedBounds before.profile.consensus (balances after).issued

/-- The same projected candidate and receipt sequence give its checked
preparation, independently checked coinbase, and exact installed effects.
The issued recurrence is a separate derived theorem, not an assumption here. -/
structure SourceInstalledPoolComposition (before : State) (block : Block) (prepared : Prepared)
    (receipts : List Receipt) (after : State) : Prop where
  ordered : PoolEffects.SourcePreparedComposition before block prepared
  coinbase : SourceCoinbaseAccounting before block prepared
  installed : SourceInstalledBalances before prepared after
  effects : PoolStateEffects.SourceInstalledPoolEffects prepared receipts after

/-- In the original-byte route the complete source DTO, not just its hash or
transparent output certificate, supplies the transaction and pool effects. -/
structure SourceMixedPoolComposition (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (before : State) (raw : ByteArray)
    (receivedAt : Nat) (result : MixedBlockValidation.Accepted) : Prop where
  original : MixedBlockValidation.Source sha blake before ⟨raw, 0, raw.size⟩ receivedAt result
  accepted : SourcePreparedStep before result.commitments.projection.block receivedAt result.prepared
    result.receipts result.after
  composition : SourceInstalledPoolComposition before result.commitments.projection.block result.prepared
    result.receipts result.after
  invariant : StateInvariant result.after

/-- The genesis-to-cut monetary law counts the stored activation seed exactly
once and permits the nonnegative loss actually allowed by historical claims.
It makes no assertion that the seed was funded by earlier unclaimed issuance. -/
def SourceMonetaryHistory (state : State) : Prop :=
  ∃ losses : List Int, losses.length = state.height ∧ (∀ loss ∈ losses, 0 ≤ loss) ∧
    trackedLedgerValue state + state.nsmValueBalance =
      scheduledTotal (sourceBlockSubsidy state.profile.consensus) state.height +
        storedNsmSeedCredit state.profile.consensus state.height - losses.sum

end Zcash.Chain.Historical.PoolLedger
