module

public import Zcash.Validation.Historical.Spec
public import Zcash.Header.Historical.Spec
public import Zcash.Upgrades.HistoricalShieldedLimits

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Header.Historical (SourceMedianTime SourceDifficulty)
open Zcash.Primitives.Historical


/-- Canonical compact encoding is a mathematical decode/re-encode statement,
rather than a call to the header checker. -/
def SourceCanonicalTarget (bits : Nat) : Prop :=
  ∃ target, Zcash.Header.Compact.decodeCompact bits = some target ∧
    Zcash.Header.Compact.encodeCompact target = some bits

/-- The local-clock admission is independent of consensus timestamp rules. -/
def SourceLocalFuture (time now allowance : Nat) : Prop :=
  time ≤ now + allowance

/-- All non-native header/context admissions enforced before block preparation,
including the relational median and expected difficulty on the supplied suffix. -/
def SourceHeaderContext (state : State) (block : Block) (receivedAt : Nat) : Prop :=
  block.parentHash = state.tip ∧ 4 ≤ block.version ∧
    ∃ parentMedian,
      SourceMedianTime state.headers.toList parentMedian ∧
      (block.time < 2 ^ 32 ∧ parentMedian < block.time) ∧
      (match state.profile.consensus.exceptions.mtpFutureFirstHeight with
      | none => True
      | some first => state.height + 1 < first ∨
        block.time ≤ parentMedian + state.profile.consensus.exceptions.mtpFutureSeconds) ∧
      SourceLocalFuture block.time receivedAt state.profile.consensus.exceptions.localFutureSeconds ∧
      SourceCanonicalTarget block.nBits ∧
      SourceDifficulty state.profile.consensus ⟨state.height, state.headers.toList, block.time⟩ (some block.nBits)

/-- Independent duplicate-hash check used by block admission. -/
def sourceNoDuplicates [BEq α] : List α → Bool
  | [] => true
  | value :: values => !values.contains value && sourceNoDuplicates values

def SourceBlockShape (block : Block) : Prop :=
  block.rawSize ≤ Zcash.Types.maxBlockBytes ∧ block.transactions ≠ [] ∧
    block.transactions.length ≤ Zcash.Types.maxBlockBytes ∧
      (block.transactions.map Transaction.hash).Nodup

/-- The coinbase's single null input and script-size constraint, expanded out
of the executable `coinbaseShape` guard. -/
def SourceCoinbaseShape (coinbase : Transaction) : Prop :=
  ∃ input, coinbase.inputs = [input] ∧ input.point.hash = Hash32.zero ∧
    input.point.index = 0xffffffff ∧ 2 ≤ input.scriptSig.size ∧ input.scriptSig.size ≤ 100

/-- The candidate-height commitment at the start of the coinbase script. -/
def SourceBip34 (height : Nat) (coinbase : Transaction) : Prop :=
  ∃ input, coinbase.inputs = [input] ∧
    (bip34Prefix height).size ≤ input.scriptSig.size ∧
    input.scriptSig.extract 0 (bip34Prefix height).size = bip34Prefix height

/-- JoinSplits and Sapling spends are always forbidden in a coinbase.
Orchard outputs are allowed only in earlier Orchard epochs. An Ironwood
coinbase cannot enable spends even if its projected Action list is empty. -/
def SourceCoinbaseBundles (era : Era) (coinbase : Transaction) : Prop :=
  coinbase.joinSplits = [] ∧ coinbase.saplingSpends = [] ∧
    (era = .heartwood ∨ era = .canopy ∨ era.hasOrchard ∨ coinbase.saplingCommitments = []) ∧
      Zcash.Pools.Orchard.Historical.hasInputs coinbase.orchard = false ∧
      (era.hasIronwood = true → coinbase.orchard = none) ∧
      (∀ bundle, coinbase.ironwood = some bundle → bundle.enableSpends = false)

/-- An Orchard-capable block accounts for every serialized action before
extending the fixed-depth note tree. -/
def SourceOrchardTreeCapacity (state : State) (era : Era) (block : Block) : Prop :=
  !era.hasOrchard ∨
    state.orchard.current.leafCount +
      block.transactions.foldl (init := 0) (fun count transaction =>
        count + Zcash.Pools.Orchard.Historical.actionCount transaction.orchard) ≤ 2 ^ 32

def SourceIronwoodTreeCapacity (state : State) (era : Era) (block : Block) : Prop :=
  !era.hasIronwood ∨
    state.ironwood.current.leafCount +
      block.transactions.foldl (init := 0) (fun count transaction =>
        count + Zcash.Pools.Orchard.Historical.actionCount transaction.ironwood) ≤ 2 ^ 32

/-- A scheduled NU7 without explicit NU7 parameters is a legacy deployment
boundary, not a consensus rule of a supported NU7 deployment. Only the
retained parent's height determines the successor. -/
def SourceSupportedNext (consensus : Consensus) (parent : Nat) (era : Era) : Prop :=
  era ≠ .unsupportedNu7 ∧
    match consensus.activations.nu7, consensus.nu7 with
    | some cutoff, none => parent + 1 < cutoff
    | _, _ => True

/-- The independently stated admissions that preparation establishes before
native receipt completion. The fee and signed deferred-net-change arguments are
the prepared aggregates, not unconstrained replacements for the worker's fold
and reward-rule results. -/
structure SourceBlockAdmission (state : State) (block : Block) (receivedAt : Nat)
    (era : Era) (fees deferredNetChange totalSubsidy nextNsm : Int) : Prop where
  eraSelected : sourceEraAt state.profile.consensus (state.height + 1) = some era
  supportedNext : SourceSupportedNext state.profile.consensus state.height era
  header : SourceHeaderContext state block receivedAt
  shape : SourceBlockShape block
  shieldedBudget : era = .nu7 → SourceNu7ShieldedBudget block.transactions
  transactionContexts : ∀ transaction ∈ block.transactions,
    SourceTransactionContext state.profile.consensus (state.height + 1) transaction
  deferredNetChange_eq : deferredNetChange =
    sourceDeferredNetChange state.profile.consensus (state.height + 1) totalSubsidy
  totalSubsidy_eq : totalSubsidy =
    sourceTotalBlockSubsidy state.profile.consensus (state.height + 1) state.nsmValueBalance
  nextNsm_eq : nextNsm =
    sourceNextNsmValueBalance state.profile.consensus (state.height + 1) state.nsmValueBalance fees
  coinbase : ∃ coinbase ordinary, block.transactions = coinbase :: ordinary ∧
    SourceCoinbaseShape coinbase ∧ SourceBip34 (state.height + 1) coinbase ∧
      SourceCoinbaseBundles era coinbase ∧
        SourceFoundersPayment state.profile.consensus (state.height + 1) coinbase ∧
          ∃ coinbaseValue,
            sourceCoinbaseOutputValue state.profile.consensus coinbase = some coinbaseValue ∧
              SourceCheckedCoinbaseClaim state.profile.consensus (state.height + 1) coinbaseValue fees
                state.nsmValueBalance
  orchardCapacity : SourceOrchardTreeCapacity state era block
  ironwoodCapacity : SourceIronwoodTreeCapacity state era block

end Zcash.Validation.Historical
