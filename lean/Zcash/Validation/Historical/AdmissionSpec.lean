import Zcash.Validation.Historical.Spec
import Zcash.Header.Historical.Spec

namespace Zcash.Validation.Historical

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Header.Historical (sourceMedianTimePast sourceExpectedBits)
open Zcash.Primitives.Historical


/-- Canonical compact encoding is a mathematical decode/re-encode statement,
rather than a call to the header checker. -/
def SourceCanonicalTarget (bits : Nat) : Prop :=
  ∃ target, Zcash.Header.Compact.decodeCompact bits = some target ∧
    Zcash.Header.Compact.encodeCompact target = some bits

/-- All non-native header/context admissions enforced before block preparation.
The expected-difficulty clause uses `sourceExpectedBits`, never `expectedBits`. -/
def SourceHeaderContext (state : State) (block : Block) (receivedAt : Nat) : Prop :=
  block.parentHash = state.tip ∧
    4 ≤ block.version ∧
      block.time < 2 ^ 32 ∧ sourceMedianTimePast state.headers < block.time ∧
        (match state.profile.consensus.exceptions.mtpFutureFirstHeight with
        | none => True
        | some first => state.height + 1 < first ∨
          block.time ≤ sourceMedianTimePast state.headers + state.profile.consensus.exceptions.mtpFutureSeconds) ∧
          block.time ≤ receivedAt + state.profile.consensus.exceptions.localFutureSeconds ∧
            SourceCanonicalTarget block.nBits ∧
              sourceExpectedBits state.profile.consensus state.height state.headers block.time = some block.nBits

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

/-- JoinSplits and Sapling spends are always forbidden in a coinbase; Sapling
commitments become permitted only after Heartwood. Orchard-capable eras retain
the same admission independently of the particular Orchard epoch. `hasInputs`
is the projection's exact Orchard-spend predicate; together with the
transaction bundle domain it forbids `enableSpends` for a coinbase. -/
def SourceCoinbaseBundles (era : Era) (coinbase : Transaction) : Prop :=
  coinbase.joinSplits = [] ∧ coinbase.saplingSpends = [] ∧
    (era = .heartwood ∨ era = .canopy ∨ era.hasOrchard ∨ coinbase.saplingCommitments = []) ∧
      Zcash.Pools.Orchard.Historical.hasInputs coinbase.orchard = false

/-- An Orchard-capable block accounts for every serialized action before
extending the fixed-depth note tree. -/
def SourceOrchardTreeCapacity (state : State) (era : Era) (block : Block) : Prop :=
  !era.hasOrchard ∨
    state.orchard.current.leafCount +
      block.transactions.foldl (init := 0) (fun count transaction =>
        count + Zcash.Pools.Orchard.Historical.actionCount transaction.orchard) ≤ 2 ^ 32

/-- The historical domain is confined to supported eras and ends before the
first unsupported activation, if scheduled. Only the retained parent's height
determines the successor; the coinbase's height claim is not an input. -/
def SourceSupportedNext (consensus : Consensus) (parent : Nat) (era : Era) : Prop :=
  era ≠ .unsupportedNu6_3 ∧
    match consensus.activations.nu6_3 with
    | none => True
    | some cutoff => parent + 1 < cutoff

/-- The independently stated admissions that preparation establishes before
native receipt completion. The fee and signed deferred-net-change arguments are
the prepared aggregates, not unconstrained replacements for the worker's fold
and reward-rule results. -/
structure SourceBlockAdmission (state : State) (block : Block) (receivedAt : Nat)
    (era : Era) (fees deferredNetChange : Int) : Prop where
  eraSelected : eraAt state.profile.consensus (state.height + 1) = some era
  supportedNext : SourceSupportedNext state.profile.consensus state.height era
  header : SourceHeaderContext state block receivedAt
  shape : SourceBlockShape block
  transactionContexts : ∀ transaction ∈ block.transactions,
    SourceTransactionContext state.profile.consensus (state.height + 1) transaction
  deferredNetChange_eq : deferredNetChange = sourceDeferredNetChange state.profile.consensus (state.height + 1)
  coinbase : ∃ coinbase ordinary, block.transactions = coinbase :: ordinary ∧
    SourceCoinbaseShape coinbase ∧ SourceBip34 (state.height + 1) coinbase ∧
      SourceCoinbaseBundles era coinbase ∧
        SourceFoundersPayment state.profile.consensus (state.height + 1) coinbase ∧
          ∃ coinbaseValue,
            sourceCoinbaseOutputValue state.profile.consensus coinbase = some coinbaseValue ∧
              SourceCheckedCoinbaseClaim state.profile.consensus (state.height + 1) coinbaseValue fees
  orchardCapacity : SourceOrchardTreeCapacity state era block

end Zcash.Validation.Historical
