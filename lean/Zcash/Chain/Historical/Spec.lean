module

public import Zcash.Primitives.Historical
public import Zcash.Validation.Historical.Integration
public import Zcash.Validation.Historical.CompletionSpec
public import Zcash.Validation.Historical.NativeSpec
public import Zcash.Validation.Historical.StateInvariantSpec

@[expose] public section

namespace Zcash.Chain.Historical

open Zcash.Types Zcash.Network.Historical
open Zcash.Validation.Historical
open Zcash.Primitives.Historical

/-- The historical ledger, not the sum of currently spendable coins. The
transparent coordinate includes the full tracked output value. -/
def trackedLedgerValue (state : State) : Int :=
  state.transparentValueBalance + state.sprout.valueBalance + state.sapling.valueBalance +
    state.orchard.valueBalance + state.ironwood.valueBalance + state.deferredValueBalance

/-- A certificate of the projected-step relation. Admission confines its era
and successor height to the supported domain. The fields of `prepared` used
by completion must first be derived by the independent ordered transaction
relation. Exact receipt shapes give coverage, not cryptographic truth. -/
structure SourcePreparedStep (before : State) (block : Block) (receivedAt : Nat)
    (prepared : Prepared) (receipts : List Receipt) (after : State) : Prop where
  binding : PreparationBinding before block prepared
  admission : SourceBlockAdmission before block receivedAt prepared.era prepared.feeTotal
    prepared.deferredNetChange prepared.totalSubsidy prepared.nextNsmValueBalance
  vacantParentKeys : SourceVacantTransactions before.utxos block.transactions
  freshInsertions : SourceNoOutputOverwrite before block prepared
  transactions : ∀ transaction ∈ block.transactions,
    SourceTransaction before.profile.consensus prepared.era (before.height + 1) block.time transaction
  transactionEffects : SourcePreparedFold before block prepared
  boundedFees : SourceMoney before.profile.consensus prepared.feeTotal
  exactReceiptShapes : ExactNativeReceiptShapes prepared prepared.jobs receipts
  completion : ∃ result, SourceReceiptCompletion prepared prepared.jobs receipts 0 result ∧
    SourceCompletionRules prepared result after

/-- The independent supported rule families and ordered effects. This relation
neither calls the engine's preparation/finalization nor assumes a `Prepared`
from the caller. Its existential certificate is constrained by `SourcePreparedStep`. -/
def SourceBlockTransition (before : State) (block : Block) (receivedAt : Nat)
    (receipts : List Receipt) (after : State) : Prop :=
  ∃ prepared, SourcePreparedStep before block receivedAt prepared receipts after

/-- A retained projected step determines the six-coordinate issued-ledger
delta and the separate stored NSM reserve. The optional underclaim loss is
exactly zero from NU6 onward; aggregate fees are split once into miner fees
and the NSM contribution. -/
def SourceLedgerDelta (before : State) (block : Block) (fees : Int) (after : State) : Prop :=
  let consensus := before.profile.consensus
  let height := before.height + 1
  let totalSubsidy := sourceTotalBlockSubsidy consensus height before.nsmValueBalance
  ∃ coinbase ordinary claimed loss,
    block.transactions = coinbase :: ordinary ∧
    sourceCoinbaseOutputValue consensus coinbase = some claimed ∧
    SourceCheckedCoinbaseClaim consensus height claimed fees before.nsmValueBalance ∧
    loss = totalSubsidy + sourceMinerFees consensus height fees - claimed -
      sourceDeferredNetChange consensus height totalSubsidy ∧
    0 ≤ loss ∧
      trackedLedgerValue after - trackedLedgerValue before =
        sourceBlockSubsidy consensus height +
          sourceAdditionalBlockSubsidy consensus height before.nsmValueBalance -
          sourceNsmFeeContribution consensus height fees - loss ∧
      after.nsmValueBalance =
        sourceNextNsmValueBalance consensus height before.nsmValueBalance fees ∧
        (sourceActiveAt consensus.activations.nu6 height = true → loss = 0)

/-- Interpretation of original bytes and exact successful native responses is
additional to, not a replacement for, the independent projected relation. -/
def SourceRawBlockTransition (primitives : HistoricalPrimitives) (raw : ByteArray)
    (before : State) (block : Block) (receivedAt : Nat) (receipts : List Receipt) (after : State) : Prop :=
  FaithfulBlockProjection primitives raw block ∧
    ∃ prepared, SourcePreparedStep before block receivedAt prepared receipts after ∧
      ExactNativeMeanings primitives (nextNativeContext raw before block prepared.era) prepared prepared.jobs receipts

/-- Sum the selected rewards of the positive-height prefix, in height order. -/
def scheduledTotal (amountAt : Nat → Int) (height : Nat) : Int :=
  ((List.range height).map (fun parent => amountAt (parent + 1))).sum

/-- The one seed credit is materialized in stored state at activation. The
logical predecessor projection is deliberately separate: it sees the same
credit one height earlier without adding a second stored credit. -/
def storedNsmSeedCredit (consensus : Consensus) (height : Nat) : Int :=
  match consensus.nu7, consensus.activations.nu7 with
  | some parameters, some activation =>
      if 0 < activation ∧ activation ≤ height then parameters.initialNsmValueBalance else 0
  | _, _ => 0

/-- A genesis-derived history. Each extension inherits the supported-domain
condition through its raw transition's projected-step certificate. -/
inductive SourceAcceptedHistory (primitives : HistoricalPrimitives) : State → Prop where
  | genesis (raw : ByteArray) (profile : Profile) (block : Block) (receipt : Receipt) (state : State) :
      GenesisOrigin profile block state → FaithfulBlockProjection primitives raw block →
      SourceHeaderPrimitive primitives (genesisNativeContext raw profile block) receipt →
      SourceAcceptedHistory primitives state
  | step (raw : ByteArray) (before : State) (block : Block) (receivedAt : Nat) (receipts : List Receipt) (after : State) :
      SourceAcceptedHistory primitives before → SourceRawBlockTransition primitives raw before block receivedAt receipts after →
      SourceAcceptedHistory primitives after

end Zcash.Chain.Historical
