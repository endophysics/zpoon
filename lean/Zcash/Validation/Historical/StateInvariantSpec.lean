module

public import Zcash.Validation.Historical.Spec
public import Zcash.Accounting.Historical.Spec

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Primitives.Historical

/-- Every indexed UTXO retains a value in the profile's money range. -/
def SourceStoredMoney (consensus : Consensus) (table : UtxoTable) : Prop :=
  ∀ (key : OutPoint) (utxo : Utxo), table[key]? = some utxo → SourceMoney consensus utxo.output.value

/-- Orchard's nullifiers are a third, disjoint pool. A disabled spend flag
does not erase the serialized action nullifiers. The same serialized-action
projection is used for Ironwood, which has its own nullifier namespace. -/
def SourceOrchardNullifiers (bundle : Option Zcash.Pools.Orchard.Historical.Bundle) : List Hash32 :=
  match bundle with
  | none => []
  | some bundle => bundle.actions.map Zcash.Pools.Orchard.Historical.Action.nullifier

/-- An Orchard bundle always uses the parent-state anchor, including an
output-only bundle. -/
def SourceOrchardBundleAnchor (state : State) (bundle : Option Zcash.Pools.Orchard.Historical.Bundle) : Prop :=
  match bundle with
  | none => True
  | some bundle => SourceKnownOrchardBundleAnchor state bundle

/-- Ironwood is a distinct pool even though it serializes the same Action
shape as Orchard, so its anchors are resolved only from Ironwood state. -/
def SourceIronwoodBundleAnchor (state : State) (bundle : Option Zcash.Pools.Orchard.Historical.Bundle) : Prop :=
  match bundle with
  | none => True
  | some bundle => SourceKnownIronwoodBundleAnchor state bundle

structure StateInvariant (state : State) : Prop where
  profile : validDeployment state.profile = true
  indexed : SourceUtxoIndex state.utxos
  storedMoney : SourceStoredMoney state.profile.consensus state.utxos
  orchardMoney : SourceMoney state.profile.consensus state.orchard.valueBalance
  ironwoodMoney : SourceMoney state.profile.consensus state.ironwood.valueBalance
  deferredMoney : SourceMoney state.profile.consensus state.deferredValueBalance
  nsmMoney : SourceMoney state.profile.consensus state.nsmValueBalance
  headersComplete : state.headers.size =
    min (state.height + 1) Zcash.Header.Historical.historicalHeaderCapacity
  orchardInactive : state.orchard.active = false → state.orchard = emptyOrchardState
  ironwoodInactive : state.ironwood.active = false → state.ironwood = emptyOrchardState

/-- The prefix of serialized transaction balances, expressed with Zebra's
signs. `Fold` uses the negated values because it records chain-pool deltas. -/
def SourceBlockPoolPrefix (profile : Profile) (height : Nat) (fold : Fold) : Prop :=
  SourceZebraPoolScope profile height →
    SourceSignedPoolAmounts profile.consensus (-fold.transparentValueDelta) (-fold.sproutValueDelta)
      (-fold.saplingValueDelta) (-fold.orchardValueDelta) (-fold.ironwoodValueDelta)

structure FoldInvariant (profile : Profile) (height : Nat) (fold : Fold) : Prop where
  indexed : SourceUtxoIndex fold.utxos
  storedMoney : SourceStoredMoney profile.consensus fold.utxos
  feeMoney : SourceMoney profile.consensus fold.fees
  poolPrefix : SourceBlockPoolPrefix profile height fold

/-- Indexed, ordered spend resolution, including the exact OR of the spent
coinbase bits. The next input must look in the table after the previous erase. -/
inductive SourceResolvedInputs (consensus : Consensus) (height : Nat) :
    UtxoTable → List TxInput → UtxoTable → List Output → Int → Bool → Prop where
  | empty (table : UtxoTable) : SourceResolvedInputs consensus height table [] table [] 0 false
  | spend {table input inputs after previous total spentCoinbase utxo amount} :
      SourceInputOrigin table input utxo → SourceMature consensus height utxo →
      SourceResolvedInputs consensus height
        (table.erase input.point) inputs after previous total spentCoinbase →
      sourceCheckedAdd consensus utxo.output.value total = some amount →
      SourceResolvedInputs consensus height table (input :: inputs) after (utxo.output :: previous) amount
        (spentCoinbase || utxo.coinbase)

/-- Source output admission affects the spendable index, not the transparent
value sum. A leading OP_RETURN or an oversized script makes a coin unspendable. -/
def SourceSpendable (output : Output) : Prop :=
  output.scriptPubKey.size ≤ maxScriptBytes ∧ output.scriptPubKey.data[0]? ≠ some (UInt8.ofNat 0x6a)

/-- Exact ordered output installation. The output index advances even when a
script is unspendable, and all output values contribute to `amount`. -/
inductive SourceOutputInsertion (transaction : Transaction) (height : Nat) (coinbase : Bool) :
    Nat → UtxoTable → Int → List Output → UtxoTable → Int → Prop where
  | empty (index : Nat) (table : UtxoTable) (amount : Int) :
      SourceOutputInsertion transaction height coinbase index table amount [] table amount
  | skip {index table amount output outputs after total} :
      ¬SourceSpendable output →
      SourceOutputInsertion transaction height coinbase (index + 1) table (amount + output.value)
        outputs after total →
      SourceOutputInsertion transaction height coinbase index table amount (output :: outputs) after total
  | insert {index table amount output outputs after total} (bounded : index < UInt32.size) :
      SourceSpendable output →
      SourceOutputInsertion transaction height coinbase (index + 1)
        (table.insert { hash := transaction.hash, index := UInt32.ofNatLT index bounded }
          { point := { hash := transaction.hash, index := UInt32.ofNatLT index bounded }, output, originHeight := height, coinbase,
            originVersion := transaction.version })
        (amount + output.value) outputs after total →
      SourceOutputInsertion transaction height coinbase index table amount (output :: outputs) after total

/-- Every nullifier is absent at the point it is inserted, including earlier
entries installed by this transaction or this block. -/
inductive SourceFreshEntries : HashSet → List Hash32 → HashSet → Prop where
  | empty (table : HashSet) : SourceFreshEntries table [] table
  | add {table key keys after} :
      table[key]? = none →
      SourceFreshEntries (table.insert key key) keys after →
      SourceFreshEntries table (key :: keys) after

/-- The ordinary step is a relation over the ordered source effects, not over
the result of `applyOrdinary`. Fees, script contexts and state deltas all use
the same input-resolution witness. -/
structure SourceOrdinaryStep (state : State) (height : Nat) (transaction : Transaction)
    (before after : Fold) : Prop where
  ordinary : isCoinbase transaction = false
  knownSapling : ∀ spend ∈ transaction.saplingSpends, SourceKnownSaplingAnchor state spend.anchor
  knownOrchard : SourceOrchardBundleAnchor state transaction.orchard
  knownIronwood : SourceIronwoodBundleAnchor state transaction.ironwood
  sproutFresh : SourceFreshEntries before.sproutNullifiers
    (transaction.joinSplits.flatMap fun split => [split.nullifiers.1, split.nullifiers.2]) after.sproutNullifiers
  saplingFresh : SourceFreshEntries before.saplingNullifiers
    (transaction.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier) after.saplingNullifiers
  orchardFresh : SourceFreshEntries before.orchardNullifiers
    (SourceOrchardNullifiers transaction.orchard) after.orchardNullifiers
  ironwoodFresh : SourceFreshEntries before.ironwoodNullifiers
    (SourceOrchardNullifiers transaction.ironwood) after.ironwoodNullifiers
  sproutDelta : after.sproutValueDelta = before.sproutValueDelta +
    ((transaction.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubOld).sum - (transaction.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubNew).sum)
  saplingDelta : after.saplingValueDelta = before.saplingValueDelta - transaction.saplingBalance
  orchardDelta : after.orchardValueDelta =
    before.orchardValueDelta - Zcash.Pools.Orchard.Historical.balance transaction.orchard
  ironwoodDelta : after.ironwoodValueDelta =
    before.ironwoodValueDelta - Zcash.Pools.Orchard.Historical.balance transaction.ironwood
  feeMoney : SourceMoney state.profile.consensus after.fees
  poolPrefix : SourceBlockPoolPrefix state.profile height after
  spendAndReplace : ∃ spent previous transparentInputs spentCoinbase fee added,
    SourceResolvedInputs state.profile.consensus height before.utxos transaction.inputs spent previous
      transparentInputs spentCoinbase ∧
    SourceShieldedSpendPolicy state.profile.consensus spentCoinbase transaction ∧
    SourceConservation state.profile.consensus transparentInputs transaction fee ∧
    SourceOutputInsertion transaction height false 0 spent 0 transaction.outputs after.utxos added ∧
    after.contextsRev = previous :: before.contextsRev ∧ after.fees = before.fees + fee ∧
    after.transparentValueDelta = before.transparentValueDelta + (added - transparentInputs)

/-- Ordered ordinary transaction effects, allowing a subsequent transaction to
spend outputs just installed by its predecessor. -/
inductive SourceOrdinaries (state : State) (height : Nat) : Fold → List Transaction → Fold → Prop where
  | empty (fold : Fold) : SourceOrdinaries state height fold [] fold
  | append {before middle after transaction transactions} :
      SourceOrdinaryStep state height transaction before middle →
      SourceOrdinaries state height middle transactions after →
      SourceOrdinaries state height before (transaction :: transactions) after

/-- A fee trace records the exact per-transaction monetary witnesses used by
the ordered fold. Its constructor deliberately retains `SourceConservation`
and `SourceOutputInsertion`; a net equation alone would lose the checked
input-removal and output-installation order. -/
inductive SourceFeeCancellation (state : State) (height : Nat) :
    Fold → List Transaction → List Int → Fold → Prop where
  | empty (fold : Fold) :
      SourceFeeCancellation state height fold [] [] fold
  | append {before middle after transaction transactions fee fees} :
      SourceOrdinaryStep state height transaction before middle →
      (∃ spent previous transparentInputs spentCoinbase added,
        SourceResolvedInputs state.profile.consensus height before.utxos transaction.inputs
          spent previous transparentInputs spentCoinbase ∧
          SourceConservation state.profile.consensus transparentInputs transaction fee ∧
          SourceOutputInsertion transaction height false 0 spent 0 transaction.outputs middle.utxos added ∧
          middle.fees = before.fees + fee) →
      SourceFeeCancellation state height middle transactions fees after →
      SourceFeeCancellation state height before (transaction :: transactions) (fee :: fees) after

def sourceCoinbaseFold (state : State) (coinbase : Transaction) (table : UtxoTable) (amount : Int)
    (orchardNullifiers ironwoodNullifiers : HashSet) : Fold :=
  { utxos := table, sproutNullifiers := state.sprout.nullifiers, saplingNullifiers := state.sapling.nullifiers,
    contextsRev := [[]], fees := 0, sproutValueDelta := 0, saplingValueDelta := -coinbase.saplingBalance,
    transparentValueDelta := amount, orchardNullifiers,
    orchardValueDelta := -Zcash.Pools.Orchard.Historical.balance coinbase.orchard, ironwoodNullifiers,
    ironwoodValueDelta := -Zcash.Pools.Orchard.Historical.balance coinbase.ironwood }

/-- The preparation's candidate indexes, values and script contexts come from
an independent coinbase insertion and a chain of ordered ordinary effects. -/
def SourcePreparedFold (state : State) (block : Block) (prepared : Prepared) : Prop :=
  ∃ coinbase ordinary coinbaseTable coinbaseAmount coinbaseOrchardNullifiers coinbaseIronwoodNullifiers folded,
    block.transactions = coinbase :: ordinary ∧
    SourceOutputInsertion coinbase (state.height + 1) true 0 state.utxos 0 coinbase.outputs
      coinbaseTable coinbaseAmount ∧
    SourceOrchardBundleAnchor state coinbase.orchard ∧
    SourceFreshEntries state.orchard.nullifiers (SourceOrchardNullifiers coinbase.orchard)
      coinbaseOrchardNullifiers ∧
    SourceIronwoodBundleAnchor state coinbase.ironwood ∧
    SourceFreshEntries state.ironwood.nullifiers (SourceOrchardNullifiers coinbase.ironwood)
      coinbaseIronwoodNullifiers ∧
    SourceBlockPoolPrefix state.profile (state.height + 1)
      (sourceCoinbaseFold state coinbase coinbaseTable coinbaseAmount coinbaseOrchardNullifiers
        coinbaseIronwoodNullifiers) ∧
    SourceOrdinaries state (state.height + 1)
      (sourceCoinbaseFold state coinbase coinbaseTable coinbaseAmount coinbaseOrchardNullifiers
        coinbaseIronwoodNullifiers)
      ordinary folded ∧
    prepared.candidateUtxos = folded.utxos ∧ prepared.candidateSproutNullifiers = folded.sproutNullifiers ∧
    prepared.candidateSaplingNullifiers = folded.saplingNullifiers ∧
    prepared.candidateOrchardNullifiers = folded.orchardNullifiers ∧
      prepared.candidateIronwoodNullifiers = folded.ironwoodNullifiers ∧
      prepared.scriptContexts = folded.contextsRev.reverse ∧
      prepared.feeTotal = folded.fees ∧ prepared.sproutDelta = folded.sproutValueDelta ∧
      prepared.saplingDelta = folded.saplingValueDelta ∧ prepared.orchardDelta = folded.orchardValueDelta ∧
      prepared.ironwoodDelta = folded.ironwoodValueDelta ∧
      prepared.transparentDelta = folded.transparentValueDelta ∧
      prepared.sproutCommitments = (semanticAllJoinSplits block.transactions).length * 2 ∧
      prepared.saplingCommitments = (block.transactions.map fun tx => tx.saplingCommitments.length).sum ∧
      prepared.orchardCommitments =
        (block.transactions.map fun tx => Zcash.Pools.Orchard.Historical.actionCount tx.orchard).sum ∧
      prepared.ironwoodCommitments =
        (block.transactions.map fun tx => Zcash.Pools.Orchard.Historical.actionCount tx.ironwood).sum

/-- BIP30 protects the entire transaction-hash key range, not just output
zero or the new transaction's number of outputs. -/
def SourceVacantTransactions (table : UtxoTable) (transactions : List Transaction) : Prop :=
  ∀ transaction ∈ transactions, ∀ index : UInt32,
    table[({ hash := transaction.hash, index } : OutPoint)]? = none

/-- The independent insertions with a vacancy check at each actual insertion.
Skipped outputs advance the index without reserving a map entry. -/
inductive SourceFreshOutputInsertion (transaction : Transaction) (height : Nat) (coinbase : Bool) :
    Nat → UtxoTable → List Output → UtxoTable → Prop where
  | empty (index : Nat) (table : UtxoTable) :
      SourceFreshOutputInsertion transaction height coinbase index table [] table
  | skip {index table output outputs after} :
      ¬ SourceSpendable output →
      SourceFreshOutputInsertion transaction height coinbase (index + 1) table outputs after →
      SourceFreshOutputInsertion transaction height coinbase index table (output :: outputs) after
  | insert {index table output outputs after} (bounded : index < UInt32.size) :
      SourceSpendable output →
      table[({ hash := transaction.hash, index := UInt32.ofNatLT index bounded } : OutPoint)]? = none →
      SourceFreshOutputInsertion transaction height coinbase (index + 1)
        (table.insert { hash := transaction.hash, index := UInt32.ofNatLT index bounded }
          { point := { hash := transaction.hash, index := UInt32.ofNatLT index bounded }, output, originHeight := height, coinbase,
            originVersion := transaction.version }) outputs after →
      SourceFreshOutputInsertion transaction height coinbase index table (output :: outputs) after

def SourceOrdinaryInsertionsFresh (consensus : Consensus) (height : Nat) : UtxoTable → List Transaction → UtxoTable → Prop
  | table, [], after => after = table
  | table, tx :: rest, after =>
      ∃ spent middle prior total flag, SourceResolvedInputs consensus height table tx.inputs spent prior total flag ∧
        SourceFreshOutputInsertion tx height false 0 spent tx.outputs middle ∧
          SourceOrdinaryInsertionsFresh consensus height middle rest after

def SourceNoOutputOverwrite (state : State) (block : Block) (prepared : Prepared) : Prop :=
  ∃ coinbase ordinary coinbaseTable,
    block.transactions = coinbase :: ordinary ∧
    SourceFreshOutputInsertion coinbase (state.height + 1) true 0 state.utxos coinbase.outputs coinbaseTable ∧
    SourceOrdinaryInsertionsFresh (consensus := state.profile.consensus) (state.height + 1)
      coinbaseTable ordinary prepared.candidateUtxos

end Zcash.Validation.Historical
