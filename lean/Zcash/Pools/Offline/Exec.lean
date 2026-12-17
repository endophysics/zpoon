module

public import Zcash.Pools.Offline.Spec
public import Zcash.Pools.Transparent.Offline.Exec

@[expose] public section

namespace Zcash.Pools.Offline

inductive Error where
  | shape
  | coinbase
  | ordinaryInput
  | timing
  | unknownAnchor
  | duplicateNullifier
  | amountRange
  | transparent (error : Zcash.Pools.Transparent.Offline.Error)
  deriving DecidableEq, BEq

/-- Insert every nullifier once, preserving separate pool namespaces. -/
def addNullifiers (before : DigestSet) : List Zcash.Types.Hash32 → Except Error DigestSet
  | [] => .ok before
  | nullifier :: nullifiers => do
      if before[nullifier.toNat]? ≠ none then .error .duplicateNullifier
      addNullifiers (before.insert nullifier.toNat ()) nullifiers

/-- Root membership is checked against unchanged prior-block anchor sets. -/
def updateMembership (before : Indices) (tx : Transaction) : Except Error Indices := do
  if ¬ KnownAnchors before.sapling.anchors ((saplingSpends tx).map Sapling.Spend.anchor) then
    .error .unknownAnchor
  if ¬ KnownActionAnchor before.orchard.anchors tx.orchard then .error .unknownAnchor
  if ¬ KnownActionAnchor before.ironwood.anchors tx.ironwood then .error .unknownAnchor
  let sapling ← addNullifiers before.sapling.nullifiers ((saplingSpends tx).map Sapling.Spend.nullifier)
  let orchard ← addNullifiers before.orchard.nullifiers (actionNullifiers tx.orchard)
  let ironwood ← addNullifiers before.ironwood.nullifiers (actionNullifiers tx.ironwood)
  pure {
    sapling := { anchors := before.sapling.anchors, nullifiers := sapling }
    orchard := { anchors := before.orchard.anchors, nullifiers := orchard }
    ironwood := { anchors := before.ironwood.anchors, nullifiers := ironwood }
  }

/-- Accumulate transaction value balances in the actual source order, retaining
all signed per-pool prefix checks before the final chain-state addition. -/
def sumPools (before : Pools) (inputTotal outputTotal : Int) (tx : Transaction) : Except Error Pools := do
  let after : Pools := {
    transparent := before.transparent + (inputTotal - outputTotal)
    sprout := before.sprout
    sapling := before.sapling + saplingBalance tx
    orchard := before.orchard + actionBalance tx.orchard
    deferred := before.deferred
    ironwood := before.ironwood + actionBalance tx.ironwood
    nsm := before.nsm
  }
  if ¬ PoolRange true after then .error .amountRange
  pure after

/-- Ordinary transactions use already checked input/output totals for both fee
and block-pool accounting; there is no second UTXO/output summation. -/
def prepareOrdinary (height time : UInt32) (owners : Std.TreeMap Nat Nat) (index : Nat)
    (before : FoldState) (tx : Transaction) : Except Error FoldState := do
  if ¬ Shape tx then .error .shape
  if ¬ OrdinaryInputs tx.core.inputs then .error .ordinaryInput
  if ¬ Timing false height time tx then .error .timing
  let resolved ← (Zcash.Pools.Transparent.Offline.prepareTransaction {
    height := height.toNat
    maturity := Zcash.Network.Offline.coinbaseMaturity
    allowUnshieldedCoinbase := Zcash.Network.Offline.allowUnshieldedCoinbaseSpends
    hasTransparentOutputs := !tx.core.outputs.isEmpty
    transactionIndex := index
    blockOutputOwners := owners
  } tx.core.id tx.core.inputs tx.core.outputs (flow tx) before.utxo).mapError Error.transparent
  let indices ← updateMembership before.indices tx
  let sums ← sumPools before.sums resolved.inputTotal resolved.outputTotal tx
  let fees := before.fees + resolved.fee
  if ¬ Zcash.Accounting.ValidAmount false fees then .error .amountRange
  pure {
    utxo := resolved.state
    indices
    sums
    fees
    contextsRev := { txIndex := UInt32.ofNat index, previousOutputs := resolved.previousOutputs } :: before.contextsRev
  }

/-- Tail-recursive block processing retains sequential same-block spend order. -/
def prepareOrdinaryTransactions (height time : UInt32) (owners : Std.TreeMap Nat Nat)
    (index : Nat) (before : FoldState) : List Transaction → Except Error FoldState
  | [] => .ok before
  | tx :: transactions => do
      let middle ← prepareOrdinary height time owners index before tx
      prepareOrdinaryTransactions height time owners (index + 1) middle transactions

structure PreparedCoinbase where
  state : FoldState
  transparentTotal : Int
  outputValue : Int

/-- Coinbase outputs have the same membership, accounting, and cryptographic
obligations as ordinary outputs, but never consume an ordinary UTXO. -/
def prepareCoinbase (height time : UInt32) (before : FoldState) (tx : Transaction) :
    Except Error PreparedCoinbase := do
  if ¬ Shape tx then .error .shape
  if ¬ CoinbaseForm height tx then .error .coinbase
  if ¬ Timing true height time tx then .error .timing
  let outputTotal ← (Zcash.Pools.Transparent.Offline.outputTotal tx.core.outputs).mapError Error.transparent
  let outputValue := outputTotal - saplingBalance tx - actionBalance tx.orchard - actionBalance tx.ironwood
  if ¬ CoinbaseNumbers outputTotal tx outputValue then .error .amountRange
  let utxo ← (Zcash.Pools.Transparent.Offline.createOutputs height true tx.core.id 0 before.utxo tx.core.outputs).mapError Error.transparent
  let indices ← updateMembership before.indices tx
  let sums ← sumPools before.sums 0 outputTotal tx
  pure {
    state := {
      utxo
      indices
      sums
      fees := before.fees
      contextsRev := before.contextsRev
    }
    transparentTotal := outputTotal
    outputValue
  }

end Zcash.Pools.Offline
