module

public import Zcash.Pools.Transparent.Offline.Spec
public import Zcash.Header.Offline.Spec
public import Zcash.Accounting.Spec
public import Zcash.Accounting.Offline
public import Zcash.Pools.Sapling
public import Zcash.Pools.Orchard.Spec
public import Zcash.Pools.Ironwood

@[expose] public section

namespace Zcash.Pools.Offline

open Zcash.Pools.Transparent (Output TxInput SpendContext)
open Zcash.Types (Hash32)

/-- SDK projection is a separately declared canonical parsing boundary. Original
wire/auth bytes remain in `core.raw`; no projection field is a validity verdict. -/
structure Transaction where
  core : Zcash.Pools.Transparent.Transaction
  sapling : Option Sapling.Bundle
  orchard : Option Actions.Bundle
  ironwood : Option Actions.Bundle
  deriving DecidableEq, BEq

def saplingSpends (tx : Transaction) : List Sapling.Spend :=
  (tx.sapling.map Sapling.Bundle.spends).getD []

def saplingCommitments (tx : Transaction) : List Hash32 :=
  (tx.sapling.map Sapling.Bundle.commitments).getD []

def actionCount (bundle : Option Actions.Bundle) : Nat :=
  (bundle.map (fun value => value.nullifiers.length)).getD 0

def actionNullifiers (bundle : Option Actions.Bundle) : List Hash32 :=
  (bundle.map Actions.Bundle.nullifiers).getD []

def actionCommitments (bundle : Option Actions.Bundle) : List Hash32 :=
  (bundle.map Actions.Bundle.commitments).getD []

def saplingBalance (tx : Transaction) : Int := (tx.sapling.map Sapling.Bundle.balance).getD 0

def actionBalance (bundle : Option Actions.Bundle) : Int := (bundle.map Actions.Bundle.balance).getD 0

def flow (tx : Transaction) : Zcash.Pools.Transparent.Offline.ShieldedFlow :=
  { sapling := saplingBalance tx, orchard := actionBalance tx.orchard, ironwood := actionBalance tx.ironwood }

/-- Version/group-ID byte validity is owned by canonical SDK parsing; the NU7
version/branch and all semantic bundle restrictions are owned here. -/
def Shape (tx : Transaction) : Prop :=
  (tx.core.version = 5 ∨ tx.core.version = 6) ∧ tx.core.branch = 0x77190ad9 ∧
    tx.core.sproutCount = 0 ∧
      tx.core.saplingSpendCount.toNat = (saplingSpends tx).length ∧
        tx.core.saplingOutputCount.toNat = (saplingCommitments tx).length ∧
          tx.core.orchardActionCount.toNat = actionCount tx.orchard ∧
            tx.core.ironwoodActionCount.toNat = actionCount tx.ironwood ∧
              tx.core.saplingBalance = saplingBalance tx ∧
                tx.core.orchardBalance = actionBalance tx.orchard ∧
                  tx.core.ironwoodBalance = actionBalance tx.ironwood ∧
                    (tx.core.version = 5 → tx.ironwood = none) ∧
                      Orchard.OfflineShape tx.orchard ∧ Ironwood.OfflineShape tx.ironwood ∧
                        Zcash.Accounting.ValidAmount true (saplingBalance tx) ∧
                          0 ≤ actionBalance tx.orchard ∧
                            (tx.core.inputs ≠ [] ∨ saplingSpends tx ≠ [] ∨
                              Actions.HasInputs tx.orchard ∨ Actions.HasInputs tx.ironwood) ∧
                              (tx.core.outputs ≠ [] ∨ saplingCommitments tx ≠ [] ∨
                                Actions.HasOutputs tx.orchard ∨ Actions.HasOutputs tx.ironwood)

instance (tx : Transaction) : Decidable (Shape tx) := by
  unfold Shape
  infer_instance

/-- Coinbase identity is exact; ordinary transactions have no null/coinbase input. -/
def Coinbase (height : UInt32) (tx : Transaction) : Prop :=
  ∃ input, tx.core.inputs = [input] ∧ input.point.isNull = true ∧
    input.coinbaseHeight = some height ∧ saplingSpends tx = [] ∧ tx.orchard = none ∧
      (match tx.ironwood with | none => True | some bundle => ¬ Actions.spendsEnabled bundle)

/-- Total formulation avoids an unbounded existential in executable classification. -/
def CoinbaseForm (height : UInt32) (tx : Transaction) : Prop :=
  match tx.core.inputs with
  | [input] => input.point.isNull = true ∧ input.coinbaseHeight = some height ∧
      saplingSpends tx = [] ∧ tx.orchard = none ∧
        (match tx.ironwood with | none => True | some bundle => ¬ Actions.spendsEnabled bundle)
  | _ => False

instance (height : UInt32) (tx : Transaction) : Decidable (CoinbaseForm height tx) := by
  unfold CoinbaseForm
  split <;> try infer_instance
  split <;> infer_instance

def OrdinaryInputs : List TxInput → Prop
  | [] => True
  | input :: inputs => input.point.isNull = false ∧ input.coinbaseHeight = none ∧ OrdinaryInputs inputs

instance ordinaryInputsDecidable : (inputs : List TxInput) → Decidable (OrdinaryInputs inputs)
  | [] => inferInstanceAs (Decidable True)
  | input :: inputs =>
      letI := ordinaryInputsDecidable inputs
      inferInstanceAs (Decidable
        (input.point.isNull = false ∧ input.coinbaseHeight = none ∧ OrdinaryInputs inputs))

/-- Lock-time uses the candidate block's time, not median time. Final sequences
bypass it; ordinary expiry zero is unbounded but nonzero expiry is inclusive. -/
def Timing (coinbase : Bool) (height time : UInt32) (tx : Transaction) : Prop :=
  ((tx.core.inputs.all (fun input => input.sequence == 0xffffffff)) = true ∨
    tx.core.lockTime = 0 ∨
      (if tx.core.lockTime.toNat < 500000000 then tx.core.lockTime.toNat < height.toNat
       else tx.core.lockTime.toNat < time.toNat)) ∧
    (if coinbase then tx.core.expiry = height
     else tx.core.expiry.toNat ≤ 499999999 ∧
       (tx.core.expiry = 0 ∨ height.toNat ≤ tx.core.expiry.toNat))

instance (coinbase : Bool) (height time : UInt32) (tx : Transaction) :
    Decidable (Timing coinbase height time tx) := by
  unfold Timing
  infer_instance

abbrev DigestSet := Std.TreeMap Nat Unit

structure PoolIndex where
  anchors : DigestSet
  nullifiers : DigestSet

structure Indices where
  sapling : PoolIndex
  orchard : PoolIndex
  ironwood : PoolIndex

/-- Anchor membership is always against prior-block final treestates. -/
def KnownAnchors (anchors : DigestSet) : List Hash32 → Prop
  | [] => True
  | root :: roots => anchors[root.toNat]? = some () ∧ KnownAnchors anchors roots

instance knownAnchorsDecidable (anchors : DigestSet) :
    (roots : List Hash32) → Decidable (KnownAnchors anchors roots)
  | [] => inferInstanceAs (Decidable True)
  | root :: roots =>
      letI := knownAnchorsDecidable anchors roots
      inferInstanceAs (Decidable (anchors[root.toNat]? = some () ∧ KnownAnchors anchors roots))

def KnownActionAnchor (anchors : DigestSet) : Option Actions.Bundle → Prop
  | none => True
  | some bundle => anchors[bundle.anchor.toNat]? = some ()

instance (anchors : DigestSet) (bundle : Option Actions.Bundle) : Decidable (KnownActionAnchor anchors bundle) := by
  unfold KnownActionAnchor
  split <;> infer_instance

/-- All action nullifiers are recorded even when enableSpends is false, matching
pinned Zebra's accessors. Pool separation is explicit in the three indices. -/
inductive FreshNullifiers : DigestSet → List Hash32 → DigestSet → Prop where
  | nil (set : DigestSet) : FreshNullifiers set [] set
  | cons {before after : DigestSet} {nullifier : Hash32} {nullifiers : List Hash32} :
      before[nullifier.toNat]? = none →
        FreshNullifiers (before.insert nullifier.toNat ()) nullifiers after →
          FreshNullifiers before (nullifier :: nullifiers) after

def Membership (before after : Indices) (tx : Transaction) : Prop :=
  KnownAnchors before.sapling.anchors ((saplingSpends tx).map Sapling.Spend.anchor) ∧
    KnownActionAnchor before.orchard.anchors tx.orchard ∧
      KnownActionAnchor before.ironwood.anchors tx.ironwood ∧
        FreshNullifiers before.sapling.nullifiers ((saplingSpends tx).map Sapling.Spend.nullifier) after.sapling.nullifiers ∧
          FreshNullifiers before.orchard.nullifiers (actionNullifiers tx.orchard) after.orchard.nullifiers ∧
            FreshNullifiers before.ironwood.nullifiers (actionNullifiers tx.ironwood) after.ironwood.nullifiers ∧
              after.sapling.anchors = before.sapling.anchors ∧
                after.orchard.anchors = before.orchard.anchors ∧
                  after.ironwood.anchors = before.ironwood.anchors

/-- NSM is a separate reserve and is excluded from the issued monetary-base sum. -/
structure Pools where
  transparent : Int
  sprout : Int
  sapling : Int
  orchard : Int
  deferred : Int
  ironwood : Int
  nsm : Int
  deriving DecidableEq, BEq

def zeroPools : Pools := ⟨0, 0, 0, 0, 0, 0, 0⟩

def PoolRange (signed : Bool) (pools : Pools) : Prop :=
  Zcash.Accounting.ValidAmount signed pools.transparent ∧ Zcash.Accounting.ValidAmount signed pools.sprout ∧
    Zcash.Accounting.ValidAmount signed pools.sapling ∧ Zcash.Accounting.ValidAmount signed pools.orchard ∧
      Zcash.Accounting.ValidAmount signed pools.deferred ∧ Zcash.Accounting.ValidAmount signed pools.ironwood ∧
        Zcash.Accounting.ValidAmount signed pools.nsm

instance (signed : Bool) (pools : Pools) : Decidable (PoolRange signed pools) := by
  unfold PoolRange
  infer_instance

def issuedTotal (pools : Pools) : Int :=
  pools.transparent + pools.sprout + pools.sapling + pools.orchard + pools.deferred + pools.ironwood

def ValidPools (pools : Pools) : Prop :=
  PoolRange false pools ∧ Zcash.Accounting.ValidAmount false (issuedTotal pools)

instance (pools : Pools) : Decidable (ValidPools pools) := by
  unfold ValidPools
  infer_instance

/-- One prefix of Zebra's ordered sum of transaction value balances. The sign is
reversed only after the complete block sum; every per-pool prefix is checked. -/
def PoolSumStep (before after : Pools) (inputTotal outputTotal : Int) (tx : Transaction) : Prop :=
  PoolRange true after ∧ after = {
    transparent := before.transparent + (inputTotal - outputTotal)
    sprout := before.sprout
    sapling := before.sapling + saplingBalance tx
    orchard := before.orchard + actionBalance tx.orchard
    deferred := before.deferred
    ironwood := before.ironwood + actionBalance tx.ironwood
    nsm := before.nsm
  }

def childPools (height : Nat) (parent sums : Pools) (fees : Int) : Pools := {
  transparent := parent.transparent - sums.transparent
  sprout := parent.sprout - sums.sprout
  sapling := parent.sapling - sums.sapling
  orchard := parent.orchard - sums.orchard
  deferred := parent.deferred
  ironwood := parent.ironwood - sums.ironwood
  nsm := (Zcash.Accounting.Offline.expectedNsmAfter height parent.nsm.toNat fees.toNat : Nat)
}

/-- Context needed by the independent ordered coinbase accounting trace. -/
def accountingInput (height : UInt32) (fees : Int) (parentNsm : Nat) (coinbase : Transaction) :
    Zcash.Accounting.AccountingInput := {
  network := 0
  height
  fees
  subsidy := (Zcash.Accounting.Offline.expectedBlockSubsidy height.toNat parentNsm : Nat)
  deferred := 0
  transparent := coinbase.core.outputs.map Output.value
  sapling := saplingBalance coinbase
  orchard := actionBalance coinbase.orchard
  ironwood := actionBalance coinbase.ironwood
}

structure FoldState where
  utxo : Zcash.Pools.Transparent.Offline.State
  indices : Indices
  sums : Pools
  fees : Int
  contextsRev : List SpendContext

/-- The ordinary transaction step combines independent relations, not a success
flag from either the UTXO checker or a whole foreign transaction validator. -/
def OrdinaryStep (height time : UInt32) (owners : Std.TreeMap Nat Nat) (index : Nat)
    (before after : FoldState) (tx : Transaction) : Prop :=
  Shape tx ∧ OrdinaryInputs tx.core.inputs ∧ Timing false height time tx ∧
    ∃ previous fee inputTotal outputTotal,
      Zcash.Pools.Transparent.Offline.Transaction {
        height := height.toNat, maturity := Zcash.Network.Offline.coinbaseMaturity, allowUnshieldedCoinbase := Zcash.Network.Offline.allowUnshieldedCoinbaseSpends
        hasTransparentOutputs := !tx.core.outputs.isEmpty
        transactionIndex := index, blockOutputOwners := owners
      } tx.core.id tx.core.inputs tx.core.outputs (flow tx) before.utxo after.utxo previous fee inputTotal outputTotal ∧
        Membership before.indices after.indices tx ∧
          PoolSumStep before.sums after.sums inputTotal outputTotal tx ∧
                Zcash.Accounting.ValidAmount false (before.fees + fee) ∧ after.fees = before.fees + fee ∧
                  after.contextsRev = { txIndex := UInt32.ofNat index, previousOutputs := previous } :: before.contextsRev

inductive OrdinaryTransactions (height time : UInt32) (owners : Std.TreeMap Nat Nat) :
    Nat → FoldState → List Transaction → FoldState → Prop where
  | nil (index : Nat) (state : FoldState) : OrdinaryTransactions height time owners index state [] state
  | cons {index : Nat} {before middle after : FoldState} {tx : Transaction} {transactions : List Transaction} :
      OrdinaryStep height time owners index before middle tx →
        OrdinaryTransactions height time owners (index + 1) middle transactions after →
          OrdinaryTransactions height time owners index before (tx :: transactions) after

/-- Coinbase arithmetic retains each signed source prefix before reward equality
is checked. The fixed profile has no deferred contribution. -/
def CoinbaseNumbers (transparentTotal : Int) (tx : Transaction) (value : Int) : Prop :=
  Zcash.Accounting.ValidAmount true transparentTotal ∧
    Zcash.Accounting.ValidAmount true (saplingBalance tx) ∧
      Zcash.Accounting.ValidAmount true (actionBalance tx.orchard) ∧
        Zcash.Accounting.ValidAmount true (actionBalance tx.ironwood) ∧
          Zcash.Accounting.ValidAmount true (transparentTotal - saplingBalance tx) ∧
            Zcash.Accounting.ValidAmount true (transparentTotal - saplingBalance tx - actionBalance tx.orchard) ∧
              Zcash.Accounting.ValidAmount true
                (transparentTotal - saplingBalance tx - actionBalance tx.orchard - actionBalance tx.ironwood) ∧
                value = transparentTotal - saplingBalance tx - actionBalance tx.orchard - actionBalance tx.ironwood

instance (transparentTotal : Int) (tx : Transaction) (value : Int) :
    Decidable (CoinbaseNumbers transparentTotal tx value) := by
  unfold CoinbaseNumbers
  infer_instance

/-- Complete coinbase state/value trace, independent of executable return values. -/
def CoinbaseStep (height time : UInt32) (before after : FoldState) (tx : Transaction)
    (transparentTotal outputValue : Int) : Prop :=
  Shape tx ∧ Coinbase height tx ∧ Timing true height time tx ∧
    Zcash.Pools.Transparent.OutputPrefixTotal 0 tx.core.outputs transparentTotal ∧
      CoinbaseNumbers transparentTotal tx outputValue ∧
        Zcash.Pools.Transparent.Offline.Creates height true tx.core.id 0 before.utxo tx.core.outputs after.utxo ∧
          Membership before.indices after.indices tx ∧
            PoolSumStep before.sums after.sums 0 transparentTotal tx ∧
              after.fees = before.fees ∧ after.contextsRev = before.contextsRev

end Zcash.Pools.Offline
