module

public import Zcash.Header.Offline.Spec
public import Zcash.Pools.Offline.Spec
public import Zcash.Primitives.Offline.Types

@[expose] public section

namespace Zcash.Validation.Offline

open Zcash.Pools.Transparent (ReadEntry UtxoTable Output)
open Zcash.Types (Hash32)
open Zcash.Primitives.Offline

@[inline] def height (input : Input) : UInt32 := nextHeight input.parent

/-- Resource/source domains are separate from a completed consensus rejection. -/
def Supported (input : Input) : Prop :=
  input.profileId = Zcash.Network.Offline.profileId ∧
    input.parent.height.toNat < Zcash.Network.Offline.maximumHeight ∧
      Zcash.Network.Offline.activationHeight .nu7 ≤ input.parent.height.toNat + 1

instance (input : Input) : Decidable (Supported input) := by
  unfold Supported
  infer_instance

/-- A complete trusted initial snapshot is interpreted as a finite UTXO map.
Codec/seed binding establishes completeness, not an invented omitted-row proof. -/
def SeedCoherent (input : Input) : Prop :=
  Zcash.Pools.Offline.ValidPools input.pools ∧
    input.sapling.root = input.parent.saplingRoot ∧
      input.orchard.root = input.parent.orchardRoot ∧
        input.ironwood.root = input.parent.ironwoodRoot ∧
          input.history.root = input.parent.historyRoot ∧ input.history.height = input.parent.height ∧
            input.sapling.leafCount ≤ 4294967296 ∧ input.orchard.leafCount ≤ 4294967296 ∧
              input.ironwood.leafCount ≤ 4294967296 ∧
                input.transactionRawShas.length = input.transactions.length ∧
                  input.transactionAuthDigests.length = input.transactions.length ∧
                  (if input.parent.height.toNat < Zcash.Network.Offline.activationHeight .nu7 then
                    input.pools.nsm = 0 else True)

instance (input : Input) : Decidable (SeedCoherent input) := by
  unfold SeedCoherent
  infer_instance


/-- NU7's actual per-pool and global budgets and complete tree capacity rules. -/
def BlockShape (input : Input) : Prop :=
  input.transactions ≠ [] ∧ input.rawBlock.size ≤ 2000000 ∧
    saplingCount input.transactions ≤ 300 ∧ orchardCount input.transactions ≤ 330 ∧
      ironwoodCount input.transactions ≤ 330 ∧
        saplingCount input.transactions + orchardCount input.transactions + ironwoodCount input.transactions ≤ 330 ∧
          input.sapling.leafCount + saplingAppendCount input.transactions ≤ 4294967296 ∧
            input.orchard.leafCount + orchardCount input.transactions ≤ 4294967296 ∧
              input.ironwood.leafCount + ironwoodCount input.transactions ≤ 4294967296

instance (input : Input) : Decidable (BlockShape input) := by
  unfold BlockShape
  infer_instance

/-- Pure indexing operations enumerate original output positions. They do not
make any transaction-validity decision or assume hash injectivity. -/
def ownerOutputs (transactionId : Hash32) (owner index : Nat) (table : Std.TreeMap Nat Nat) :
    List Output → Std.TreeMap Nat Nat
  | [] => table
  | _ :: outputs => ownerOutputs transactionId owner (index + 1)
      (table.insert (Zcash.Pools.Transparent.Offline.OutputPoint transactionId index).key owner) outputs

def ownersFrom (index : Nat) (table : Std.TreeMap Nat Nat) :
    List Zcash.Pools.Offline.Transaction → Std.TreeMap Nat Nat
  | [] => table
  | tx :: transactions => ownersFrom (index + 1)
      (ownerOutputs tx.core.id index 0 table tx.core.outputs) transactions

def outputOwners (input : Input) : Std.TreeMap Nat Nat := ownersFrom 0 ∅ input.transactions

/-- Extend a *complete* snapshot with explicit authenticated absences only for
points not in its finite unspent set. Present source values are never overwritten. -/
def ensurePoint (table : UtxoTable) (point : Zcash.Types.OutPoint) : UtxoTable :=
  match table[point.key]? with
  | none => table.insert point.key { point, value := none }
  | some _ => table

def outputFootprint (id : Hash32) (index : Nat) (table : UtxoTable) : List Output → UtxoTable
  | [] => table
  | _ :: outputs => outputFootprint id (index + 1)
      (ensurePoint table (Zcash.Pools.Transparent.Offline.OutputPoint id index)) outputs

def inputFootprint (table : UtxoTable) : List Zcash.Pools.Transparent.TxInput → UtxoTable
  | [] => table
  | input :: inputs => inputFootprint (ensurePoint table input.point) inputs

def footprint (table : UtxoTable) : List Zcash.Pools.Offline.Transaction → UtxoTable
  | [] => table
  | tx :: transactions => footprint
      (outputFootprint tx.core.id 0 (inputFootprint table tx.core.inputs) tx.core.outputs) transactions

structure Prepared where
  finalState : Zcash.Pools.Offline.FoldState
  coinbaseTransparent : Int
  coinbaseValue : Int
  childPools : Zcash.Pools.Offline.Pools

/-- Independent complete state preparation: full input/value/journal relations,
all prior anchors/nullifiers, dynamic NSM, and the issued monetary-base cap. -/
def StatePreparation (input : Input) (prepared : Prepared) : Prop :=
  Supported input ∧ SeedCoherent input ∧ BlockShape input ∧
    ∃ rows idSet coinbase ordinary afterCoinbase,
      Zcash.Pools.Transparent.Offline.Loads input.parent.height.toNat ∅ input.snapshotRows rows ∧
        Zcash.Pools.Offline.FreshNullifiers ∅ (input.transactions.map (fun tx => tx.core.id)) idSet ∧
          input.transactions = coinbase :: ordinary ∧
            let initial : Zcash.Pools.Offline.FoldState := {
              utxo := { rows := footprint rows input.transactions, spent := ∅, journalRev := [] }
              indices := input.indices
              sums := Zcash.Pools.Offline.zeroPools
              fees := 0
              contextsRev := []
            }
            Zcash.Pools.Offline.CoinbaseStep (height input) (UInt32.ofNat input.header.time) initial afterCoinbase
                coinbase prepared.coinbaseTransparent prepared.coinbaseValue ∧
              Zcash.Pools.Offline.OrdinaryTransactions (height input) (UInt32.ofNat input.header.time) (outputOwners input)
                  1 afterCoinbase ordinary prepared.finalState ∧
                prepared.childPools = Zcash.Pools.Offline.childPools (height input).toNat input.pools
                  prepared.finalState.sums prepared.finalState.fees ∧
                  Zcash.Pools.Offline.ValidPools prepared.childPools ∧
                    Zcash.Accounting.ValidAmount true (prepared.childPools.nsm - input.pools.nsm)


def transactionJobs (index : Nat) (tx : Zcash.Pools.Offline.Transaction) : List Job :=
  [⟨.transactionDigests, some (UInt32.ofNat index), none⟩,
   ⟨.transparent, some (UInt32.ofNat index), some .transparent⟩] ++
    (if index = 0 then [⟨.coinbaseRecovery, some 0, some .transparent⟩] else []) ++
      (if tx.sapling.isSome then [⟨.sapling, some (UInt32.ofNat index), some .sapling⟩] else []) ++
        (if tx.orchard.isSome then [⟨.orchard, some (UInt32.ofNat index), some .orchard⟩] else []) ++
          (if tx.ironwood.isSome then [⟨.ironwood, some (UInt32.ofNat index), some .ironwood⟩] else [])

def transactionJobsFrom (index : Nat) : List Zcash.Pools.Offline.Transaction → List Job
  | [] => []
  | tx :: transactions => transactionJobs index tx ++ transactionJobsFrom (index + 1) transactions

/-- Every required modern primitive is explicit, including empty-tree updates,
all transaction authorizing digests, and full PoW rather than proposal mode. -/
def requiredJobs (input : Input) : List Job :=
  [⟨.headerHash, none, some .header⟩, ⟨.equihash, none, some .header⟩,
   ⟨.transactionMerkleRoot, none, some .header⟩] ++
    transactionJobsFrom 0 input.transactions ++
      [⟨.appendSapling, none, some .sapling⟩, ⟨.appendOrchard, none, some .orchard⟩,
       ⟨.appendIronwood, none, some .ironwood⟩, ⟨.history, none, some .history⟩,
       ⟨.authData, none, some .authData⟩, ⟨.blockCommitment, none, some .header⟩]



end Zcash.Validation.Offline
