module

public import Zcash.Header.Offline.Spec
public import Zcash.Pools.Offline.Spec

@[expose] public section

namespace Zcash.Primitives.Offline

open Zcash.Types (Hash32)

/-- Trusted-seed tree material is common operation data, not an aggregate
validation decision. -/
structure NoteSeed where
  frontier : ByteArray
  leafCount : Nat
  root : Hash32

structure HistorySeed where
  cache : ByteArray
  size : Nat
  height : UInt32
  root : Hash32

/-- Parent coordinate data bound into every primitive request and receipt. -/
structure Parent where
  id : Hash32
  height : UInt32
  time : UInt32
  saplingRoot : Hash32
  orchardRoot : Hash32
  ironwoodRoot : Hash32
  historyRoot : Hash32
  deriving DecidableEq, BEq

inductive Pool where
  | transparent | sapling | orchard | ironwood | header | history | authData
  deriving DecidableEq, BEq

inductive Kind where
  | headerHash | equihash | transactionDigests | transactionMerkleRoot
  | transparent | sapling | orchard | ironwood | coinbaseRecovery
  | appendSapling | appendOrchard | appendIronwood | history | authData | blockCommitment
  deriving DecidableEq, BEq

/-- One independently required native operation. -/
structure Job where
  kind : Kind
  transactionIndex : Option UInt32
  pool : Option Pool
  deriving DecidableEq, BEq

/-- Original-input coordinates bound to one operation. Aggregate validation
constructs this value; primitive contracts only consume it. -/
structure Binding where
  profileId : String
  profileDigest : Hash32
  seedId : Hash32
  parent : Parent
  blockId : Hash32
  height : UInt32
  transactionIndex : Option UInt32
  inputIndex : Option UInt32
  pool : Option Pool
  rawBlockSha : Hash32
  rawTransactionSha : Option Hash32
  deriving DecidableEq, BEq

/-- Original bytes and canonical parsing projections. This shared raw input is
not a preparation result or an acceptance decision. -/
structure Input where
  profileId : String
  profileDigest : Hash32
  seedId : Hash32
  rawBlock : ByteArray
  rawBlockSha : Hash32
  transactionRawShas : List Hash32
  transactionAuthDigests : List (Option Hash32)
  blockId : Hash32
  header : Zcash.Header.Offline.Header
  transactions : List Zcash.Pools.Offline.Transaction
  parent : Parent
  parentHeaders : List Zcash.Header.Offline.ParentHeader
  snapshotRows : List Zcash.Pools.Transparent.ReadEntry
  indices : Zcash.Pools.Offline.Indices
  pools : Zcash.Pools.Offline.Pools
  sapling : NoteSeed
  orchard : NoteSeed
  ironwood : NoteSeed
  history : HistorySeed
  receivedAt : Nat

/-- The data a primitive contract needs from a larger validation input. State
preparation, scheduling, and aggregate acceptance are deliberately absent. -/
structure PrimitiveContext where
  profileId : String
  profileDigest : Hash32
  seedId : Hash32
  rawBlock : ByteArray
  rawBlockSha : Hash32
  transactionRawShas : List Hash32
  transactionAuthDigests : List (Option Hash32)
  blockId : Hash32
  header : Zcash.Header.Offline.Header
  transactions : List Zcash.Pools.Offline.Transaction
  parent : Parent
  sapling : NoteSeed
  orchard : NoteSeed
  ironwood : NoteSeed
  history : HistorySeed

@[inline] def primitiveContext (input : Input) : PrimitiveContext := {
  profileId := input.profileId
  profileDigest := input.profileDigest
  seedId := input.seedId
  rawBlock := input.rawBlock
  rawBlockSha := input.rawBlockSha
  transactionRawShas := input.transactionRawShas
  transactionAuthDigests := input.transactionAuthDigests
  blockId := input.blockId
  header := input.header
  transactions := input.transactions
  parent := input.parent
  sapling := input.sapling
  orchard := input.orchard
  ironwood := input.ironwood
  history := input.history
}

@[inline] def nextHeight (parent : Parent) : UInt32 := UInt32.ofNat (parent.height.toNat + 1)

def digestBytes (value : Hash32) : List Nat := Zcash.Header.Offline.littleEndian 32 value.toNat

def saplingCount (transactions : List Zcash.Pools.Offline.Transaction) : Nat :=
  (transactions.map (fun tx => (Zcash.Pools.Offline.saplingSpends tx).length +
    (Zcash.Pools.Offline.saplingCommitments tx).length)).sum

def orchardCount (transactions : List Zcash.Pools.Offline.Transaction) : Nat :=
  (transactions.map (fun tx => Zcash.Pools.Offline.actionCount tx.orchard)).sum

def ironwoodCount (transactions : List Zcash.Pools.Offline.Transaction) : Nat :=
  (transactions.map (fun tx => Zcash.Pools.Offline.actionCount tx.ironwood)).sum

def saplingAppendCount (transactions : List Zcash.Pools.Offline.Transaction) : Nat :=
  (transactions.map (fun tx => (Zcash.Pools.Offline.saplingCommitments tx).length)).sum

/-- Exact operation binding derived from raw input identity and request
coordinates. No aggregate validation state is required to construct it. -/
@[inline] def jobBinding (context : PrimitiveContext) (job : Job) : Binding := {
  profileId := context.profileId
  profileDigest := context.profileDigest
  seedId := context.seedId
  parent := context.parent
  blockId := context.blockId
  height := nextHeight context.parent
  transactionIndex := job.transactionIndex
  inputIndex := none
  pool := job.pool
  rawBlockSha := context.rawBlockSha
  rawTransactionSha := job.transactionIndex.bind (fun index => context.transactionRawShas[index.toNat]?)
}

end Zcash.Primitives.Offline
