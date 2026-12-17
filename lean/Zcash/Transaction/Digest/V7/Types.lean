module

public import Zcash.Transaction.V7.Transparent.ProjectionSpec
public import Zcash.Transaction.V7.Shielded.ProjectionSpec
public import Zcash.Transaction.V7.Coinbase.Spec
public import Zcash.Primitives.Blake2b256.Spec

@[expose] public section

namespace Zcash.Transaction.Digest.V7
open Zcash.Transaction.V7 Zcash.Types Zcash.Encoding.Fields

/-- One envelope, with original owners retained for indexed site selection. -/
structure Joined where
  envelope : Envelope.View
  transparent : Option Transparent.Owned
  coinbase : Option Coinbase.View
  shielded : Shielded.Projection

structure TransparentFields where
  inputs : List Transparent.Input
  outputs : List Transparent.LegacyOutput
  pqInputs : List Transparent.Input
  pqOutputs : List Transparent.PQOutput
  lockTime : Option UInt32

structure CoinbaseFields where
  height : Nat
  subsidy : Int
  deposits : List (Nat × Int)
  minerData : ByteArray
  signals : List (Nat × Nat)
  pollDigest : Option ByteArray

inductive Effect where
  | transparent (fields : TransparentFields)
  | coinbase (fields : CoinbaseFields)
  | sapling (spends : List Zcash.Pools.Sapling.WireV5.Spend.Value)
      (outputs : List Zcash.Pools.Sapling.WireV5.Output.Value)
  | protocol (pool : Shielded.Pool) (actions : List Zcash.Pools.Orchard.WireV5.Action.Value) (flags : UInt8)

inductive Authorization where
  | transparent (fields : Transparent.Auth ByteArray)
  | sapling (fields : Shielded.Sapling.Auth ByteArray)
  | protocol (pool : Shielded.Pool) (fields : Shielded.Protocol.Auth ByteArray)

structure Effects where
  header : Envelope.Header
  deltas : List (Envelope.Entry Int)
  bundles : List (Envelope.Entry Effect)

structure Fields where
  effects : Effects
  auths : List (Envelope.Entry Authorization)

structure LegacySpentCoin where
  outpoint : OutPoint
  output : Transparent.LegacyOutput
  deriving DecidableEq

structure PQSpentCoin where
  outpoint : OutPoint
  output : Transparent.PQOutput
  deriving DecidableEq

/-- Occurrence is a caller tag, not a proof of block membership. -/
structure Coins where
  occurrence : Nat
  legacy : List LegacySpentCoin
  pq : List PQSpentCoin
  deriving DecidableEq

inductive Kind where
  | legacy | pq | spend | action | binding
  deriving DecidableEq, Repr

structure SiteId where
  key : Envelope.Key
  kind : Kind
  index : Option Nat
  deriving DecidableEq

structure Site where
  id : SiteId
  info : ByteArray
  deriving DecidableEq

structure Signing where
  site : Site
  context : ByteArray
  deriving DecidableEq

inductive Selection where
  | all
  | one (site : SiteId)
  | demand (site : SiteId) (signature : ByteArray)
  deriving DecidableEq

inductive SignError where
  | coins | site | metadata | overflow | suffix
  deriving DecidableEq, Repr

inductive SourceError where
  | envelope | unsupported (key : Envelope.Key) | payload | budget
  deriving DecidableEq

end Zcash.Transaction.Digest.V7
