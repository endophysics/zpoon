module

public import Zcash.Chain.Historical.PoolLedgerSpec

@[expose] public section

namespace Zcash.Chain.Historical.Seed

open Zcash.Types Zcash.Network.Historical Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Pools.Orchard.Historical (balance)

/-- One occurrence, including the original bytes and the complete checked preparation. -/
structure Entry where
  raw : ByteArray
  receivedAt : Nat
  before : State
  block : Block
  prepared : Prepared
  receipts : List Receipt
  after : State

def Entry.claim (e : Entry) : Int :=
  ((e.block.transactions.take 1).map fun tx =>
    (tx.outputs.map Output.value).sum - tx.saplingBalance - balance tx.orchard - balance tx.ironwood).sum

def Entry.loss (e : Entry) : Int :=
  e.prepared.totalSubsidy + sourceMinerFees e.before.profile.consensus
    (e.before.height + 1) e.prepared.feeTotal - e.claim - e.prepared.deferredNetChange

def losses (xs : List Entry) : List Int := xs.map Entry.loss

def Origin (s : State) : Prop := ∃ p b, GenesisOrigin p b s

/-- Ordered occurrence trace; entries are connected by their complete states. -/
inductive Trace : State → List Entry → State → Prop where
  | nil (s : State) : Trace s [] s
  | snoc {start before : State} {xs : List Entry} (e : Entry) :
      Trace start xs before → e.before = before →
      SourcePreparedStep e.before e.block e.receivedAt e.prepared e.receipts e.after →
      Trace start (xs ++ [e]) e.after

/-- The actual original genesis and every original projected/native edge. -/
inductive SourceTrace (primitives : HistoricalPrimitives) : State → List Entry → State → Prop where
  | genesis (raw : ByteArray) (profile : Profile) (block : Block) (receipt : Receipt) (state : State) :
      GenesisOrigin profile block state → FaithfulBlockProjection primitives raw block →
      SourceHeaderPrimitive primitives (genesisNativeContext raw profile block) receipt →
      SourceTrace primitives state [] state
  | snoc {start before : State} {xs : List Entry} (e : Entry) :
      SourceTrace primitives start xs before → e.before = before →
      FaithfulBlockProjection primitives e.raw e.block →
      SourcePreparedStep e.before e.block e.receivedAt e.prepared e.receipts e.after →
      ExactNativeMeanings primitives (nextNativeContext e.raw e.before e.block e.prepared.era)
        e.prepared e.prepared.jobs e.receipts →
      SourceTrace primitives start (xs ++ [e]) e.after

end Zcash.Chain.Historical.Seed
