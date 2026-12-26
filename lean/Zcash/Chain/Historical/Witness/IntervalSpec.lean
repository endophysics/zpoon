module

public import Zcash.Validation.Historical.ShieldedEvents
public import Zcash.Validation.Historical.HistoryChainSpec

@[expose] public section

namespace Zcash.Chain.Historical.Witness

open Zcash.Types Zcash.Primitives.Historical Zcash.Validation.Historical
open ActionAuthorization (Pool)
open CheckedHistory (AcceptedOccurrence)
open ShieldedEvents (Event blockEvents blockEventsFrom)

/-- Cut `k` is after `k` positive-height accepted occurrences, with genesis
at cut zero. The half-open interval tests original block ordinals, not heights
or roots. Every source event of the owning pool counts. -/
def Absent (pool : Pool) (blocks : List AcceptedOccurrence) (a b : Nat) (key : Hash32) : Prop :=
  a ≤ b ∧ b ≤ blocks.length ∧
    ∀ index occurrence, a ≤ index → index < b → blocks[index]? = some occurrence →
      ∀ event ∈ blockEvents pool occurrence.height occurrence.block, event.action.nullifier ≠ key

/-- A proof-erased absence certificate indexed by the exact occurrence list,
not by a digest of a state, tree, or block. Source acceptance is supplied by
the caller owning that list; a certificate is not remote authentication. -/
structure Certificate (pool : Pool) (blocks : List AcceptedOccurrence) (a b : Nat) (key : Hash32) : Type where
  absent : Absent pool blocks a b key

/-- Positive evidence, including the original block and its own ordered event
coordinates. The block ordinal is relative to the full input history. -/
structure Counterexample (pool : Pool) (blocks : List AcceptedOccurrence) (a b : Nat) (key : Hash32) where
  blockIndex : Nat
  occurrence : AcceptedOccurrence
  event : Event
  lower : a ≤ blockIndex
  upper : blockIndex < b
  atBlock : blocks[blockIndex]? = some occurrence
  inBlock : event ∈ blockEvents pool occurrence.height occurrence.block
  keyEq : event.action.nullifier = key

inductive IntervalResult (pool : Pool) (blocks : List AcceptedOccurrence) (a b : Nat) (key : Hash32) where
  | invalidBounds
  | present (hit : Counterexample pool blocks a b key)
  | absent (cert : Certificate pool blocks a b key)

/-- Raw metadata is never evidence. Rechecking selects an actual source list
and does not accept a cached verdict, event index, or history digest. -/
structure IntervalRequest where
  pool : Pool
  a : Nat
  b : Nat
  key : Hash32

/-- Position in the owning candidate stream of the selected transaction/Action
ordinal. Validity of these input ordinals requires actual source readback. -/
def candidatePosition (pool : Pool) (height : Nat) (block : Block) (transactionIndex actionIndex : Nat) : Nat :=
  (blockEventsFrom pool height 0 (block.transactions.take transactionIndex)).length + actionIndex

/-- Earlier Actions in the actual owning candidate stream, including in the
selected transaction. This is unrelated to the candidate's membership anchor. -/
def precedingCandidate (pool : Pool) (height : Nat) (block : Block) (transactionIndex actionIndex : Nat) : List Event :=
  (blockEvents pool height block).take (candidatePosition pool height block transactionIndex actionIndex)

end Zcash.Chain.Historical.Witness
