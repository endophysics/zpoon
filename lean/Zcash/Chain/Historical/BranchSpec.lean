module

public import Zcash.Validation.Historical.MixedBlockValidationSpec
public import Zcash.Validation.Historical.HistoryChainSpec

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Primitives Zcash.Primitives.Historical

/-- Complete original buffer and local time evidence. On a certified edge
`receivedAt` is the successful validation time, not the reception ordinal. -/
structure Input where
  raw : ByteArray
  receivedAt : Nat
  deriving DecidableEq

/-- Immutable evidence, not a response to an outstanding branch operation.
Reuse requires preparing these exact bytes again and checking the receipt
vector against the new contextual jobs. The historical transport's numeric
request label is not an owner. Live replies use `LiveCompletion` instead. -/
structure Candidate where
  source : Input
  receipts : List Receipt

/-- Internal persistent node. Neither this representation nor its images are
accepted as an external undo or forward instruction. -/
structure Edge where
  issued : Nat
  source : Input
  before : State
  result : MixedBlockValidation.Accepted

def Edge.after (e : Edge) : State := e.result.after

/-- Newest first. The list spine and unaffected map subtrees are shared. -/
structure Path where
  state : State
  records : List Edge

open CheckedHistory (AcceptedOccurrence PoolRoots)

def occurrence (e : Edge) : AcceptedOccurrence :=
  ⟨e.source.raw, e.result.commitments.projection.block, e.before.height + 1, PoolRoots.ofState e.after⟩

def occurrences (path : Path) : List AcceptedOccurrence := path.records.reverse.map occurrence

structure Controller where
  active : Path
  generation : Nat

def SourceEdge (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation) (e : Edge) : Prop :=
  MixedBlockValidation.Source sha hash e.before ⟨e.source.raw, 0, e.source.raw.size⟩ e.source.receivedAt e.result

/-- Decomposition by the actual occurrences; no lookup by a digest of a state.
The suffix is chronological, while the retained chain is newest first. -/
inductive Suffix : Path → List Edge → Path → Prop where
  | here : Suffix base [] base
  | next : Suffix base earlier parent →
      Suffix base (earlier ++ [⟨issued, source, parent.state, result⟩])
        ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩

end Zcash.Chain.Historical.Branch
