module

public import Zcash.Chain.Historical.BranchJournal
public import Zcash.Chain.Historical.PreferenceSpec
public import Zcash.Chain.Historical.WorkSpec

@[expose] public section

namespace Zcash.Chain.Historical.Selection

open Branch Zcash.Validation.Historical

/-- The selected hash at an activation height is a trust input. A missing
required assumption is distinct from an explicitly unanchored research run. -/
inductive Anchor where
  | research
  | missing
  | settled (height : Nat) (block : String)
  deriving DecidableEq

structure Limits where
  anchor : Anchor
  retainedFrom : Nat
  maxUndo : Option Nat
  deriving DecidableEq

/-- Zero identifies the checked prefix where local observation started. Every
positive ordinal identifies a child of one previously observed occurrence.
The header time, timing evidence and validation jobs do not order siblings. -/
structure Notice where
  parent : Nat
  source : Input
  deriving DecidableEq

def Notice.key (n : Notice) := (n.parent, n.source.raw)

/-- The notice is immutable. A check uses an exact buffer at a representable
local observation no earlier than reception, not a new identity or ordinal.
The parent is selected from the notice, never supplied by the attempt. -/
def AttemptFor (n : Notice) (source : Input) : Prop :=
  source.raw = n.source.raw ∧ n.source.receivedAt ≤ source.receivedAt ∧ source.receivedAt < 2^64

instance (n : Notice) (source : Input) : Decidable (AttemptFor n source) := by
  unfold AttemptFor
  infer_instance

/-- Protocol §Block Header: this refusal can disappear as the local clock advances. -/
def RetryableHeader (error : RuleError) : Prop := error = .localFuture

structure Tip where
  rank : Nat
  path : Path

/-- Complete original inputs, not tip hashes or transaction effect identifiers. -/
def originals (path : Path) := path.records.reverse.map Edge.source

/-- Number of common occurrences. Both lists are oldest first, excluding
only the prescribed genesis, which is common to the whole collection. -/
def shared : List Input → List Input → Nat
  | a :: as, b :: bs => if a = b then shared as bs + 1 else 0
  | _, _ => 0

def cut (active candidate : Path) := shared (originals active) (originals candidate)

def Anchored : Anchor → State → Prop
  | .research, _ => True
  | .missing, _ => False
  | .settled h block, s => (s.prefix[h]?.map (·.blockHash.displayHex)) = some block

/-- Operational admission within a certified, single-deployment collection.
The horizon bounds *removed* edges, never candidate length or height gain. -/
def Permitted (limits : Limits) (active candidate : Path) : Prop :=
  Anchored limits.anchor candidate.state ∧ limits.retainedFrom ≤ cut active candidate ∧
  ∀ n, limits.maxUndo = some n → active.records.length - cut active candidate ≤ n

/-- An independent statement over every represented checked path. It neither
calls the selector nor reads a caller-supplied (or modular MMR) work field. -/
def Greatest (known : List Tip) (limits : Limits) (active : Path) (winner : Tip) : Prop :=
  winner ∈ known ∧ Permitted limits active winner.path ∧
  ∃ total, SourceTotal winner.path total ∧ ∀ other ∈ known, Permitted limits active other.path →
    ∀ w, SourceTotal other.path w → w ≤ total ∧ (w = total → winner.rank ≤ other.rank)

end Zcash.Chain.Historical.Selection
