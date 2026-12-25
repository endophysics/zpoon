module

public import Zcash.Chain.Historical.Witness.ObserverSpec
public import Zcash.Chain.Historical.BranchExec

@[expose] public section

namespace Zcash.Chain.Historical.Witness.Observer

open Zcash.Validation.Historical.CheckedHistory (AcceptedOccurrence)
open Zcash.Network.Historical (Profile)

/-- The caller allocates one exact `owner` per session. A store is scoped to
that session, a single interpreter/update lineage and its published controller.
The newest-first list shares the unaffected tail across replacements. Use
`build` and `follow` to maintain the exact-history invariant. -/
structure Store {α ι : Type} (p : ι) (owner : Nat) (seed : α)
    (push : α → AcceptedOccurrence → Option α) (c : Branch.Controller) where
  tipCut : Nat
  checkpoints : List α

/-- Replay the original chronological occurrences, not any list of claimed
roots. Cut zero is the supplied genesis snapshot. -/
def build {α ι : Type} (p : ι) (owner : Nat) (seed : α)
    (push : α → AcceptedOccurrence → Option α) (c : Branch.Controller) :
    Option (Store p owner seed push c) :=
  (checkpoints seed push (Branch.occurrences c.active)).map
    (Store.mk c.active.records.length)

variable {α ι : Type} {p : ι} {owner : Nat} {seed : α}
    {push : α → AcceptedOccurrence → Option α} {c : Branch.Controller}

/-- Cut `k` is the state after exactly `k` positive-height occurrences.
Lookup walks back from the tip and never scans the occurrence payloads. -/
def select (store : Store p owner seed push c) (cut : Nat) : Option α :=
  if cut ≤ store.tipCut then store.checkpoints[store.tipCut - cut]? else none

/-- Read the newest `count` edges in chronological order without copying any
retained edge list. -/
def newOccurrences : Nat → List Branch.Edge → List AcceptedOccurrence → List AcceptedOccurrence
  | count + 1, edge :: earlier, chronological =>
    newOccurrences count earlier (Branch.occurrence edge :: chronological)
  | _, _, chronological => chronological

/-- Consume the actual controller outcome and the exact handle list used to
produce it. On success only the published new edges are pushed; the store
walks one old checkpoint per removed handle. On controller failure the
semantic store is retained under the published controller's new generation.
`none` is observer unavailability, never a veto. -/
def follow (store : Store p owner seed push c) (keys : List Branch.Handle)
    (answer : Branch.Outcome) : Option (Store p owner seed push answer.published) :=
  match answer.failure with
  | some _ => some (Store.mk store.tipCut store.checkpoints)
  | none =>
    let removed := keys.length
    let retained := store.checkpoints.drop removed
    let fresh := newOccurrences answer.progress answer.published.active.records []
    (extendCheckpoints push retained fresh).map
      (Store.mk (store.tipCut - removed + answer.progress))

/-- The originals are stored newest first, with exact bytes and successful
validation times, not as digests. This is a local session handle, not a
remote credential. -/
structure LiveHandle {ι : Type} (p : ι) where
  owner : Nat
  generation : Nat
  profile : Profile
  originals : List Branch.Input
  cut : Nat

def liveHandle (_store : Store p owner seed push c) (cut : Nat) : LiveHandle p :=
  ⟨owner, c.generation, c.active.state.profile, c.active.records.map Branch.Edge.source, cut⟩

/-- Compare the original inputs without allocating a second copy of the input
list, and without inspecting the records after the first mismatch. -/
def sameOriginals : List Branch.Input → List Branch.Edge → Bool
  | [], [] => true
  | input :: inputs, edge :: edges =>
    decide (input = edge.source) && sameOriginals inputs edges
  | _, _ => false

def live (_store : Store p owner seed push c) (key : LiveHandle p) : Bool :=
  key.owner == owner && key.generation == c.generation &&
    decide (key.profile = c.active.state.profile) && sameOriginals key.originals c.active.records

def selectLive (store : Store p owner seed push c) (key : LiveHandle p) : Option α :=
  if live store key then select store key.cut else none

end Zcash.Chain.Historical.Witness.Observer
