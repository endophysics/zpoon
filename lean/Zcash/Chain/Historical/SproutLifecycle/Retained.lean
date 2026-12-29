module

public import Zcash.Chain.Historical.SproutLifecycle.Consume

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Sprout.Statement

variable {native : HistoricalPrimitives} {circuit : JoinSplitPlan.CircuitModel}
  {sha512 : Ed25519.Sha512} {p : Interpreters} {script : ScriptLocal.Profile} {base tip : Path}

/-- A proof-object context, not a live branch handle. A rewind can retain it
without making an old-generation operation current again. -/
structure SproutLifecycle (p : Interpreters) (script : ScriptLocal.Profile)
    (native : HistoricalPrimitives) (circuit : JoinSplitPlan.CircuitModel)
    (sha512 : Ed25519.Sha512) (path : Path) where
  history : SproutHistory p script path
  assignments : SproutAssignments native circuit sha512 p.blake path

theorem Suffix.sproutOriginalInTip {added i j} (cut : Suffix base added tip)
    (original : SproutOriginalAt base i j) : SproutOriginalAt tip i j := by
  obtain ⟨edge, site, edgeAt, rowAt⟩ := original
  have lt := (List.getElem?_eq_some_iff.mp edgeAt).1
  exact ⟨edge, site, by rwa [cut.sproutChronology, List.getElem?_append_left lt], rowAt⟩

private theorem Suffix.sproutAtInBase {added i edge} (cut : Suffix base added tip)
    (lt : i < base.records.reverse.length) (edgeAt : tip.records.reverse[i]? = some edge) :
    base.records.reverse[i]? = some edge := by
  rwa [cut.sproutChronology, List.getElem?_append_left lt] at edgeAt

theorem Suffix.sproutOriginalInBase {added i j} (cut : Suffix base added tip)
    (lt : i < base.records.reverse.length) (original : SproutOriginalAt tip i j) :
    SproutOriginalAt base i j := by
  obtain ⟨edge, site, edgeAt, rowAt⟩ := original
  exact ⟨edge, site, cut.sproutAtInBase lt edgeAt, rowAt⟩

/-- Only the path index changes; this requires the very same complete edge
in the destination. A path outcome or creator certificate is not transported
by this operation and is rederived from the destination history. -/
def SproutAssignment.onPath {blake i j}
    (selected : SproutAssignment native circuit sha512 blake base i j)
    (edgeAt : tip.records.reverse[i]? = some selected.call.edge) :
    SproutAssignment native circuit sha512 blake tip i j :=
  ⟨⟨selected.call.edge, edgeAt, selected.call.tx, selected.call.row, selected.call.rowAt, selected.call.checked⟩,
    selected.proofAccepted, selected.assignment, selected.satisfies, selected.witness, selected.projects,
    selected.holds, selected.adapter, selected.signature⟩

/-- Retention selects the same assignment for every proof in the actual cut. -/
def SproutAssignments.restrict {blake added}
    (selected : SproutAssignments native circuit sha512 blake tip) (cut : Suffix base added tip) :
    SproutAssignments native circuit sha512 blake base := fun i j original =>
  let entry := selected i j (cut.sproutOriginalInTip original)
  entry.onPath (by
    obtain ⟨_, _, edgeAt, _⟩ := original
    exact cut.sproutAtInBase (List.getElem?_eq_some_iff.mp edgeAt).1 entry.call.edgeAt)

/-- Reuse assignments only on the exact shared prefix and use newly supplied
choices for the reached suffix. Changing the selected tip does not reinstall
abandoned trace intermediates or their nullifier inventory. -/
def SproutAssignments.extend {blake added}
    (selected : SproutAssignments native circuit sha512 blake base) (cut : Suffix base added tip)
    (fresh : ∀ i j, base.records.reverse.length ≤ i → SproutOriginalAt tip i j →
      SproutAssignment native circuit sha512 blake tip i j) :
    SproutAssignments native circuit sha512 blake tip := fun i j original =>
  if lt : i < base.records.reverse.length then
    let entry := selected i j (cut.sproutOriginalInBase lt original)
    entry.onPath (by rw [cut.sproutChronology, List.getElem?_append_left lt]; exact entry.call.edgeAt)
  else fresh i j (Nat.le_of_not_gt lt) original

theorem SproutAssignments.extend_retained {blake added}
    (selected : SproutAssignments native circuit sha512 blake base) (cut : Suffix base added tip)
    (fresh : ∀ i j, base.records.reverse.length ≤ i → SproutOriginalAt tip i j →
      SproutAssignment native circuit sha512 blake tip i j) {i j}
    (original : SproutOriginalAt base i j) :
    let entry := selected.extend cut fresh i j (cut.sproutOriginalInTip original)
    entry.call.row = (selected i j original).call.row ∧
      entry.assignment = (selected i j original).assignment ∧ entry.witness = (selected i j original).witness := by
  have lt : i < base.records.reverse.length := by
    obtain ⟨_, _, edgeAt, _⟩ := original
    exact (List.getElem?_eq_some_iff.mp edgeAt).1
  simp only [SproutAssignments.extend, dite_eq_left lt, SproutAssignment.onPath, and_self]

theorem SproutLifecycle.rewind {generation keys}
    (current : SproutLifecycle p script native circuit sha512 tip)
    (done : Branch.rewind generation tip keys = .ok base) :
    ∃ old, Suffix base old tip ∧ old.length = keys.length ∧
      Nonempty (SproutLifecycle p script native circuit sha512 base) := by
  obtain ⟨history, old, cut, count⟩ := current.history.rewind done
  exact ⟨old, cut, count, ⟨⟨history, current.assignments.restrict cut⟩⟩⟩

/-- Rejected replacement preserves the entire path, with the old assignments
still valid as mathematical objects. Existing operation handles still obey
branch generation retirement. -/
theorem SproutLifecycle.afterFailure {check : Checker Id} {c keys blocks}
    (current : SproutLifecycle p script native circuit sha512 c.active)
    (failed : (switchM check c keys blocks).failure ≠ none) :
    let recovered := (switchM check c keys blocks).published
    recovered.active = c.active ∧ c.generation < recovered.generation ∧
      Nonempty (SproutLifecycle p script native circuit sha512 recovered.active) := by
  have unchanged := atomic_failure failed
  exact ⟨unchanged, switch_fresh check c keys blocks, ⟨unchanged.symm ▸ current⟩⟩

/-- The published suffix has exactly one edge per supplied candidate. Its
first chronological ordinal is fixed by the successful switch, not by an
arbitrary common prefix. No retained proof needs a new assignment. -/
theorem SproutCheckerRefines.publishLifecycle {check : Checker Id} (sound : SproutCheckerRefines p script check)
    {c keys blocks} (current : SproutLifecycle p script native circuit sha512 c.active)
    (done : (switchM check c keys blocks).failure = none)
    (freshMeaning : ∀ {i j},
      (switchM check c keys blocks).published.active.records.reverse.length - blocks.length ≤ i →
      ∀ call : SproutProofAt p.blake (switchM check c keys blocks).published.active i j,
        ∃ entry : SproutAssignment native circuit sha512 p.blake (switchM check c keys blocks).published.active i j,
          entry.call = call) :
    let published := (switchM check c keys blocks).published.active
    ∃ (shared : Path) (old fresh : List Edge) (oldCut : Suffix shared old c.active)
      (newCut : Suffix shared fresh published),
      fresh.map Edge.source = blocks.map Candidate.source ∧
      ∃ next : SproutLifecycle p script native circuit sha512 published,
        ∀ i j (original : SproutOriginalAt shared i j),
          let prev := current.assignments i j (oldCut.sproutOriginalInTip original)
          let entry := next.assignments i j (newCut.sproutOriginalInTip original)
          entry.call.row = prev.call.row ∧ entry.assignment = prev.assignment ∧ entry.witness = prev.witness := by
  obtain ⟨history, shared, old, fresh, _, oldCut, newCut, sources⟩ := sound.publish current.history done
  have count : fresh.length = blocks.length := by simpa using congrArg List.length sources
  have boundary : (switchM check c keys blocks).published.active.records.reverse.length -
      blocks.length = shared.records.reverse.length := by
    rw [newCut.sproutChronology, List.length_append, count, Nat.add_sub_cancel]
  let selectFresh := fun i j (lt : shared.records.reverse.length ≤ i) (original : SproutOriginalAt _ i j) =>
    Classical.choose (freshMeaning (boundary.le.trans lt) (Classical.choice (history.proofAt original)))
  let retained := current.assignments.restrict oldCut
  refine ⟨shared, old, fresh, oldCut, newCut, sources, ⟨history, retained.extend newCut selectFresh⟩, ?_⟩
  intro i j original
  exact retained.extend_retained newCut selectFresh original

/-- A healthy continuation after rejection has its own lifecycle, derived
from the unchanged active path and from the actual successful publication. -/
theorem SproutCheckerRefines.lifecycleAfterRecovery {check : Checker Id} (sound : SproutCheckerRefines p script check)
    {c keys blocks nextKeys nextBlocks} (current : SproutLifecycle p script native circuit sha512 c.active)
    (failed : (switchM check c keys blocks).failure ≠ none)
    (healthy : (switchM check (switchM check c keys blocks).published nextKeys nextBlocks).failure = none)
    (meaning : ∀ {i j},
      (switchM check (switchM check c keys blocks).published nextKeys nextBlocks).published.active.records.reverse.length -
        nextBlocks.length ≤ i →
      ∀ call : SproutProofAt p.blake
        (switchM check (switchM check c keys blocks).published nextKeys nextBlocks).published.active i j,
      ∃ entry : SproutAssignment native circuit sha512 p.blake
        (switchM check (switchM check c keys blocks).published nextKeys nextBlocks).published.active i j, entry.call = call) :
    let recovered := (switchM check c keys blocks).published
    recovered.active = c.active ∧ c.generation < recovered.generation ∧
      Nonempty (SproutLifecycle p script native circuit sha512
        (switchM check recovered nextKeys nextBlocks).published.active) := by
  obtain ⟨unchanged, generation, ⟨still⟩⟩ := current.afterFailure failed
  obtain ⟨_, _, _, _, _, _, next, _⟩ := sound.publishLifecycle still healthy meaning
  exact ⟨unchanged, generation, ⟨next⟩⟩

end Zcash.Chain.Historical.Branch
