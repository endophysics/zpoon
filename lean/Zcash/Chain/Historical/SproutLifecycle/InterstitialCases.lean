module

import Zcash.Chain.Historical.SproutLifecycle.Interstitial
meta import Zcash.Chain.Historical.SproutLifecycle.Interstitial

namespace Zcash.Chain.Historical.SproutLifecycle

open Zcash.Types (Hash32)
open Zcash.Pools.Sprout
open Zcash.Validation.Historical
open SproutConstruction
open SproutSource (Occurrence)

private def site (tx index : Nat) (anchor cm : Hash32) : Occurrence :=
  ⟨tx, index, .phgr ⟨⟨index * 1802, (index + 1) * 1802⟩, 0, 0, anchor,
    (0, 0), (cm, cm), 0, 0, (0, 0)⟩⟩

private def emptyState : TreeState := treeState NoteTree.empty

private def parent : SproutState := ⟨emptyState, (∅ : Std.TreeMap Hash32 TreeState).insert
  emptyState.root emptyState, ∅, 0⟩

private def append (tree : NoteTree.Tree) (leaves : List Hash32) : Except Error NoteTree.Tree :=
  (NoteTree.append tree leaves).mapError fun _ => .globalCapacity

private def fork (zero a ab : Hash32) : List Occurrence :=
  [site 0 0 zero 1, site 0 1 zero 2, site 0 2 a 3, site 0 3 ab 4]

/-- The locally selected tree for row 3 is the output of 0 → 2, not the
prefix of global installation 0 → 1 → 2. Row 0 has a repeated commitment. -/
private def branching : Except Error Bool := do
  let first ← append NoteTree.empty [1, 1]
  let firstBranch ← append first [3, 3]
  let sources := fork emptyState.root (NoteTree.root first) (NoteTree.root firstBranch)
  let rows ← traceGo parent none ∅ sources
  let installed ← appendCurrent emptyState sources
  let expected ← append NoteTree.empty [1, 1, 2, 2, 3, 3, 4, 4]
  match rows with
  | [_, unrelated, nonadjacent, consumer] =>
      return unrelated.origin == .parent && nonadjacent.origin == .intermediate 0 &&
        nonadjacent.input.state == treeState first && nonadjacent.input.state.leafCount == 2 &&
        consumer.origin == .intermediate 2 && consumer.input.state == treeState firstBranch &&
        consumer.input.state.leafCount == 4 && installed == treeState expected
  | _ => return false

#guard branching.toOption == some true

/-- All-zero leaves have the actual padded empty root but different counts.
The newest equal-root value shadows the parent and older producer until reset. -/
private def equalRoots : Except Error Bool := do
  let key := emptyState.root
  let rows ← traceGo parent none ∅ [site 0 0 key 0, site 0 1 key 0, site 0 2 key 0, site 1 0 key 0]
  match rows with
  | [first, second, third, nextTx] =>
      return first.output.state.root == key && second.output.state.root == key &&
        second.origin == .intermediate 0 && second.input.state.leafCount == 2 &&
        third.origin == .intermediate 1 && third.input.state.leafCount == 4 &&
        nextTx.origin == .parent && nextTx.input.state == emptyState
  | _ => return false

#guard equalRoots.toOption == some true

private def cannotLeak : Except Error Bool := do
  let first ← append NoteTree.empty [1, 1]
  let later := site 1 0 (NoteTree.root first) 2
  match traceGo parent none ∅ [site 0 0 emptyState.root 1, later] with
  | .error (.unknownAnchor 1 0) => return true
  | _ => return false

#guard cannotLeak.toOption == some true

private def originalSlots (index : Nat) (_ : Occurrence) : List Nat := [2 * index, 2 * index + 1]

private def emptyTags (_ : TreeState) (tags : List Nat) : Prop := tags = []

private theorem localTags {rows i row tags ordinal}
    (chosen : TraceInput parent emptyTags originalSlots rows i row tags) (orig : row.origin = .intermediate ordinal) :
    ∃ j producer base, rows[j]? = some producer ∧ j < i ∧ producer.source.joinSplitIndex = ordinal ∧
      TraceInput parent emptyTags originalSlots rows j producer base ∧ tags = base ++ originalSlots j producer.source := by
  cases chosen with
  | parent _ prior _ _ _ => rw [orig] at prior; contradiction
  | intermediate _ prior atProducer earlier _ _ _ _ ancestry =>
      exact ⟨_, _, _, atProducer, earlier, InputOrigin.intermediate.inj (prior.symm.trans orig), ancestry, rfl⟩

/-- Model with the same four source ordinals and input origins as the
executable fork. Consume `TraceInput` itself, not a second selection algorithm:
including same-transaction row 1 in the input tags does not typecheck. -/
example (root baseRoot leftRoot : Hash32) (a b c d e f g h : TreeValue) (tags : List Nat) :
    let r0 : TraceRow := ⟨site 0 0 root 1, .parent, a, b⟩
    let r1 : TraceRow := ⟨site 0 1 root 2, .parent, c, d⟩
    let r2 : TraceRow := ⟨site 0 2 baseRoot 3, .intermediate 0, e, f⟩
    let r3 : TraceRow := ⟨site 0 3 leftRoot 4, .intermediate 2, g, h⟩
    TraceInput parent emptyTags originalSlots [r0, r1, r2, r3] 3 r3 tags →
      tags = [0, 1, 4, 5] := by
  dsimp only
  intro lineage
  obtain ⟨j, p, rest, atP, before, ord, prov, rfl⟩ := localTags lineage rfl
  have atTwo : j = 2 := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · cases Option.some.inj atP
      simp [site] at ord
    · cases Option.some.inj atP
      simp [site] at ord
    · rfl
  subst j
  cases Option.some.inj atP
  obtain ⟨k, q, seed, atQ, earlier, original, base, rfl⟩ := localTags prov rfl
  have atZero : k = 0 := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rfl
    · cases Option.some.inj atQ
      simp [site] at original
  subst k
  cases Option.some.inj atQ
  rw [show seed = [] from base.parentBase rfl]
  rfl

end Zcash.Chain.Historical.SproutLifecycle
