module

public import Zcash.Pools.Sprout.NoteTree
public import Zcash.Pools.Sprout.NoteTree.CodecProofs
public import Zcash.Pools.Sprout.NoteTree.CompressionProofs

@[expose] public section

namespace Zcash.Pools.Sprout.NoteTree

open Zcash.Types
open Zcash.Pools.Orchard.NoteTree (Tip Frontier EmptyRoots Plan appendMany interval)

/-- Independent fixed-depth tree over the ordered leaf prefix. Intervals are
split at half width; unfilled positions are zero, never unbounded repeats of
the last appended leaf. When asserting a whole root, use the capacity bound. -/
def referenceInterval : Nat → List Hash32 → Hash32 :=
  interval (fun _ => modelCompress) uncommitted

def referenceRoot (leaves : List Hash32) : Hash32 := referenceInterval depth leaves

def emptySubtree (height : Nat) : Hash32 := referenceInterval height []

@[simp] theorem emptySubtree_zero : emptySubtree 0 = uncommitted := rfl

theorem emptySubtree_succ (height : Nat) :
    emptySubtree (height + 1) = modelCompress (emptySubtree height) (emptySubtree height) := by
  simp [emptySubtree, referenceInterval, interval]

/-- Rightmost path refinement. Each left sibling stored by a right turn is
exactly the complete mathematical prefix for its level. No premise refers
to an append callback, cache hash equality alone, or ancestry. -/
def Represents (tree : Tree) (leaves : List Hash32) : Prop :=
  Zcash.Pools.Orchard.NoteTree.Represents (fun _ => modelCompress) uncommitted tree leaves

@[simp] theorem empty_represents : Represents empty [] := rfl

theorem represents_count {tree : Tree} {leaves : List Hash32} (rep : Represents tree leaves) :
    count tree = leaves.length :=
  (Zcash.Pools.Orchard.NoteTree.Represents.length rep).symm

theorem count_le (tree : Tree) : count tree ≤ capacity := Frontier.count_le tree

theorem represents_capacity {tree : Tree} {leaves : List Hash32} (rep : Represents tree leaves) :
    leaves.length ≤ capacity := represents_count rep ▸ count_le tree

private theorem merge_model : merge = fun _ => modelCompress := by
  funext _ l r
  exact compress_eq_model l r

theorem root_represents {tree : Tree} {leaves : List Hash32} (rep : Represents tree leaves) :
    root tree = referenceRoot leaves := by
  rw [root, emptyRoots, merge_model]
  exact Zcash.Pools.Orchard.NoteTree.Represents.eval_root rep () _
    (EmptyRoots.build_correct (fun _ => modelCompress) () uncommitted depth (Nat.le_refl _))

/-- The selected empty root is the depth-29 mathematical empty subtree. -/
theorem root_empty : root empty = emptySubtree depth := root_represents empty_represents

@[simp] theorem count_empty : count empty = 0 := rfl

@[simp] theorem encode_empty : encode empty = ByteArray.mk #[0, 0, 0] := rfl

private theorem append_run_iff {tree next : Tree} {leaves : List Hash32} :
    append tree leaves = .ok next ↔
      Plan.eval merge (appendMany (fun _ => ()) tree leaves) = some next := by
  cases e : Plan.eval merge (appendMany (fun _ => ()) tree leaves) <;> simp [append, e]

/-- Progress from structural geometry alone: no successful operation is a
premise. Even a supplied full frontier admits an empty batch. -/
theorem append_progress {tree : Tree} {leaves : List Hash32}
    (space : count tree + leaves.length ≤ capacity) :
    ∃ next, append tree leaves = .ok next ∧ count next = count tree + leaves.length := by
  obtain ⟨next, run, size⟩ :=
    (Zcash.Pools.Orchard.NoteTree.appendMany_exists_iff merge (fun _ => ()) tree leaves).mpr space
  exact ⟨next, append_run_iff.mpr run, size⟩

theorem append_count {tree next : Tree} {leaves : List Hash32}
    (ok : append tree leaves = .ok next) : count next = count tree + leaves.length := by
  by_cases space : count tree + leaves.length ≤ capacity
  · obtain ⟨candidate, run, size⟩ := append_progress space
    cases Except.ok.inj (ok.symm.trans run)
    exact size
  · have no : ¬ Frontier.count tree + leaves.length ≤ Zcash.Pools.Orchard.NoteTree.capacity depth := space
    simp [append, appendMany, no, Plan.eval_pure] at ok

/-- Exact overflow behavior, including the first position beyond full. -/
theorem append_error_iff {tree : Tree} {leaves : List Hash32} :
    append tree leaves = .error .capacity ↔ capacity < count tree + leaves.length := by
  by_cases space : count tree + leaves.length ≤ capacity
  · obtain ⟨next, ok, _⟩ := append_progress space
    simp [ok, Nat.not_lt_of_ge space]
  · have no : ¬ Frontier.count tree + leaves.length ≤ Zcash.Pools.Orchard.NoteTree.capacity depth := space
    simp [append, appendMany, no, Plan.eval_pure, Nat.lt_of_not_ge space]

@[simp] theorem append_nil (tree : Tree) : append tree [] = .ok tree := by
  simp [append, Zcash.Pools.Orchard.NoteTree.appendMany_nil]

/-- The finite update refines actual ordered-list append, including equal
commitments in different positions. -/
theorem append_represents {tree next : Tree} {earlier leaves : List Hash32}
    (rep : Represents tree earlier) (ok : append tree leaves = .ok next) :
    Represents next (earlier ++ leaves) := by
  have run := append_run_iff.mp ok
  rw [merge_model] at run
  exact (Zcash.Pools.Orchard.NoteTree.appendMany_represents (fun _ => ()) rep run).1

theorem append_reference {tree next : Tree} {earlier leaves : List Hash32}
    (rep : Represents tree earlier) (ok : append tree leaves = .ok next) :
    root next = referenceRoot (earlier ++ leaves) :=
  root_represents (append_represents rep ok)

theorem append_one {tree : Tree} {earlier : List Hash32} (leaf : Hash32)
    (rep : Represents tree earlier) (space : earlier.length < capacity) :
    ∃ next, append tree [leaf] = .ok next ∧ Represents next (earlier ++ [leaf]) := by
  obtain ⟨next, ok, _⟩ := append_progress (tree := tree) (leaves := [leaf]) (by
    rw [represents_count rep]; exact space)
  exact ⟨next, ok, append_represents rep ok⟩

/-- Any completely occupied interval preceding the new suffix has unchanged
contents and root. In particular every disjoint old completed subtree stays
unchanged when an append carries past it. -/
theorem prior_interval_unchanged (earlier later : List Hash32) (origin height : Nat)
    (before : origin + 2 ^ height ≤ earlier.length) :
    referenceInterval height (((earlier ++ later).drop origin).take (2 ^ height)) =
      referenceInterval height ((earlier.drop origin).take (2 ^ height)) := by
  have positive := Nat.two_pow_pos height
  have fits : origin ≤ earlier.length := by omega
  have width : 2 ^ height ≤ (earlier.drop origin).length := by rw [List.length_drop]; omega
  rw [List.drop_append_of_le_length fits, List.take_append_of_le_length width]

/-- At full capacity there is a completed left sibling at every level. -/
inductive FullPath : Tip Hash32 h → Prop where
  | leaf (value : Hash32) : FullPath (.leaf value)
  | right (sibling : Hash32) : FullPath tip → FullPath (.right sibling tip)

theorem fullPath_iff {h : Nat} (tip : Tip Hash32 h) :
    FullPath tip ↔ tip.position + 1 = Zcash.Pools.Orchard.NoteTree.capacity h := by
  induction tip with
  | leaf value => exact ⟨fun _ => rfl, fun _ => .leaf value⟩
  | @left h child ih =>
    have base := child.position_lt
    constructor
    · intro full; cases full
    · rw [Tip.position, Zcash.Pools.Orchard.NoteTree.capacity_succ]
      have positive := Zcash.Pools.Orchard.NoteTree.capacity_pos h
      omega
  | @right h sibling child ih =>
    rw [Tip.position, Zcash.Pools.Orchard.NoteTree.capacity_succ]
    constructor
    · intro full
      cases full with
      | right _ core => have exactChild := ih.mp core; omega
    · intro eq
      exact .right sibling (ih.mpr (by omega))

theorem count_full_iff (tree : Tree) : count tree = capacity ↔ ∃ tip, tree = some tip ∧ FullPath tip := by
  cases tree with
  | none => simp [count, Frontier.count, capacity, depth]
  | some tip =>
    simpa [count, Frontier.count, capacity, Zcash.Pools.Orchard.NoteTree.capacity] using (fullPath_iff tip).symm

/-- Local consistency check, with no premise or conclusion about ancestry. -/
theorem checked_iff {claimedRoot : Hash32} {frontier : ByteArray} {leafCount : Nat} {tree : Tree} :
    checked claimedRoot frontier leafCount = .ok tree ↔
      Codec.Readable frontier tree ∧ count tree = leafCount ∧ root tree = claimedRoot := by
  unfold checked
  cases run : read frontier with
  | error e => simp [run, ← Codec.read_iff, bind, Except.bind]
  | ok parsed =>
    by_cases c : count parsed = leafCount
    · by_cases r : root parsed = claimedRoot
      · simp [← Codec.read_iff, run, c, r, bind, Except.bind, pure, Except.pure]
        intro eq
        subst tree
        exact ⟨c, r⟩
      · simp [← Codec.read_iff, run, c, r, bind, Except.bind, throw]
        intro eq _
        subst tree
        exact r
    · simp [← Codec.read_iff, run, c, bind, Except.bind, throw]
      intro eq equalCount
      subst tree
      exact (c equalCount).elim

/-- Parent/anchor snapshot interpretation against a particular sequence of
original ordered commitments. Merely checking a supplied snapshot can only
establish its geometry and local agreement, not this ancestry witness. -/
def Interprets (claimedRoot : Hash32) (frontier : ByteArray) (leafCount : Nat)
    (leaves : List Hash32) : Prop :=
  ∃ tree, Codec.Readable frontier tree ∧ Represents tree leaves ∧
    claimedRoot = referenceRoot leaves ∧ leafCount = leaves.length

theorem interprets_iff {claimedRoot : Hash32} {frontier : ByteArray} {leafCount : Nat}
    {leaves : List Hash32} : Interprets claimedRoot frontier leafCount leaves ↔
      ∃ tree, checked claimedRoot frontier leafCount = .ok tree ∧ Represents tree leaves := by
  constructor
  · rintro ⟨tree, readable, rep, r, c⟩
    exact ⟨tree, checked_iff.mpr ⟨readable, (represents_count rep).trans c.symm,
      (root_represents rep).trans r.symm⟩, rep⟩
  · rintro ⟨tree, ok, rep⟩
    obtain ⟨readable, c, r⟩ := checked_iff.mp ok
    exact ⟨tree, readable, rep, r.symm.trans (root_represents rep), c.symm.trans (represents_count rep)⟩

theorem encode_interprets {tree : Tree} {leaves : List Hash32} (rep : Represents tree leaves) :
    Interprets (root tree) (encode tree) (count tree) leaves :=
  ⟨tree, (Codec.encode_canonical tree).readable, rep, root_represents rep, represents_count rep⟩

theorem emptyMatches_iff {claimedRoot : Hash32} {frontier : ByteArray} :
    emptyMatches claimedRoot frontier = true ↔ claimedRoot = root empty ∧ frontier = encode empty := by
  simp only [emptyMatches, Bool.and_eq_true, decide_eq_true_eq]

/-- The actual profile check supplies the represented base for both current
state and its registered empty anchor. No native empty-tree premise. -/
theorem emptyMatches_interprets {claimedRoot : Hash32} {frontier : ByteArray}
    (agrees : emptyMatches claimedRoot frontier = true) : Interprets claimedRoot frontier 0 [] := by
  obtain ⟨rfl, rfl⟩ := emptyMatches_iff.mp agrees
  exact encode_interprets empty_represents

/-- Actual checked extension preserves interpretation and succeeds whenever
the represented prior prefix leaves room. -/
theorem interprets_append {claimedRoot : Hash32} {frontier : ByteArray} {leafCount : Nat}
    {earlier leaves : List Hash32} (before : Interprets claimedRoot frontier leafCount earlier)
    (space : earlier.length + leaves.length ≤ capacity) :
    ∃ tree next, checked claimedRoot frontier leafCount = .ok tree ∧ append tree leaves = .ok next ∧
      Interprets (root next) (encode next) (count next) (earlier ++ leaves) := by
  obtain ⟨tree, available, rep⟩ := interprets_iff.mp before
  obtain ⟨next, ok, _⟩ := append_progress (tree := tree) (leaves := leaves) (by rwa [represents_count rep])
  exact ⟨tree, next, available, ok, encode_interprets (append_represents rep ok)⟩

end Zcash.Pools.Sprout.NoteTree
