module

public import Zcash.Pools.Orchard.NoteTree.Witness.Proofs
public import Zcash.Pools.Sapling.Statement.Concrete

@[expose] public section

namespace Zcash.Pools.Sapling.NoteTree

open Statement
open Zcash.Pools.Orchard.NoteTree (capacity interval)
open Zcash.Pools.Orchard.NoteTree.Witness (referenceSiblings referenceSiblings_length Inclusion)
open Zcash.Primitives.Pedersen.Protocol (tree canonicalBits canonical_merkle)

/-- Heights count up from the leaf; Sapling statement layers count down. -/
def CompressionAgreement (p : Pedersen) (s : Primitives) : Prop :=
  ∀ (h : Level) l r, s.merkleCRH (layer h).val (canonicalBits l) (canonicalBits r) =
    referenceMerge p h.val l r

theorem concreteCompression : CompressionAgreement tree Concrete.primitives := by
  intro h l r
  rw [referenceMerge, dite_eq_left h.isLt]
  exact canonical_merkle h l r

abbrev Query := MerkleBits × MerkleBits

def ordered (position : Nat) (child sibling : α) : α × α :=
  if position % 2 = 0 then (child, sibling) else (sibling, child)

def queryOutput (s : Primitives) (level : Nat) (q : Query) : Node := s.merkleCRH level q.1 q.2

/-- A raw query on a derivation of the actual bottom-up circuit walk. The
sibling is used exactly as supplied, and the child need only be congruent
in the field. The recorded offset counts the steps since the original leaf. -/
inductive WalkQuery (s : Primitives) (anchor : Node) :
    Nat → Nat → Node → List MerkleBits → Nat → Query → Prop where
  | here {level pos node sibling rest} (bits : MerkleBits)
      (child : baseOfNat bits.val = node)
      (tail : MerkleWalk s (level - 1) (pos / 2) (queryOutput s level (ordered pos bits sibling)) rest anchor) :
      WalkQuery s anchor level pos node (sibling :: rest) 0 (ordered pos bits sibling)
  | later {level pos node sibling rest n q} (bits : MerkleBits)
      (child : baseOfNat bits.val = node)
      (tail : WalkQuery s anchor (level - 1) (pos / 2) (queryOutput s level (ordered pos bits sibling)) rest n q) :
      WalkQuery s anchor level pos node (sibling :: rest) (n + 1) q

private theorem walk_cons {s : Primitives} {level pos node sibling rest anchor} :
    MerkleWalk s level pos node (sibling :: rest) anchor ↔
      ∃ bits : MerkleBits, baseOfNat bits.val = node ∧
        MerkleWalk s (level - 1) (pos / 2) (queryOutput s level (ordered pos bits sibling)) rest anchor := by
  by_cases side : pos % 2 = 0 <;> simp [MerkleWalk, queryOutput, ordered, side]

theorem WalkQuery.valid {s : Primitives} {anchor level pos node siblings n q}
    (visit : WalkQuery s anchor level pos node siblings n q) : MerkleWalk s level pos node siblings anchor := by
  induction visit with
  | here bits child tail => exact walk_cons.mpr ⟨bits, child, tail⟩
  | later bits child _ ih => exact walk_cons.mpr ⟨bits, child, ih⟩

private def foldPath (merge : Nat → α → α → α) : Nat → Nat → α → List α → α
  | _, _, node, [] => node
  | h, pos, node, sibling :: rest =>
    let pair := ordered pos node sibling
    foldPath merge (h + 1) (pos / 2) (merge h pair.1 pair.2) rest

def queryAt (p : Pedersen) : Nat → Nat → Node → List Node → Nat → Option Query
  | _, _, _, [], _ => none
  | h, pos, node, sibling :: rest, n =>
    let pair := ordered pos node sibling
    match n with
    | 0 => some (canonicalBits pair.1, canonicalBits pair.2)
    | k + 1 => queryAt p (h + 1) (pos / 2) (referenceMerge p h pair.1 pair.2) rest k

/-- Query the canonical reference path, even at unallocated positions. A
query at a padded position does not assert membership there. -/
def referenceQuery (p : Pedersen) (leaves : List Node) (pos offset : Nat) : Option Query :=
  queryAt p 0 pos (leaves[pos]?.getD uncommitted)
    (referenceSiblings (referenceMerge p) uncommitted depth leaves pos) offset

/-- Distinct exact ordered representative pairs at the same protocol layer
have the same output. This can involve a noncanonical input; no change to
circuit admission or security assertion is made. -/
def PathCollision (p : Pedersen) (s : Primitives) (leaves : List Node) (path : MerklePath) (leaf : Node) : Prop :=
  ∃ (h : Level) (actual reference : Query),
    WalkQuery s (referenceRoot p leaves) 31 path.position.toNat leaf path.siblings h.val actual ∧
    referenceQuery p leaves path.position.toNat h.val = some reference ∧
    actual ≠ reference ∧ queryOutput s (layer h).val actual = queryOutput s (layer h).val reference

private theorem foldPath_append (merge : Nat → α → α → α) (h pos : Nat) (node : α) (xs ys : List α) :
    foldPath merge h pos node (xs ++ ys) =
      foldPath merge (h + xs.length) (pos / capacity xs.length) (foldPath merge h pos node xs) ys := by
  induction xs generalizing h pos node with
  | nil => simp [foldPath]
  | cons a xs ih =>
    simp only [List.cons_append, List.length_cons, foldPath, ih, Nat.div_div_eq_div_mul,
      capacity, Nat.pow_succ, Nat.mul_comm 2]
    rw [show h + 1 + xs.length = h + (xs.length + 1) by omega]

private theorem foldPath_shift (merge : Nat → α → α → α) (h pos : Nat) (node : α) (xs : List α) :
    foldPath merge h (pos + capacity xs.length) node xs = foldPath merge h pos node xs := by
  induction xs generalizing h pos node with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons, Zcash.Pools.Orchard.NoteTree.capacity_succ, foldPath, ordered]
    have rem : (pos + (capacity xs.length + capacity xs.length)) % 2 = pos % 2 := by omega
    have div : (pos + (capacity xs.length + capacity xs.length)) / 2 = pos / 2 + capacity xs.length := by omega
    rw [rem, div, ih]

/-- The generic sibling intervals reconstruct the generic padded root, also
when the selected position is past the end of the allocated sequence. -/
private theorem reference_fold (merge : Nat → α → α → α) (pad : α) (d : Nat)
    (leaves : List α) (pos : Nat) (fits : leaves.length ≤ capacity d) (range : pos < capacity d) :
    foldPath merge 0 pos (leaves[pos]?.getD pad) (referenceSiblings merge pad d leaves pos) =
      interval merge pad d leaves := by
  induction d generalizing leaves pos with
  | zero =>
    have zero : pos = 0 := by simpa using range
    subst pos
    cases leaves <;> rfl
  | succ h ih =>
    rw [Zcash.Pools.Orchard.NoteTree.capacity_succ] at fits range
    by_cases side : pos < capacity h
    · have sub := ih (leaves.take (capacity h)) pos (List.length_take_le _ _) side
      rw [referenceSiblings, ite_eq_left side, foldPath_append, referenceSiblings_length,
        Nat.div_eq_of_lt side, Nat.zero_add, ← List.getElem?_take_of_lt side, sub]
      simp [foldPath, ordered, interval]
    · have lo := Nat.le_of_not_gt side
      have fitRight : (leaves.drop (capacity h)).length ≤ capacity h := by simp; omega
      have rem : pos - capacity h < capacity h := by omega
      have sub := ih (leaves.drop (capacity h)) (pos - capacity h) fitRight rem
      have div : pos / capacity h = 1 := Nat.div_eq_of_lt_le (by simpa using lo) (by simpa [Nat.two_mul] using range)
      have read : (leaves.drop (capacity h))[pos - capacity h]? = leaves[pos]? := by
        rw [List.getElem?_drop, Nat.add_sub_of_le lo]
      rw [referenceSiblings, ite_eq_right side, foldPath_append, referenceSiblings_length, div, Nat.zero_add, ← read]
      have shift := foldPath_shift merge 0 (pos - capacity h)
        ((leaves.drop (capacity h))[pos - capacity h]?.getD pad)
        (referenceSiblings merge pad h (leaves.drop (capacity h)) (pos - capacity h))
      rw [referenceSiblings_length, Nat.sub_add_cancel lo] at shift
      rw [shift, sub]
      simp [foldPath, ordered, interval]

private theorem reduce_walk {p : Pedersen} {s : Primitives} (compatible : CompressionAgreement p s)
    {h pos : Nat} {node expected : Node} {siblings : List MerkleBits} {source : List Node}
    (lengths : siblings.length = source.length) (bound : h + source.length ≤ depth)
    (valid : MerkleWalk s (31 - h) pos node siblings (foldPath (referenceMerge p) h pos expected source)) :
    node = expected ∨ ∃ (n : Nat) (inside : h + n < depth) (actual reference : Query),
      WalkQuery s (foldPath (referenceMerge p) h pos expected source) (31 - h) pos node siblings n actual ∧
      queryAt p h pos expected source n = some reference ∧ actual ≠ reference ∧
      queryOutput s (layer ⟨h + n, inside⟩).val actual = queryOutput s (layer ⟨h + n, inside⟩).val reference := by
  induction source generalizing h pos node expected siblings with
  | nil =>
    have empty : siblings = [] := List.length_eq_zero_iff.mp lengths
    subst siblings
    exact .inl valid
  | cons sibling source ih =>
    cases siblings with
    | nil => simp at lengths
    | cons raw siblings =>
      have tails : siblings.length = source.length := Nat.succ.inj lengths
      have within : h < depth := by simp at bound; omega
      let pair := ordered pos expected sibling
      let reference : Query := (canonicalBits pair.1, canonicalBits pair.2)
      let canonical := referenceMerge p h pair.1 pair.2
      obtain ⟨bits, child, tail⟩ := walk_cons.mp valid
      let actual := ordered pos bits raw
      change MerkleWalk s (31 - h - 1) (pos / 2) (queryOutput s (31 - h) actual) siblings
        (foldPath (referenceMerge p) (h + 1) (pos / 2) canonical source) at tail
      have step : 31 - h - 1 = 31 - (h + 1) := by omega
      rcases ih tails (by simp at bound; omega) (step ▸ tail) with same | ⟨n, inside, a, r, visited, queried, ne, hit⟩
      · by_cases eq : actual = reference
        · left
          have repr : bits = canonicalBits expected := by
            by_cases side : pos % 2 = 0
            · simpa [actual, reference, pair, ordered, side] using congrArg Prod.fst eq
            · simpa [actual, reference, pair, ordered, side] using congrArg Prod.snd eq
          rw [repr] at child
          exact child.symm.trans (Fin.ext (Nat.mod_eq_of_lt expected.isLt))
        · right
          refine ⟨0, by simpa using within, actual, reference, .here bits child tail, rfl, eq, ?_⟩
          exact same.trans (compatible ⟨h, within⟩ pair.1 pair.2).symm
      · right
        have index : h + (n + 1) = h + 1 + n := by omega
        refine ⟨n + 1, index ▸ inside, a, r, .later bits child (step.symm ▸ visited), queried, ne, ?_⟩
        simpa only [index] using hit

/-- The positive-value path result itself needs neither a no-padding premise
nor a canonical-only circuit relation. Only the canonical reference branch
asserts allocated inclusion. -/
theorem pathOrigin {p : Pedersen} {s : Primitives} {leaves : List Node} {path : MerklePath} {leaf : Node}
    (compatible : CompressionAgreement p s) (fits : leaves.length ≤ capacity depth)
    (valid : path.Valid s leaf (referenceRoot p leaves)) :
    Inclusion (referenceMerge p) uncommitted depth leaves path.position.toNat
        ⟨leaf, referenceSiblings (referenceMerge p) uncommitted depth leaves path.position.toNat,
          referenceRoot p leaves, path.position.toNat⟩ ∨
      PathCollision p s leaves path leaf ∨ (leaves.length ≤ path.position.toNat ∧ leaf = uncommitted) := by
  let pos := path.position.toNat
  have range : pos < capacity depth := path.position.toBitVec.isLt
  let ref := referenceSiblings (referenceMerge p) uncommitted depth leaves pos
  have size : ref.length = depth := referenceSiblings_length ..
  have anchor := reference_fold (referenceMerge p) uncommitted depth leaves pos fits range
  change MerkleWalk s (31 - 0) pos leaf path.siblings (referenceRoot p leaves) at valid
  rw [referenceRoot, ← anchor] at valid
  rcases reduce_walk compatible (path.depth.trans size.symm) (by rw [Nat.zero_add, size]) valid with
    same | ⟨n, inside, actual, reference, visit, queried, ne, hit⟩
  · cases read : leaves[pos]? with
    | none => exact .inr (.inr ⟨List.getElem?_eq_none_iff.mp read, by simpa only [read, Option.getD_none] using same⟩)
    | some node =>
      have leafEq : leaf = node := by simpa only [read, Option.getD_some] using same
      exact .inl ⟨rfl, (List.getElem?_eq_some_iff.mp read).1, fits, leafEq.symm ▸ read, rfl, rfl⟩
  · exact .inr (.inl ⟨⟨n, by simpa using inside⟩, actual, reference, anchor ▸ visit, queried, ne,
      by simpa only [Nat.zero_add] using hit⟩)

end Zcash.Pools.Sapling.NoteTree
