module

public import Zcash.Pools.Orchard.NoteTree.Witness.Proofs

@[expose] public section

namespace Zcash.Chain.Historical.Lifecycle

open Zcash.Pools.Orchard
open Statement (BaseField ScalarBits MerkleWalk)

/-- The canonical 255-bit representative of a Pallas base element. -/
def canonicalBits (node : NoteTree.Node) : ScalarBits :=
  ⟨node.val, Nat.lt_trans node.isLt (by decide : Statement.pallasQ < 2 ^ 255)⟩

@[simp] theorem decode_canonicalBits (node : NoteTree.Node) :
    Statement.baseOfNat (canonicalBits node).val = node :=
  Fin.ext (Nat.mod_eq_of_lt node.isLt)

/-- The selected statement and source tree use the same compression on
canonical child encodings, including the totalized exceptional result. -/
def CompressionAgreement (s : NoteTree.Sinsemilla) (p : Statement.Primitives) : Prop :=
  ∀ (level : NoteTree.Level) (left right : NoteTree.Node),
    NoteTree.referenceMerge s level.val left right =
      p.merkleCRH level.val (canonicalBits left) (canonicalBits right)

def ordered (position : Nat) (child sibling : α) : α × α :=
  if position % 2 = 0 then (child, sibling) else (sibling, child)

def canonicalPair (children : NoteTree.Node × NoteTree.Node) : ScalarBits × ScalarBits :=
  (canonicalBits children.1, canonicalBits children.2)

def evalQuery (p : Statement.Primitives) (level : Nat) (query : ScalarBits × ScalarBits) :
    BaseField := p.merkleCRH level query.1 query.2

/-- The raw ordered query occurs on a derivation of the permissive circuit
walk. At the queried level the derivation can take the zero shortcut or
continue to the specified anchor. Nothing after a shortcut is required. -/
inductive WalkQuery (p : Statement.Primitives) (anchor : BaseField) :
    Nat → Nat → BaseField → List BaseField → Nat → (ScalarBits × ScalarBits) → Prop where
  | here {position level node sibling rest} (a b : ScalarBits)
      (child : Statement.baseOfNat a.val = node) (other : Statement.baseOfNat b.val = sibling)
      (proceeds : evalQuery p level (ordered position a b) = 0 ∨
        MerkleWalk p true (position / 2) (level + 1)
          (evalQuery p level (ordered position a b)) rest anchor) :
      WalkQuery p anchor position level node (sibling :: rest) level (ordered position a b)
  | later {position level node sibling rest height query} (a b : ScalarBits)
      (child : Statement.baseOfNat a.val = node) (other : Statement.baseOfNat b.val = sibling)
      (tail : WalkQuery p anchor (position / 2) (level + 1)
        (evalQuery p level (ordered position a b)) rest height query) :
      WalkQuery p anchor position level node (sibling :: rest) height query

private theorem walk_cons {p : Statement.Primitives} {position level node sibling rest anchor} :
    MerkleWalk p true position level node (sibling :: rest) anchor ↔
      ∃ a b : ScalarBits, Statement.baseOfNat a.val = node ∧ Statement.baseOfNat b.val = sibling ∧
        (evalQuery p level (ordered position a b) = 0 ∨
          MerkleWalk p true (position / 2) (level + 1)
            (evalQuery p level (ordered position a b)) rest anchor) := by
  by_cases side : position % 2 = 0 <;> simp [MerkleWalk, evalQuery, ordered, side]

theorem WalkQuery.valid {p : Statement.Primitives} {anchor pos level node siblings height query}
    (visit : WalkQuery p anchor pos level node siblings height query) :
    MerkleWalk p true pos level node siblings anchor := by
  induction visit with
  | here a b child other proceeds => exact walk_cons.mpr ⟨a, b, child, other, proceeds⟩
  | later a b child other _ ih => exact walk_cons.mpr ⟨a, b, child, other, .inr ih⟩

private def foldPath (merge : Nat → α → α → α) : Nat → Nat → α → List α → α
  | _, _, node, [] => node
  | position, level, node, sibling :: rest =>
    let pair := ordered position node sibling
    foldPath merge (position / 2) (level + 1) (merge level pair.1 pair.2) rest

/-- Read the canonical raw query after descending to the indexed source
interval and walking its canonical siblings up to the requested height. -/
def queryAt (merge : Nat → NoteTree.Node → NoteTree.Node → NoteTree.Node) :
    Nat → Nat → NoteTree.Node → List NoteTree.Node → Nat → Option (ScalarBits × ScalarBits)
  | _, _, _, [], _ => none
  | pos, level, node, sibling :: rest, offset =>
    let pair := ordered pos node sibling
    match offset with
    | 0 => some (canonicalPair pair)
    | n + 1 => queryAt merge (pos / 2) (level + 1) (merge level pair.1 pair.2) rest n

def referenceQuery (s : NoteTree.Sinsemilla) (leaves : List NoteTree.Node) (position : Nat)
    (level : NoteTree.Level) : Option (ScalarBits × ScalarBits) :=
  queryAt (NoteTree.referenceMerge s) position 0
    (leaves[position]?.getD NoteTree.uncommitted)
    (NoteTree.Witness.referenceSiblings (NoteTree.referenceMerge s) NoteTree.uncommitted
      NoteTree.depth leaves position) level.val

/-- Zero is the statement compressor's exceptional result. A noncanonical
raw input is permitted by the circuit's field constraints. A collision, by
contrast, asserts distinct exact ordered input pairs and equal **nonzero**
outputs of the same personalized compressor. -/
inductive CompressionFault (p : Statement.Primitives) (level : NoteTree.Level)
    (actual reference : ScalarBits × ScalarBits) : Prop where
  | zero (result : evalQuery p level.val actual = 0)
  | noncanonical (left : Statement.pallasQ ≤ actual.1.val ∨ Statement.pallasQ ≤ actual.2.val)
  | collision (different : actual ≠ reference)
      (same : evalQuery p level.val actual = evalQuery p level.val reference)
      (nonzero : evalQuery p level.val actual ≠ 0)

/-- An exceptional or conflicting query at one of the actual path's levels,
paired with the canonical source query at the same position and level. -/
def PathFailure (s : NoteTree.Sinsemilla) (p : Statement.Primitives) (leaves : List NoteTree.Node)
    (path : Statement.MerklePath) (leaf : BaseField) : Prop :=
  ∃ (level : NoteTree.Level) (actual reference : ScalarBits × ScalarBits),
    WalkQuery p (NoteTree.interval (NoteTree.referenceMerge s) NoteTree.uncommitted NoteTree.depth leaves)
      path.position.toNat 0 leaf path.siblings level.val actual ∧
    referenceQuery s leaves path.position.toNat level = some reference ∧
    CompressionFault p level actual reference

private theorem foldPath_append (merge : Nat → α → α → α) (pos level : Nat)
    (node : α) (xs ys : List α) :
    foldPath merge pos level node (xs ++ ys) =
      foldPath merge (pos / NoteTree.capacity xs.length) (level + xs.length)
        (foldPath merge pos level node xs) ys := by
  induction xs generalizing pos level node with
  | nil => simp [foldPath]
  | cons a xs ih =>
    simp only [List.cons_append, List.length_cons, foldPath, ih, Nat.div_div_eq_div_mul,
      NoteTree.capacity, Nat.pow_succ, Nat.mul_comm 2]
    rw [show level + 1 + xs.length = level + (xs.length + 1) by omega]

private theorem foldPath_add_width (merge : Nat → α → α → α) (pos level : Nat)
    (node : α) (xs : List α) :
    foldPath merge (pos + NoteTree.capacity xs.length) level node xs =
      foldPath merge pos level node xs := by
  induction xs generalizing pos level node with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons, NoteTree.capacity_succ, foldPath, ordered]
    have rem : (pos + (NoteTree.capacity xs.length + NoteTree.capacity xs.length)) % 2 = pos % 2 := by omega
    have div : (pos + (NoteTree.capacity xs.length + NoteTree.capacity xs.length)) / 2 =
        pos / 2 + NoteTree.capacity xs.length := by omega
    rw [rem, div, ih]

private theorem reference_fold (merge : Nat → α → α → α) (unfilled : α) (height : Nat)
    (leaves : List α) (pos : Nat) (fits : leaves.length ≤ NoteTree.capacity height)
    (range : pos < NoteTree.capacity height) :
    foldPath merge pos 0 (leaves[pos]?.getD unfilled)
      (NoteTree.Witness.referenceSiblings merge unfilled height leaves pos) =
        NoteTree.interval merge unfilled height leaves := by
  induction height generalizing leaves pos with
  | zero =>
    have zero : pos = 0 := by simpa using range
    subst pos
    cases leaves <;> rfl
  | succ h ih =>
    rw [NoteTree.capacity_succ] at fits range
    by_cases side : pos < NoteTree.capacity h
    · have sub := ih (leaves.take (NoteTree.capacity h)) pos (List.length_take_le _ _) side
      have div : pos / NoteTree.capacity h = 0 := Nat.div_eq_of_lt side
      rw [NoteTree.Witness.referenceSiblings, ite_eq_left side, foldPath_append,
        NoteTree.Witness.referenceSiblings_length, div, Nat.zero_add,
        ← List.getElem?_take_of_lt side, sub]
      simp [foldPath, ordered, NoteTree.interval]
    · have lo := Nat.le_of_not_gt side
      have fitRight : (leaves.drop (NoteTree.capacity h)).length ≤ NoteTree.capacity h := by
        simp; omega
      have rem : pos - NoteTree.capacity h < NoteTree.capacity h := by omega
      have sub := ih (leaves.drop (NoteTree.capacity h)) (pos - NoteTree.capacity h) fitRight rem
      have div : pos / NoteTree.capacity h = 1 :=
        Nat.div_eq_of_lt_le (by simpa using lo) (by simpa [Nat.two_mul] using range)
      have read : (leaves.drop (NoteTree.capacity h))[pos - NoteTree.capacity h]? = leaves[pos]? := by
        rw [List.getElem?_drop, Nat.add_sub_of_le lo]
      rw [NoteTree.Witness.referenceSiblings, ite_eq_right side, foldPath_append,
        NoteTree.Witness.referenceSiblings_length, div, Nat.zero_add, ← read]
      have shift := foldPath_add_width merge (pos - NoteTree.capacity h) 0
        ((leaves.drop (NoteTree.capacity h))[pos - NoteTree.capacity h]?.getD unfilled)
        (NoteTree.Witness.referenceSiblings merge unfilled h (leaves.drop (NoteTree.capacity h))
          (pos - NoteTree.capacity h))
      rw [NoteTree.Witness.referenceSiblings_length, Nat.sub_add_cancel lo] at shift
      rw [shift, sub]
      simp [foldPath, ordered, NoteTree.interval]

private theorem eval_canonical (compatible : CompressionAgreement s p) {level : Nat}
    (bounded : level < NoteTree.depth) (pair : NoteTree.Node × NoteTree.Node) :
    evalQuery p level (canonicalPair pair) = NoteTree.referenceMerge s level pair.1 pair.2 :=
  (compatible ⟨level, bounded⟩ pair.1 pair.2).symm

private theorem canonical_ordered (position : Nat) (node sibling : NoteTree.Node) :
    ordered position (canonicalBits node) (canonicalBits sibling) =
      canonicalPair (ordered position node sibling) := by
  by_cases side : position % 2 = 0 <;> simp [ordered, canonicalPair, side]

private theorem selected_eq {pos : Nat} {a b : ScalarBits} {expected sibling : NoteTree.Node}
    (same : ordered pos a b = canonicalPair (ordered pos expected sibling)) :
    Statement.baseOfNat a.val = expected := by
  rw [← canonical_ordered] at same
  by_cases side : pos % 2 = 0
  · have eq : a = canonicalBits expected := by simpa [ordered, side] using congrArg Prod.fst same
    rw [eq, decode_canonicalBits]
  · have eq : a = canonicalBits expected := by simpa [ordered, side] using congrArg Prod.snd same
    rw [eq, decode_canonicalBits]

-- The pinned upstream `Security/Ledger/Merkle.lean` at
-- 6ea8611d82582c0a4666332b7dd0c83f9e31642b compares the ordered queries at an
-- equal parent. Here the circuit walk builds from the leaf, so compare on
-- return from the tail. The source is a padded list tree with a totalized
-- compressor, and a circuit walk can stop at zero: neither the upstream
-- defined-tree nor strict-path premise is available.
private theorem reduce_walk (compatible : CompressionAgreement s p)
    {position level : Nat} {node expected : BaseField} {siblings source : List BaseField}
    (lengths : siblings.length = source.length) (bounded : level + source.length ≤ NoteTree.depth)
    (valid : MerkleWalk p true position level node siblings
      (foldPath (NoteTree.referenceMerge s) position level expected source)) :
    node = expected ∨ ∃ (height : NoteTree.Level) (actual reference : ScalarBits × ScalarBits),
      WalkQuery p (foldPath (NoteTree.referenceMerge s) position level expected source)
        position level node siblings height.val actual ∧
      queryAt (NoteTree.referenceMerge s) position level expected source (height.val - level) =
        some reference ∧ level ≤ height.val ∧ CompressionFault p height actual reference := by
  induction siblings generalizing position level node expected source with
  | nil =>
    have empty : source = [] := List.length_eq_zero_iff.mp lengths.symm
    subst source
    exact .inl valid
  | cons sibling rest ih =>
    cases source with
    | nil => simp at lengths
    | cons refSibling refRest =>
      obtain ⟨a, b, child, other, proceeds⟩ := walk_cons.mp valid
      let actual := ordered position a b
      let pair := ordered position expected refSibling
      let canon := canonicalPair pair
      have below : level < NoteTree.depth := by simp at bounded; omega
      let height : NoteTree.Level := ⟨level, below⟩
      have here : WalkQuery p (foldPath (NoteTree.referenceMerge s) position level expected (refSibling :: refRest))
          position level node (sibling :: rest) level actual :=
        .here a b child other proceeds
      have fault (bad : CompressionFault p height actual canon) :
          ∃ (height : NoteTree.Level) (actual reference : ScalarBits × ScalarBits),
            WalkQuery p (foldPath (NoteTree.referenceMerge s) position level expected (refSibling :: refRest))
              position level node (sibling :: rest) height.val actual ∧
            queryAt (NoteTree.referenceMerge s) position level expected (refSibling :: refRest) (height.val - level) =
              some reference ∧ level ≤ height.val ∧ CompressionFault p height actual reference :=
        ⟨height, actual, canon, here, by simp [height, queryAt, canon, pair], Nat.le_refl _, bad⟩
      by_cases zero : evalQuery p level actual = 0
      · exact .inr (fault (.zero zero))
      by_cases noncanonical : Statement.pallasQ ≤ actual.1.val ∨ Statement.pallasQ ≤ actual.2.val
      · exact .inr (fault (.noncanonical noncanonical))
      have tail := proceeds.resolve_left zero
      have shorter : rest.length = refRest.length := by simpa using lengths
      have fit : level + 1 + refRest.length ≤ NoteTree.depth := by simp at bounded; omega
      rcases ih shorter fit tail with equal | ⟨top, q, ref, visit, queried, lo, bad⟩
      · by_cases same : actual = canon
        · exact .inl (child.symm.trans (selected_eq same))
        · exact .inr (fault (.collision same (equal.trans (eval_canonical compatible below pair).symm) zero))
      · have step : top.val - level = (top.val - (level + 1)) + 1 := by omega
        exact .inr ⟨top, q, ref, .later a b child other visit,
          by rw [step]; exact queried, by omega, bad⟩

/-- A valid permissive circuit path identifies the exact list entry, identifies
the prescribed padding at an unused position, or exhibits a finite failure at
one actual compression. The top-down equality argument does not require the
source tree or the supplied path to be globally defined or collision-free. -/
theorem path_origin {s : NoteTree.Sinsemilla} {p : Statement.Primitives} {leaves : List NoteTree.Node}
    {path : Statement.MerklePath} {leaf : BaseField}
    (compatible : CompressionAgreement s p) (bound : leaves.length ≤ NoteTree.capacity NoteTree.depth)
    (valid : path.Valid p leaf
      (NoteTree.interval (NoteTree.referenceMerge s) NoteTree.uncommitted NoteTree.depth leaves)) :
    leaves[path.position.toNat]? = some leaf ∨
      (leaf = NoteTree.uncommitted ∧ leaves.length ≤ path.position.toNat) ∨ PathFailure s p leaves path leaf := by
  let pos := path.position.toNat
  have range : pos < NoteTree.capacity NoteTree.depth := path.position.toNat_lt
  let source := NoteTree.Witness.referenceSiblings (NoteTree.referenceMerge s) NoteTree.uncommitted
    NoteTree.depth leaves pos
  have length : source.length = NoteTree.depth := NoteTree.Witness.referenceSiblings_length ..
  have root := reference_fold (NoteTree.referenceMerge s) NoteTree.uncommitted NoteTree.depth leaves pos bound range
  unfold Statement.MerklePath.Valid at valid
  rw [← root] at valid
  rcases reduce_walk compatible (path.depth.trans length.symm)
    (by simpa only [Nat.zero_add, length] using Nat.le_refl NoteTree.depth) valid with
    equal | ⟨level, actual, reference, visit, query, _, failure⟩
  · cases read : leaves[pos]? with
    | none => exact .inr (.inl ⟨by simpa [read] using equal, List.getElem?_eq_none_iff.mp read⟩)
    | some node => exact .inl (congrArg some (by simpa [read] using equal.symm))
  · exact .inr (.inr ⟨level, actual, reference, by rwa [root] at visit,
      by simpa only [referenceQuery, Nat.sub_zero] using query, failure⟩)

/-- Excluding just the path's finite failure and padding alternatives gives
an inserted leaf. In particular a nonpadding leaf needs no separate premise
about the path's position being an occupied index. -/
theorem path_origin_of_no_failure (compatible : CompressionAgreement s p)
    (bound : leaves.length ≤ NoteTree.capacity NoteTree.depth)
    (valid : path.Valid p leaf
      (NoteTree.interval (NoteTree.referenceMerge s) NoteTree.uncommitted NoteTree.depth leaves))
    (noFailure : ¬ PathFailure s p leaves path leaf) (notPadding : leaf ≠ NoteTree.uncommitted) :
    leaves[path.position.toNat]? = some leaf :=
  (path_origin compatible bound valid).resolve_right (fun failure =>
    failure.elim (fun padding => notPadding padding.1) noFailure)

private theorem canonical_walk (compatible : CompressionAgreement s p)
    (position level : Nat) (node : BaseField) (siblings : List BaseField)
    (bounded : level + siblings.length ≤ NoteTree.depth) :
    MerkleWalk p true position level node siblings
      (foldPath (NoteTree.referenceMerge s) position level node siblings) := by
  induction siblings generalizing position level node with
  | nil => rfl
  | cons sibling rest ih =>
    apply walk_cons.mpr
    refine ⟨canonicalBits node, canonicalBits sibling, decode_canonicalBits _, decode_canonicalBits _, .inr ?_⟩
    rw [canonical_ordered, eval_canonical compatible (by simp at bounded; omega), foldPath]
    exact ih _ _ _ (by simp at bounded; omega)

/-- A constructive positive specialization: an independently constructed
canonical inclusion path gives the permissive circuit relation by supplying
canonical decompositions at every level, without any nonzero or binding
assumption. The resulting lookup is the same precise indexed occurrence. -/
theorem canonical_path_valid (compatible : CompressionAgreement s p)
    {path : Statement.MerklePath} {stored : NoteTree.Witness.Path NoteTree.Node}
    (inclusion : NoteTree.Witness.Inclusion (NoteTree.referenceMerge s) NoteTree.uncommitted
      NoteTree.depth leaves path.position.toNat stored)
    (siblings : path.siblings = stored.siblings) : path.Valid p stored.leaf stored.root := by
  have range : path.position.toNat < NoteTree.capacity NoteTree.depth := path.position.toNat_lt
  have root := reference_fold (NoteTree.referenceMerge s) NoteTree.uncommitted NoteTree.depth
    leaves path.position.toNat inclusion.withinCapacity range
  rw [inclusion.leaf, Option.getD_some, ← inclusion.siblings, ← siblings, ← inclusion.root] at root
  unfold Statement.MerklePath.Valid
  rw [← root]
  exact canonical_walk compatible _ _ _ _ (by simp [path.depth, NoteTree.depth])

end Zcash.Chain.Historical.Lifecycle
