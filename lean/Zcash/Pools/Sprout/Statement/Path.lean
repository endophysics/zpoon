module

public import Zcash.Pools.Sprout.Statement.Relation
public import Zcash.Pools.Sprout.NoteTree.Proofs

@[expose] public section

namespace Zcash.Pools.Sprout.Statement

open Zcash.Types
open Zcash.Validation.Historical.JoinSplitPlan (PublicInputs)

/-- The state of the supplied leaf-to-root fold after `height` compressions. -/
def AuthenticationPath.nodeAt (path : AuthenticationPath) (leaf : Hash32)
    (height : Nat) (bound : height ≤ NoteTree.depth) : Hash32 :=
  Nat.fold height (fun i low node =>
    let sibling := path.siblings.get ⟨i, Nat.lt_of_lt_of_le low bound⟩
    if path.position.val.testBit i then NoteTree.compress sibling node
    else NoteTree.compress node sibling) leaf

theorem AuthenticationPath.nodeAt_depth (path : AuthenticationPath) (leaf : Hash32) :
    path.nodeAt leaf NoteTree.depth (Nat.le_refl _) = path.root leaf := by
  rw [nodeAt, Nat.fold_eq_finRange_foldl]
  rfl

/-- The ordered inputs of the actual witness compression at this level. -/
def AuthenticationPath.inputs (path : AuthenticationPath) (leaf : Hash32)
    (level : Fin NoteTree.depth) : Hash32 × Hash32 :=
  let node := path.nodeAt leaf level.val (Nat.le_of_lt level.isLt)
  let sibling := path.siblings.get level
  if path.position.val.testBit level.val then (sibling, node) else (node, sibling)

theorem AuthenticationPath.nodeAt_succ (path : AuthenticationPath) (leaf : Hash32)
    (level : Fin NoteTree.depth) :
    path.nodeAt leaf (level.val + 1) level.isLt =
      NoteTree.compress (path.inputs leaf level).1 (path.inputs leaf level).2 := by
  simp only [nodeAt, Nat.fold_succ, inputs]
  split <;> rfl

private def pathHalf (right : Bool) (width : Nat) (leaves : List Hash32) : List Hash32 :=
  if right then leaves.drop width else leaves.take width

/-- The two actual child roots at `level` in the reference tree for this
position. Descent uses the position bits from the top; each child root uses
Sprout's existing padded interval semantics. -/
def referenceInputs (position : Nat) : (height : Nat) → List Hash32 → Fin height → Hash32 × Hash32
  | 0, _, level => Fin.elim0 level
  | height + 1, leaves, level =>
    if lower : level.val < height then
      referenceInputs position height
        (if position.testBit height then leaves.drop (2 ^ height) else leaves.take (2 ^ height))
        ⟨level.val, lower⟩
    else
      (NoteTree.referenceInterval height (leaves.take (2 ^ height)),
       NoteTree.referenceInterval height (leaves.drop (2 ^ height)))

private theorem pathHalf_lookup (position height : Nat) (leaves : List Hash32) :
    (pathHalf (position.testBit height) (2 ^ height) leaves)[position % 2 ^ height]? =
      leaves[position % 2 ^ (height + 1)]? := by
  have splitIndex : position % 2 ^ (height + 1) =
      2 ^ height * (position.testBit height).toNat + position % 2 ^ height := by
    rw [Nat.mod_pow_succ, Nat.add_comm, Nat.toNat_testBit]
  rw [splitIndex]
  cases bit : position.testBit height with
  | false => simp [pathHalf, List.getElem?_take_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))]
  | true => simp [pathHalf, List.getElem?_drop]

private theorem referenceInterval_succ (height : Nat) (leaves : List Hash32) :
    NoteTree.referenceInterval (height + 1) leaves =
      NoteTree.compress (NoteTree.referenceInterval height (leaves.take (2 ^ height)))
        (NoteTree.referenceInterval height (leaves.drop (2 ^ height))) := by
  rw [NoteTree.compress_eq_model]
  rfl

/-- A disagreement is localized to one actual compression, with both
ordered pairs fixed by the witness and the represented tree at its index. -/
def PathCollision (path : AuthenticationPath) (leaf : Hash32) (leaves : List Hash32) : Prop :=
  ∃ level : Fin NoteTree.depth,
    let supplied := path.inputs leaf level
    let canonical := referenceInputs path.position.val NoteTree.depth leaves level
    supplied ≠ canonical ∧ NoteTree.compress supplied.1 supplied.2 =
      NoteTree.compress canonical.1 canonical.2

private theorem compareAt (path : AuthenticationPath) (leaf : Hash32)
    (height : Nat) (bound : height ≤ NoteTree.depth) (leaves : List Hash32)
    (rootEq : path.nodeAt leaf height bound = NoteTree.referenceInterval height leaves) :
    (leaf = (leaves[path.position.val % 2 ^ height]?).getD NoteTree.uncommitted ∧
      ∀ level : Fin height, path.inputs leaf (level.castLE bound) =
        referenceInputs path.position.val height leaves level) ∨
    (∃ level : Fin height,
      let supplied := path.inputs leaf (level.castLE bound)
      let canonical := referenceInputs path.position.val height leaves level
      supplied ≠ canonical ∧ NoteTree.compress supplied.1 supplied.2 =
        NoteTree.compress canonical.1 canonical.2) := by
  induction height generalizing leaves with
  | zero =>
    left
    refine ⟨?_, fun level => Fin.elim0 level⟩
    simpa [AuthenticationPath.nodeAt, NoteTree.referenceInterval,
      Zcash.Pools.Orchard.NoteTree.interval, Nat.mod_one, List.head?_eq_getElem?] using rootEq
  | succ height ih =>
    let level : Fin (height + 1) := Fin.last height
    have topRef : referenceInputs path.position.val (height + 1) leaves level =
        (NoteTree.referenceInterval height (leaves.take (2 ^ height)),
         NoteTree.referenceInterval height (leaves.drop (2 ^ height))) := by
      simp [referenceInputs, level]
    have equalResult :
        NoteTree.compress (path.inputs leaf (level.castLE bound)).1
          (path.inputs leaf (level.castLE bound)).2 =
        NoteTree.compress (referenceInputs path.position.val (height + 1) leaves level).1
          (referenceInputs path.position.val (height + 1) leaves level).2 := by
      rw [topRef, ← referenceInterval_succ]
      exact (path.nodeAt_succ leaf (level.castLE bound)).symm.trans rootEq
    by_cases same : path.inputs leaf (level.castLE bound) =
        referenceInputs path.position.val (height + 1) leaves level
    · have down : height ≤ NoteTree.depth := Nat.le_trans (Nat.le_succ _) bound
      have selected := congrArg (fun pair : Hash32 × Hash32 =>
        if path.position.val.testBit height then pair.2 else pair.1) same
      have childEq : path.nodeAt leaf height down = NoteTree.referenceInterval height
          (pathHalf (path.position.val.testBit height) (2 ^ height) leaves) := by
        rw [topRef] at selected
        cases bit : path.position.val.testBit height <;>
          simpa [AuthenticationPath.inputs, pathHalf, level, bit] using selected
      rcases ih down _ childEq with ⟨leafEq, pairsEq⟩ | ⟨lower, distinct, collapse⟩
      · left
        refine ⟨leafEq.trans (congrArg (·.getD NoteTree.uncommitted)
          (pathHalf_lookup path.position.val height leaves)), ?_⟩
        intro here
        by_cases short : here.val < height
        · have atLower : here.castLE bound = (⟨here.val, short⟩ : Fin height).castLE down := Fin.ext rfl
          simpa only [referenceInputs, dite_eq_left short, pathHalf, atLower] using
            pairsEq ⟨here.val, short⟩
        · have atTop : here = level := Fin.ext (by dsimp [level]; omega)
          simpa [atTop] using same
      · right
        refine ⟨lower.castSucc, ?_⟩
        have atLower : lower.castSucc.castLE bound = lower.castLE down := Fin.ext rfl
        simpa only [referenceInputs, Fin.val_castSucc, dite_eq_left lower.isLt, pathHalf, atLower] using
          And.intro distinct collapse
    · exact Or.inr ⟨level, same, equalResult⟩

/-- Equal roots either agree at the leaf and at every ordered child pair, or
have a concrete compression disagreement with equal outputs. The position
comes from the original witness, never from a search over equal leaves. -/
theorem AuthenticationPath.compare_root (path : AuthenticationPath) (leaf : Hash32)
    (leaves : List Hash32) (rootEq : path.root leaf = NoteTree.referenceRoot leaves) :
    (leaf = (leaves[path.position.val]?).getD NoteTree.uncommitted ∧
      ∀ level : Fin NoteTree.depth, path.inputs leaf level =
        referenceInputs path.position.val NoteTree.depth leaves level) ∨
      PathCollision path leaf leaves := by
  simpa only [nodeAt_depth, NoteTree.referenceRoot, Nat.mod_eq_of_lt path.position.isLt, Fin.castLE_refl,
    PathCollision] using compareAt path leaf NoteTree.depth (Nat.le_refl _) leaves
      ((path.nodeAt_depth leaf).trans rootEq)

/-- In particular, even a wrong sibling above a correct leaf cannot be
ignored: under root agreement it implies a collision on the compared path. -/
theorem AuthenticationPath.collision_of_input_mismatch (path : AuthenticationPath) (leaf : Hash32)
    (leaves : List Hash32) (rootEq : path.root leaf = NoteTree.referenceRoot leaves)
    (level : Fin NoteTree.depth) (wrong : path.inputs leaf level ≠
      referenceInputs path.position.val NoteTree.depth leaves level) : PathCollision path leaf leaves :=
  (path.compare_root leaf leaves rootEq).resolve_left fun agrees => wrong (agrees.2 level)

/-- A leaf at the witness's actual position, or one of the two precise
obstacles to deriving a creator. Unfilled positions require a note whose
actual commitment is the reserved uncommitted node, not merely a zero value. -/
inductive PathOutcome (old : OldNote) (leaves : List Hash32) : Prop where
  | indexed (atPosition : leaves[old.path.position.val]? = some old.note.commitment)
  | collision (event : PathCollision old.path old.note.commitment leaves)
  | unfilled (absent : leaves[old.path.position.val]? = none)
      (preimage : old.note.commitment = NoteTree.uncommitted)

theorem PathOutcome.indexedLeaf {old : OldNote} {leaves : List Hash32}
    (outcome : PathOutcome old leaves) (noCollision : ¬ PathCollision old.path old.note.commitment leaves)
    (noPadding : ¬ (leaves[old.path.position.val]? = none ∧ old.note.commitment = NoteTree.uncommitted)) :
    leaves[old.path.position.val]? = some old.note.commitment := by
  cases outcome with
  | indexed atPosition => exact atPosition
  | collision event => exact (noCollision event).elim
  | unfilled absent preimage => exact (noPadding ⟨absent, preimage⟩).elim

/-- Applies to the selected tree's own ordered leaf prefix. It makes no
assumption of path membership or uniqueness of roots or commitments. -/
theorem Holds.pathOutcome {p : PublicInputs} {w : Witness} (h : Holds p w) (i : Slot)
    {frontier : ByteArray} {leafCount : Nat} {leaves : List Hash32}
    (interp : NoteTree.Interprets p.anchor frontier leafCount leaves)
    (enforced : (w.old i).enforcePath = true) : PathOutcome (w.old i) leaves := by
  obtain ⟨_, _, _, anchorEq, _⟩ := interp
  have rootEq := (h.membership i enforced).trans anchorEq
  rcases (w.old i).path.compare_root (w.old i).note.commitment leaves rootEq with leafEq | collision
  · cases atPosition : leaves[(w.old i).path.position.val]? with
    | none => exact .unfilled atPosition (by simpa [atPosition] using leafEq.1)
    | some leaf =>
      have noteEq : (w.old i).note.commitment = leaf := by simpa [atPosition] using leafEq.1
      exact .indexed (atPosition.trans (congrArg some noteEq.symm))
  · exact .collision collision

theorem Holds.pathOutcome_of_nonzero {p : PublicInputs} {w : Witness} (h : Holds p w) (i : Slot)
    {frontier : ByteArray} {leafCount : Nat} {leaves : List Hash32}
    (interp : NoteTree.Interprets p.anchor frontier leafCount leaves)
    (nonzero : (w.old i).note.value ≠ 0) : PathOutcome (w.old i) leaves :=
  h.pathOutcome i interp (h.enforcement i nonzero)

/-- A false flag waives only this path conclusion, and only for a zero-valued
slot. A voluntarily enforced zero-valued slot goes through the full bridge. -/
theorem Holds.pathOutcome_or_waiver {p : PublicInputs} {w : Witness} (h : Holds p w) (i : Slot)
    {frontier : ByteArray} {leafCount : Nat} {leaves : List Hash32}
    (interp : NoteTree.Interprets p.anchor frontier leafCount leaves) :
    PathOutcome (w.old i) leaves ∨ ((w.old i).note.value = 0 ∧ (w.old i).enforcePath = false) := by
  cases flag : (w.old i).enforcePath with
  | false =>
    right
    refine ⟨?_, rfl⟩
    by_cases zero : (w.old i).note.value = 0
    · exact zero
    · have enforced := h.enforcement i zero
      simp [flag] at enforced
  | true => exact Or.inl (h.pathOutcome i interp flag)

end Zcash.Pools.Sprout.Statement
