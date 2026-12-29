module

public import Zcash.Chain.Historical.SproutJoinSplit

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Types Zcash.Pools.Sprout
open Statement (Slot nullifierAt)

namespace SproutNullifiers

/-- The selected old slot's public nullifier, without any condition on its value or path flag. -/
def atSlot (row : SproutSource.Occurrence) (slot : Slot) : Hash32 :=
  if slot = 0 then row.description.scalars.nullifiers.1 else row.description.scalars.nullifiers.2

/-- Block-local insertion ordinal in original row order, first slot before second. -/
def index (rowIndex : Nat) (slot : Slot) : Nat := 2 * rowIndex + slot.val

theorem index_inj {i j : Nat} {s t : Slot} (same : index i s = index j t) :
    i = j ∧ s = t := by
  have sb := s.isLt
  have tb := t.isLt
  unfold index at same
  exact ⟨by omega, Fin.ext (by omega)⟩

private def pair (split : JoinSplit) : List Hash32 := [split.nullifiers.1, split.nullifiers.2]

/-- Both nullifiers of every original row are included; not a set and not a
readback from a proof provider. -/
def ordered : List SproutSource.Occurrence → List Hash32
  | [] => []
  | row :: rest => (atSlot row 0) :: (atSlot row 1) :: ordered rest

@[simp] theorem ordered_length (rows : List SproutSource.Occurrence) :
    (ordered rows).length = 2 * rows.length := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simp only [ordered, List.length_cons, ih]; omega

theorem ordered_at {rows : List SproutSource.Occurrence} {i : Nat} {row : SproutSource.Occurrence}
    (atRow : rows[i]? = some row) (slot : Slot) :
    (ordered rows)[index i slot]? = some (atSlot row slot) := by
  induction rows generalizing i with
  | nil => simp at atRow
  | cons first rows ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at atRow
          subst first
          have slots : slot = 0 ∨ slot = 1 := by
            have bound := slot.isLt
            rcases (show slot.val = 0 ∨ slot.val = 1 by omega) with zero | one
            · exact Or.inl (Fin.ext zero)
            · exact Or.inr (Fin.ext one)
          rcases slots with rfl | rfl <;> rfl
      | succ i =>
          simp only [List.getElem?_cons_succ] at atRow
          have next : index (i + 1) slot = index i slot + 2 := by unfold index; omega
          simpa only [ordered, next, Nat.add_succ, List.getElem?_cons_succ] using ih atRow

theorem atSlot_logicalInputs (row : SproutSource.Occurrence) (hSig : JoinSplitPlan.HDigest) (slot : Slot) :
    atSlot row slot = nullifierAt (JoinSplitPlan.logicalInputs row.description hSig) slot := by
  simp only [atSlot, nullifierAt, JoinSplitPlan.logicalInputs]

private theorem forTransaction_nullifiers (tx index : Nat) (splits : List JoinSplit) :
    (semanticAllJoinSplits.forTransaction tx index splits).flatMap (fun entry => pair entry.2.2) =
      splits.flatMap pair := by
  induction splits generalizing index with
  | nil => rfl
  | cons split splits ih => simp [semanticAllJoinSplits.forTransaction, ih]

private theorem semantic_nullifiers (index : Nat) (transactions : List Transaction) :
    (semanticAllJoinSplits.go index transactions).flatMap (fun entry => pair entry.2.2) =
      transactions.flatMap (fun tx => tx.joinSplits.flatMap pair) := by
  induction transactions generalizing index with
  | nil => rfl
  | cons tx transactions ih =>
      simp [semanticAllJoinSplits.go, List.flatMap_append, forTransaction_nullifiers, ih]

/-- Alignment is with the very same transaction fold that checks and inserts
nullifiers, retaining original transaction and JoinSplit order. -/
theorem projection_agrees {sha blake cursor projection}
    (source : MixedBlockProjection.Source sha blake cursor projection) :
    ordered (SproutSource.fromOriginal projection) =
      projection.block.transactions.flatMap (fun tx =>
        tx.joinSplits.flatMap fun split => [split.nullifiers.1, split.nullifiers.2]) := by
  have triples := SproutSource.triples_of_fieldsAgree (SproutSource.mixed_fieldsAgree source)
  have project (rows : List SproutSource.Occurrence) :
      ordered rows = (rows.map SproutSource.Occurrence.triple).flatMap (fun entry => pair entry.2.2) := by
    induction rows with
    | nil => rfl
    | cons row rest ih =>
        rw [ordered, List.map_cons, List.flatMap_cons, ← ih]
        rfl
  calc
    _ = ((SproutSource.fromOriginal projection).map SproutSource.Occurrence.triple).flatMap
          (fun entry => pair entry.2.2) := project _
    _ = _ := by rw [triples]; exact semantic_nullifiers 0 _

end SproutNullifiers

/-- Original Sprout nullifiers of one completed block in installation order. -/
def Accepted.sproutNullifiers (accepted : Accepted) : List Hash32 :=
  SproutNullifiers.ordered (SproutSource.fromOriginal accepted.commitments.projection)

end Zcash.Validation.Historical.MixedBlockValidation
