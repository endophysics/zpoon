module

public import Zcash.Chain.Historical.SproutLifecycle.Insertion
import Mathlib.Data.List.Nodup
import Zcash.Pools.Sprout.Statement.Agreement
import Zcash.Validation.Historical.Proofs

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Types Zcash.Pools.Sprout Zcash.Validation.Historical
open Statement (Slot Holds)
open MixedBlockValidation
open ShieldedInventory (Exact exact_empty fresh_exact_nodup)

/-- The chronological inventory of exactly this retained path, from the
first connected block through this tip. -/
def Path.sproutNullifiers (path : Path) : List Hash32 :=
  path.records.reverse.flatMap (fun edge => edge.result.sproutNullifiers)

/-- Successful connected installation conserves the entire ordered
inventory, including both slots of every original row, with no repeats. -/
theorem SproutHistory.nullifier_inventory {p script path} (history : SproutHistory p script path) :
    Exact path.state.sprout.nullifiers path.sproutNullifiers ∧ path.sproutNullifiers.Nodup := by
  induction history with
  | genesis init _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, empty, _⟩ :=
        initializeGenesis_success_origin _ _ _ _ init
      refine ⟨?_, by simp [Path.sproutNullifiers]⟩
      simpa [Path.sproutNullifiers, empty] using exact_empty
  | step earlier source _ ih =>
      have fresh := source.nullifier_fold earlier.stateInvariant
      simpa [Path.sproutNullifiers, List.reverse_cons, List.flatMap_append] using
        fresh_exact_nodup fresh ih.1 ih.2

/-- Freshness is relative to this occurrence's owning parent and exact
candidate prefix, not to the state at a historical anchor or the current tip. -/
theorem SproutHistory.nullifier_insertion {p script path} (history : SproutHistory p script path)
    {blockIndex rowIndex : Nat} {edge : Edge} {row : SproutSource.Occurrence}
    (atBlock : path.records.reverse[blockIndex]? = some edge)
    (atRow : (SproutSource.fromOriginal edge.result.commitments.projection)[rowIndex]? = some row)
    (slot : Slot) :
    SproutNullifierInsertion edge.before edge.result (SproutNullifiers.index rowIndex slot)
      (SproutNullifiers.atSlot row slot) := by
  have retained : edge ∈ path.records := by simpa using List.mem_of_getElem? atBlock
  exact (history.edgeSource retained).1.nullifier_insertion (history.edgeBeforeInvariant retained) atRow slot

private theorem equal_coordinate {edges : List Edge}
    (unique : (edges.flatMap fun edge => edge.result.sproutNullifiers).Nodup)
    {i j r t : Nat} {left right : Edge} {first second : SproutSource.Occurrence}
    (atLeft : edges[i]? = some left)
    (leftRow : (SproutSource.fromOriginal left.result.commitments.projection)[r]? = some first)
    (s : Slot)
    (atRight : edges[j]? = some right)
    (rightRow : (SproutSource.fromOriginal right.result.commitments.projection)[t]? = some second)
    (u : Slot) (same : SproutNullifiers.atSlot first s = SproutNullifiers.atSlot second u) :
    (i, r, s) = (j, t, u) := by
  have leftKey : left.result.sproutNullifiers[SproutNullifiers.index r s]? =
      some (SproutNullifiers.atSlot first s) := SproutNullifiers.ordered_at leftRow s
  have rightKey : right.result.sproutNullifiers[SproutNullifiers.index t u]? =
      some (SproutNullifiers.atSlot second u) := SproutNullifiers.ordered_at rightRow u
  induction edges generalizing i j with
  | nil => simp at atLeft
  | cons edge edges ih =>
      obtain ⟨head, tail, separate⟩ := List.nodup_append.mp (by simpa only [List.flatMap_cons] using unique)
      cases i with
      | zero =>
          cases j with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at atLeft atRight
              subst left right
              obtain ⟨_, one⟩ := List.getElem?_eq_some_iff.mp leftKey
              obtain ⟨_, two⟩ := List.getElem?_eq_some_iff.mp rightKey
              obtain ⟨rfl, rfl⟩ := SproutNullifiers.index_inj (head.getElem_inj_iff.mp (one.trans (same.trans two.symm)))
              rfl
          | succ j =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at atLeft
              subst left
              simp only [List.getElem?_cons_succ] at atRight
              exact False.elim (separate _ (List.mem_of_getElem? leftKey) _
                (List.mem_flatMap.mpr ⟨right, List.mem_of_getElem? atRight, List.mem_of_getElem? rightKey⟩) same)
      | succ i =>
          simp only [List.getElem?_cons_succ] at atLeft
          cases j with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at atRight
              subst right
              exact False.elim (separate _ (List.mem_of_getElem? rightKey) _
                (List.mem_flatMap.mpr ⟨left, List.mem_of_getElem? atLeft, List.mem_of_getElem? leftKey⟩) same.symm)
          | succ j =>
              simp only [List.getElem?_cons_succ] at atRight
              have eq := ih tail atLeft atRight
              exact congrArg (fun (n, k, v) => (n + 1, k, v)) eq

/-- Equal nullifiers on one connected branch can only be two selections of the
same block occurrence, original row and old slot. The block ordinal is in
chronological order; neither heights nor hashes identify occurrences. -/
theorem SproutHistory.nullifier_coordinate_eq {p script path} (history : SproutHistory p script path)
    {i j r t : Nat} {left right : Edge} {first second : SproutSource.Occurrence}
    (atLeft : path.records.reverse[i]? = some left)
    (leftRow : (SproutSource.fromOriginal left.result.commitments.projection)[r]? = some first)
    (s : Slot)
    (atRight : path.records.reverse[j]? = some right)
    (rightRow : (SproutSource.fromOriginal right.result.commitments.projection)[t]? = some second)
    (u : Slot) (same : SproutNullifiers.atSlot first s = SproutNullifiers.atSlot second u) :
    (i, r, s) = (j, t, u) :=
  equal_coordinate history.nullifier_inventory.2 atLeft leftRow s atRight rightRow u same

/-- Distinct original input coordinates on the same connected branch cannot
insert the same nullifier. Applies to same-row slots and to distinct rows,
transactions or blocks. It does not compare mutually exclusive branches. -/
theorem SproutHistory.nullifier_ne {p script path} (history : SproutHistory p script path)
    {i j r t : Nat} {left right : Edge} {first second : SproutSource.Occurrence}
    (atLeft : path.records.reverse[i]? = some left)
    (leftRow : (SproutSource.fromOriginal left.result.commitments.projection)[r]? = some first)
    (s : Slot)
    (atRight : path.records.reverse[j]? = some right)
    (rightRow : (SproutSource.fromOriginal right.result.commitments.projection)[t]? = some second)
    (u : Slot) (distinct : (i, r, s) ≠ (j, t, u)) :
    SproutNullifiers.atSlot first s ≠ SproutNullifiers.atSlot second u :=
  fun same => distinct (history.nullifier_coordinate_eq atLeft leftRow s atRight rightRow u same)

/-- Conditional on the assignments satisfying their respective exact checked
calls, distinct input slots cannot use the same (secret, rho). This uses
determinism only, not PRF injectivity. There is no positive-value or enforced
path premise: those conditions do not guard the public nullifier clause. -/
theorem SproutHistory.nullifier_preimage_ne {p script path} (history : SproutHistory p script path)
    {i j r t : Nat} {left right : Edge} {leftTx rightTx : JoinSplitPlan.TransactionCalls}
    {first second : JoinSplitPlan.ProofCall} {w v : Statement.Witness}
    (atLeft : path.records.reverse[i]? = some left)
    (leftRow : (SproutSource.fromOriginal left.result.commitments.projection)[r]? = some first.site)
    (s : Slot) (leftChecked : CheckedJoinSplit p.blake left.result leftTx first)
    (leftHolds : Holds first.input.inputs w)
    (atRight : path.records.reverse[j]? = some right)
    (rightRow : (SproutSource.fromOriginal right.result.commitments.projection)[t]? = some second.site)
    (u : Slot) (rightChecked : CheckedJoinSplit p.blake right.result rightTx second)
    (rightHolds : Holds second.input.inputs v) (distinct : (i, r, s) ≠ (j, t, u)) :
    ((w.old s).secret, (w.old s).note.rho) ≠ ((v.old u).secret, (v.old u).note.rho) := by
  intro same
  have publicEqual := leftHolds.nullifier_eq_of_preimage rightHolds s u
    (congrArg Prod.fst same) (congrArg Prod.snd same)
  rw [leftChecked.source.2.1, rightChecked.source.2.1,
    ← SproutNullifiers.atSlot_logicalInputs first.site first.hSig s,
    ← SproutNullifiers.atSlot_logicalInputs second.site second.hSig u] at publicEqual
  exact history.nullifier_ne atLeft leftRow s atRight rightRow u distinct publicEqual

/-- Failure preserves the original inventory; the healthy replacement is
checked again starting from its own actual cut and has its own inventory. -/
theorem SproutCheckerRefines.nullifier_inventory_after_recovery {p script check}
    (sound : SproutCheckerRefines p script check) {c keys blocks nextKeys nextBlocks}
    (prior : SproutHistory p script c.active)
    (failed : (switchM check c keys blocks).failure ≠ none)
    (healthy : (switchM check (switchM check c keys blocks).published nextKeys nextBlocks).failure = none) :
    let recover := (switchM check c keys blocks).published
    let final := (switchM check recover nextKeys nextBlocks).published.active
    recover.active = c.active ∧ Exact final.state.sprout.nullifiers final.sproutNullifiers ∧
      final.sproutNullifiers.Nodup := by
  have unchanged := atomic_failure failed
  have still : SproutHistory p script (switchM check c keys blocks).published.active := unchanged.symm ▸ prior
  exact ⟨unchanged, (sound.publish still healthy).1.nullifier_inventory⟩

end Zcash.Chain.Historical.Branch
