module

public import Zcash.Chain.Historical.SproutLifecycle.Nullifier
public import Zcash.Validation.Historical.ShieldedInventory

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Types Zcash.Pools.Sprout
open Statement (Slot)
open ShieldedInventory (fresh_cut)

/-- The selected insertion starts at the actual block parent and crosses
exactly the preceding candidate insertions, including a preceding slot of
this same row. The selected authentication anchor supplies no nullifier map. -/
structure SproutNullifierInsertion (before : State) (accepted : Accepted)
    (ordinal : Nat) (key : Hash32) : Prop where
  parentFresh : SourceFreshSproutNullifier before key
  candidateCut : ∃ cut : HashSet,
    SourceFreshEntries before.sprout.nullifiers (accepted.sproutNullifiers.take ordinal) cut ∧
      cut[key]? = none ∧
      SourceFreshEntries (cut.insert key key) (accepted.sproutNullifiers.drop (ordinal + 1))
        accepted.after.sprout.nullifiers
  installed : accepted.after.sprout.nullifiers[key]? = some key

private theorem none_before {before after : HashSet} {keys : List Hash32} {key : Hash32}
    (fresh : SourceFreshEntries before keys after) (absent : after[key]? = none) :
    before[key]? = none := by
  induction fresh with
  | empty => exact absent
  | @add table head keys after missing tail ih =>
      have later := ih absent
      rw [Std.TreeMap.getElem?_insert] at later
      split at later
      · contradiction
      · exact later

private theorem lookup_after {before after : HashSet} {keys : List Hash32} {key value : Hash32}
    (fresh : SourceFreshEntries before keys after) (found : before[key]? = some value) :
    after[key]? = some value := by
  induction fresh with
  | empty => exact found
  | @add table head keys after missing tail ih =>
      apply ih
      rw [Std.TreeMap.getElem?_insert]
      split
      · rename_i same
        have equal : head = key := Std.LawfulEqCmp.eq_of_compare same
        subst head
        rw [missing] at found
        contradiction
      · exact found

theorem SproutAcceptedSource.nullifier_fold {sha blake before cursor time accepted}
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (invariant : StateInvariant before) :
    SourceFreshEntries before.sprout.nullifiers accepted.sproutNullifiers accepted.after.sprout.nullifiers := by
  unfold Accepted.sproutNullifiers Accepted.commitments
  rw [SproutNullifiers.projection_agrees source.prepared.commitments.projection]
  exact (source.installed_fold invariant).nullifiers

/-- The row lookup identifies one original input slot. This theorem uses only
public source data and installation, not a witness or a proof-system claim. -/
theorem SproutAcceptedSource.nullifier_insertion {sha blake before cursor time accepted i row}
    (source : SproutAcceptedSource sha blake before cursor time accepted)
    (invariant : StateInvariant before)
    (atRow : (SproutSource.fromOriginal accepted.commitments.projection)[i]? = some row)
    (slot : Slot) :
    SproutNullifierInsertion before accepted (SproutNullifiers.index i slot)
      (SproutNullifiers.atSlot row slot) := by
  let keys := accepted.sproutNullifiers
  let j := SproutNullifiers.index i slot
  let key := SproutNullifiers.atSlot row slot
  have atKey : keys[j]? = some key := SproutNullifiers.ordered_at atRow slot
  obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp atKey
  have split : keys.take j ++ key :: keys.drop (j + 1) = keys := by
    rw [← eq, ← List.drop_eq_getElem_cons bound, List.take_append_drop]
  have fresh := source.nullifier_fold invariant
  change SourceFreshEntries before.sprout.nullifiers keys accepted.after.sprout.nullifiers at fresh
  rw [← split] at fresh
  obtain ⟨cut, leading, absent, trailing⟩ := fresh_cut fresh
  refine ⟨none_before leading absent, ⟨cut, leading, absent, trailing⟩, lookup_after trailing ?_⟩
  change (cut.insert key key)[key]? = some key
  simp

end Zcash.Validation.Historical.MixedBlockValidation
