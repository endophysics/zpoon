module

public import Zcash.Validation.Historical.StateInvariantSpec

@[expose] public section

namespace Zcash.Validation.Historical.ShieldedInventory

open Zcash.Types
open Zcash.Primitives.Historical

/-- The table contains exactly the listed keys, each mapped to itself. -/
def Exact (table : HashSet) (keys : List Hash32) : Prop :=
  ∀ key value, table[key]? = some value ↔ value = key ∧ key ∈ keys

theorem exact_empty : Exact (∅ : HashSet) [] := by
  intro key value
  simp

theorem Exact.insert {table : HashSet} {keys : List Hash32} (exact : Exact table keys)
    (key : Hash32) : Exact (table.insert key key) (key :: keys) := by
  intro query value
  rw [Std.TreeMap.getElem?_insert]
  split
  · rename_i equal
    have same := Std.LawfulEqCmp.eq_of_compare equal
    subst query
    simp [eq_comm]
  · rename_i different
    have ne : key ≠ query := fun equal => different (by subst query; simp)
    rw [exact]
    simp [Ne.symm ne]

theorem Exact.absent_iff {table : HashSet} {keys : List Hash32}
    (exact : Exact table keys) (key : Hash32) : table[key]? = none ↔ key ∉ keys := by
  constructor
  · intro absent member
    have found := (exact key key).2 ⟨rfl, member⟩
    rw [absent] at found
    contradiction
  · intro absent
    cases found : table[key]? with
    | none => rfl
    | some value => exact False.elim (absent ((exact key value).1 found).2)

theorem Exact.contains_iff {table : HashSet} {keys : List Hash32}
    (exact : Exact table keys) (key : Hash32) : table[key]? = some key ↔ key ∈ keys := by
  simpa using exact key key

/-- Fresh insertion extends the exact inventory and preserves uniqueness. -/
theorem fresh_exact_nodup {table after : HashSet} {past new : List Hash32}
    (fresh : SourceFreshEntries table new after) (inventory : Exact table past)
    (unique : past.Nodup) : Exact after (past ++ new) ∧ (past ++ new).Nodup := by
  induction fresh generalizing past with
  | empty => simpa using And.intro inventory unique
  | @add table key keys after absent rest ih =>
      have notMem : key ∉ past := (inventory.absent_iff key).1 absent
      have nextUnique : (past ++ [key]).Nodup := by
        apply List.nodup_append.mpr
        exact ⟨unique, by simp, by
          intro a ha b hb eq
          simp only [List.mem_singleton] at hb
          exact notMem (by simpa [eq, hb] using ha)⟩
      have nextExact : Exact (table.insert key key) (past ++ [key]) := by
        intro q v
        rw [inventory.insert key q v]
        simp [List.mem_append, or_comm]
      simpa [List.append_assoc] using ih nextExact nextUnique

/-- Cut a fresh source sequence at a selected occurrence, retaining its owning map. -/
theorem fresh_cut {table after : HashSet} {leading trailing : List Hash32} {key : Hash32}
    (fresh : SourceFreshEntries table (leading ++ key :: trailing) after) :
    ∃ middle, SourceFreshEntries table leading middle ∧ middle[key]? = none ∧
      SourceFreshEntries (middle.insert key key) trailing after := by
  induction leading generalizing table with
  | nil =>
      cases fresh with
      | add absent rest => exact ⟨_, .empty _, absent, rest⟩
  | cons head leading ih =>
      simp only [List.cons_append] at fresh
      cases fresh with
      | add absent rest =>
          obtain ⟨middle, leading, vacant, trailing⟩ := ih rest
          exact ⟨middle, .add absent leading, vacant, trailing⟩

end Zcash.Validation.Historical.ShieldedInventory
