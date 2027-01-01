module

public import Zcash.Experimental.NU8.Acceptance.LateEffects

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.LateState

open Zcash.Types Zcash.Validation.Historical ShieldedState

/-- Keep the source row (ordinal and raw cursor) and the original bundle.
A present anchor includes its span; an absent anchor is a defect only if
this bundle requires it. No arbitrary ordering between bad anchors is claimed. -/
def BadAnchor (s : State) (p : Pool) (bundle : Bundle) : Prop :=
  match bundle.anchor with
  | none => p ≠ .sapling ∨ bundle.nullifiers ≠ []
  | some (key, _) => (p.parent s.asState).anchors[key]? = none

private theorem anchor_occurrence {s rows p} (bad : ¬ Anchored s rows p) :
    ∃ row ∈ rows, ∃ bundle, row.bundle p = some bundle ∧ BadAnchor s p bundle := by
  apply Classical.byContradiction
  intro absent
  have good (row) (mem : row ∈ rows) (bundle) (owns : row.bundle p = some bundle) :
      ¬ BadAnchor s p bundle := fun defect => absent ⟨row,mem,bundle,owns,defect⟩
  apply bad
  constructor
  · unfold Inventory.anchorsPresent
    apply List.all_eq_true.mpr
    intro row mem
    cases owns : row.bundle p with
    | none => rfl
    | some bundle =>
      have allowed := good row mem bundle owns
      cases ha : bundle.anchor with
      | none =>
        simp [BadAnchor,ha] at allowed
        simp [allowed.1,allowed.2]
      | some pair => cases p <;> simp [ha]
  · intro key member
    obtain ⟨row,mem,project⟩ := List.mem_filterMap.mp member
    cases owns : row.bundle p with
    | none => simp [owns] at project
    | some bundle =>
      cases ha : bundle.anchor with
      | none => simp [owns,ha] at project
      | some pair =>
        obtain ⟨original,span⟩ := pair
        have same : original = key := by simpa [owns,ha] using project
        subst key
        cases registered : (p.parent s.asState).anchors[original]? with
        | none => exact (good row mem bundle owns (by simp [BadAnchor,ha,registered])).elim
        | some value => exact ⟨value,rfl⟩

/-- The selected field has an exact original ordinal, item index and span.
Prior insertions include earlier transactions in this same block. -/
def ConflictingSite (table : HashSet) (sites : List Site) : Prop :=
  ∃ before site after prior value, sites = before ++ site :: after ∧
    SourceFreshEntries table (before.map fun r => r.field.value) prior ∧
    prior[site.field.value]? = some value

private theorem conflict {table : HashSet} {sites : List Site}
    (bad : ¬ ∃ after, SourceFreshEntries table (sites.map fun r => r.field.value) after) :
    ConflictingSite table sites := by
  induction sites generalizing table with
  | nil => exact (bad ⟨table,.empty _⟩).elim
  | cons site rest ih =>
    cases seen : table[site.field.value]? with
    | some old => exact ⟨[],site,rest,table,old,rfl,.empty _,seen⟩
    | none =>
      have later : ¬ ∃ after, SourceFreshEntries (table.insert site.field.value site.field.value)
          (rest.map fun r => r.field.value) after := by
        rintro ⟨after,inserted⟩
        exact bad ⟨after,.add seen inserted⟩
      obtain ⟨pre,failed,post,prior,old,h,inserted,lookup⟩ := ih later
      exact ⟨site :: pre,failed,post,prior,old,congrArg (List.cons site) h,.add seen inserted,lookup⟩

/-- The worker's compact rule identifies a pool, not a transaction. The
source evidence recovers the offending occurrence from the same input. -/
theorem InventoryRefusal.occurrence {s rows error} (refused : InventoryRefusal s rows error) :
    match error with
    | .anchor p => ∃ row ∈ rows, ∃ bundle, row.bundle p = some bundle ∧ BadAnchor s p bundle
    | .duplicate p => ConflictingSite (p.parent s.asState).nullifiers (nullifiers p rows) := by
  cases refused with
  | saplingAnchor bad | orchardAnchor _ bad | ironwoodAnchor _ _ bad => exact anchor_occurrence bad
  | saplingDuplicate _ bad | orchardDuplicate _ _ bad | ironwoodDuplicate _ _ _ bad => exact conflict bad

end Zcash.Experimental.NU8.Acceptance.LateState
