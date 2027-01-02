module

public import Zcash.Validation.Historical.StateInvariantSpec
public import Zcash.Validation.Historical.Exec

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Types Zcash.Validation.Historical
open Zcash.Pools.Orchard.Historical (Action Bundle)

/-- The conflicting key was either spent before the current transaction, or
was absent on entry and has an earlier occurrence in this transaction. -/
inductive NullifierConflictOrigin (set : HashSet) (earlier : List Hash32) (key : Hash32) : Prop where
  | previouslySpent : set[key]? ≠ none → NullifierConflictOrigin set earlier key
  | repeatedHere : set[key]? = none → key ∈ earlier → NullifierConflictOrigin set earlier key

/-- The prefix length is the zero-based serialized nullifier position, with
Sprout's two fields per JoinSplit in wire order. Every earlier insertion
succeeded in this same pool. -/
inductive NullifierInsertConflict (set : HashSet) (keys : List Hash32) : Prop where
  | atOccurrence (earlier : List Hash32) (key : Hash32) (suffix : List Hash32) (reached : HashSet) :
      keys = earlier ++ key :: suffix →
      SourceFreshEntries set earlier reached → reached[key]? ≠ none →
      NullifierConflictOrigin set earlier key → NullifierInsertConflict set keys

private theorem freshRemainder {set reached after : HashSet} {earlier later : List Hash32}
    (fresh : SourceFreshEntries set earlier reached)
    (all : SourceFreshEntries set (earlier ++ later) after) : SourceFreshEntries reached later after := by
  induction fresh with
  | empty => exact all
  | add _ _ ih =>
    cases all with
    | add _ rest => exact ih rest

/-- The indexed collision refutes the corresponding pool's independent
`SourceFreshEntries` obligation, for every proposed closing nullifier set. -/
theorem NullifierInsertConflict.notFresh {set : HashSet} {keys : List Hash32}
    (conflict : NullifierInsertConflict set keys) {after : HashSet} :
    ¬SourceFreshEntries set keys after := by
  intro proposed
  obtain ⟨_, _, _, _, rfl, passed, present, _⟩ := conflict
  cases freshRemainder passed proposed with
  | add absent _ => exact present absent

private theorem absentAfterFresh {set reached : HashSet} {keys : List Hash32}
    (fresh : SourceFreshEntries set keys reached) {key : Hash32}
    (absent : set[key]? = none) (outside : key ∉ keys) : reached[key]? = none := by
  induction fresh with
  | empty => exact absent
  | @add table k ks after _ _ ih =>
    rw [List.mem_cons, not_or] at outside
    apply ih ?_ outside.2
    rw [Std.TreeMap.getElem?_insert]
    split
    · rename_i eq
      exact (outside.1 (Std.LawfulEqCmp.eq_of_compare eq).symm).elim
    · exact absent

private theorem conflictOfPrefix {set reached : HashSet} {earlier suffix : List Hash32} {key : Hash32}
    (fresh : SourceFreshEntries set earlier reached) (hit : reached[key]? ≠ none) :
    NullifierInsertConflict set (earlier ++ key :: suffix) := by
  refine .atOccurrence earlier key suffix reached rfl fresh hit ?_
  by_cases absent : set[key]? = none
  · exact .repeatedHere absent (Classical.byContradiction fun outside => hit (absentAfterFresh fresh absent outside))
  · exact .previouslySpent absent

private theorem NullifierInsertConflict.prepend {set : HashSet} {key : Hash32} {keys : List Hash32}
    (absent : set[key]? = none)
    (conflict : NullifierInsertConflict (set.insert key key) keys) :
    NullifierInsertConflict set (key :: keys) := by
  obtain ⟨earlier, hit, suffix, reached, rfl, fresh, present, _⟩ := conflict
  exact conflictOfPrefix (earlier := key :: earlier) (suffix := suffix) (.add absent fresh) present

private theorem fresh_iff (set : HashSet) (key : Hash32) :
    freshNullifier set key = true ↔ set[key]? = none := by
  cases found : set[key]? <;> simp [freshNullifier, found]

attribute [local simp] bind pure Except.bind Except.pure

theorem sproutInsertConflict {set : HashSet} {splits : List Zcash.Pools.Sprout.JoinSplit} {reason : RejectReason}
    (failed : addSproutNullifiers .duplicateNullifier set splits = .error reason) :
    reason = .duplicateNullifier ∧ NullifierInsertConflict set
      (splits.flatMap fun split => [split.nullifiers.1, split.nullifiers.2]) := by
  induction splits generalizing set with
  | nil => cases failed
  | cons split splits ih =>
    let first := split.nullifiers.1
    let second := split.nullifiers.2
    let middle := set.insert first first
    change ((do
      if !freshNullifier set first then .error .duplicateNullifier
      if !freshNullifier middle second then .error .duplicateNullifier
      addSproutNullifiers .duplicateNullifier (middle.insert second second) splits) :
        Except RejectReason HashSet) = .error reason at failed
    change reason = .duplicateNullifier ∧ NullifierInsertConflict set (first :: second :: _)
    by_cases firstFresh : set[first]? = none
    · have h₁ := (fresh_iff set first).mpr firstFresh
      by_cases secondFresh : middle[second]? = none
      · have h₂ := (fresh_iff middle second).mpr secondFresh
        obtain ⟨eq, conflict⟩ := ih (by simpa [h₁, h₂] using failed)
        exact ⟨eq, (conflict.prepend secondFresh).prepend firstFresh⟩
      · have h₂ : freshNullifier middle second = false := Bool.eq_false_iff.mpr (mt (fresh_iff _ _).mp secondFresh)
        have eq : RejectReason.duplicateNullifier = reason := by simpa [h₁, h₂] using failed
        exact ⟨eq.symm, (conflictOfPrefix (earlier := []) (.empty middle) secondFresh).prepend firstFresh⟩
    · have h₁ : freshNullifier set first = false := Bool.eq_false_iff.mpr (mt (fresh_iff _ _).mp firstFresh)
      have eq : RejectReason.duplicateNullifier = reason := by simpa [h₁] using failed
      exact ⟨eq.symm, conflictOfPrefix (earlier := []) (.empty set) firstFresh⟩

theorem saplingInsertConflict {set : HashSet} {spends : List Zcash.Pools.Sapling.Spend} {reason : RejectReason}
    (failed : addSaplingNullifiers .duplicateNullifier set spends = .error reason) :
    reason = .duplicateNullifier ∧ NullifierInsertConflict set (spends.map Zcash.Pools.Sapling.Spend.nullifier) := by
  induction spends generalizing set with
  | nil => cases failed
  | cons spend spends ih =>
    by_cases fresh : set[spend.nullifier]? = none
    · have passed := (fresh_iff set spend.nullifier).mpr fresh
      obtain ⟨eq, conflict⟩ := ih (by simpa [addSaplingNullifiers, passed] using failed)
      exact ⟨eq, conflict.prepend fresh⟩
    · have stop : freshNullifier set spend.nullifier = false := Bool.eq_false_iff.mpr (mt (fresh_iff _ _).mp fresh)
      have eq : RejectReason.duplicateNullifier = reason := by simpa [addSaplingNullifiers, stop] using failed
      exact ⟨eq.symm, conflictOfPrefix (earlier := []) (.empty set) fresh⟩

inductive OrchardInsertFault (set : HashSet) (bundle : Option Bundle) : RejectReason → Prop where
  | duplicate : NullifierInsertConflict set (SourceOrchardNullifiers bundle) →
      OrchardInsertFault set bundle .duplicateNullifier

private theorem orchardConflict {set : HashSet} {actions : List Action} {reason : RejectReason}
    (failed : actions.foldlM (fun (acc : HashSet) action =>
      if acc.contains action.nullifier then (Except.error .duplicateNullifier : Except RejectReason HashSet)
      else .ok (acc.insert action.nullifier action.nullifier)) set = .error reason) :
    reason = .duplicateNullifier ∧ NullifierInsertConflict set (actions.map Action.nullifier) := by
  induction actions generalizing set with
  | nil => cases failed
  | cons action actions ih =>
    by_cases fresh : set[action.nullifier]? = none
    · have miss : set.contains action.nullifier = false := by
        rw [Std.TreeMap.contains_eq_isSome_getElem?, fresh]
        rfl
      obtain ⟨eq, conflict⟩ := ih (by
        simpa only [List.foldlM_cons, miss, Bool.false_eq_true, ite_false, bind, Except.bind] using failed)
      exact ⟨eq, conflict.prepend fresh⟩
    · have hit : set.contains action.nullifier = true := by
        rw [Std.TreeMap.contains_eq_isSome_getElem?]
        cases found : set[action.nullifier]? with
        | none => exact (fresh found).elim
        | some => rfl
      have eq : RejectReason.duplicateNullifier = reason := by
        simpa only [List.foldlM_cons, hit, ite_true, bind, Except.bind, Except.error.injEq] using failed
      exact ⟨eq.symm, conflictOfPrefix (earlier := []) (.empty set) fresh⟩

theorem orchardInsertFault {set bundle reason}
    (failed : addOrchardNullifiers set bundle = .error reason) : OrchardInsertFault set bundle reason := by
  cases bundle with
  | none => cases failed
  | some bundle =>
    obtain ⟨rfl, conflict⟩ := orchardConflict (actions := bundle.actions) failed
    exact .duplicate conflict

end Zcash.Runtime.Historical.BranchProbe.LocalSource
