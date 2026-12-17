module

public import Zcash.Header.Historical.Context
public import Zcash.Header.Historical.Exec

@[expose] public section

namespace Zcash.Header.Historical

open Zcash.Validation.Historical (HeaderRecord)

/-- The cached suffix has the smaller of the available history and its bound. -/
theorem recent_length (history : List α) (width : Nat) :
    (recent history width).length = min history.length width := by
  simp [recent, List.length_drop, Nat.sub_sub_eq_min]

/-- A history that already fits a bound is unchanged by suffix selection. -/
theorem recent_eq_self_of_length_le (history : List α) (width : Nat)
    (bounded : history.length ≤ width) : recent history width = history := by
  unfold recent
  rw [Nat.sub_eq_zero_of_le bounded, List.drop_zero]

/-- Reversing a chronological suffix is exactly the newest-first window used by
an efficient retained-array implementation. -/
theorem reverse_take_recent (history : List α) (width : Nat) :
    history.reverse.take width = (recent history width).reverse := by
  simp [recent, List.reverse_drop, Nat.sub_sub_eq_min, Nat.min_comm]

/-- Taking a narrower chronological suffix after a wider one is the same as
taking that narrower suffix directly. -/
theorem recent_recent (history : List α) (inner outer : Nat) (bounded : inner ≤ outer) :
    recent (recent history outer) inner = recent history inner := by
  unfold recent
  rw [List.length_drop, List.drop_drop]
  congr 1
  omega

private theorem getLast?_drop_eq {α} (history : List α) (count : Nat)
    (within : count < history.length) :
    (history.drop count).getLast? = history.getLast? := by
  induction history generalizing count with
  | nil =>
      simp at within
  | cons first rest ih =>
      cases count with
      | zero => simp
      | succ count =>
          cases rest with
          | nil => simp at within
          | cons second rest =>
              simp only [List.length_cons, Nat.succ_lt_succ_iff] at within
              simpa [List.drop, List.getLast?] using ih count within

/-- A nonempty chronological suffix has the same parent as its source
history. -/
theorem recent_getLast?_eq (history : List α) (width : Nat) (positive : 0 < width) :
    (recent history width).getLast? = history.getLast? := by
  unfold recent
  by_cases bounded : history.length ≤ width
  · rw [Nat.sub_eq_zero_of_le bounded, List.drop_zero]
  · apply getLast?_drop_eq
    omega

/-- A suffix bounded beyond the target window is short exactly when its source
history is short. -/
theorem recent_length_le_iff (history : List α) (window capacity : Nat)
    (bounded : window < capacity) :
    (recent history capacity).length ≤ window ↔ history.length ≤ window := by
  constructor
  · intro short
    rw [recent_length] at short
    by_cases historyFits : history.length ≤ capacity
    · simpa [Nat.min_eq_left historyFits] using short
    · have capacityFits : capacity ≤ history.length := Nat.le_of_not_ge historyFits
      rw [Nat.min_eq_right capacityFits] at short
      omega
  · intro short
    rw [recent_length]
    exact Nat.le_trans (Nat.min_le_left _ _) short

/-- Retaining a bounded chronological suffix preserves a following exact
target window while shortening only its older prefix. -/
theorem recent_append_window (older sample : List α) (window capacity : Nat)
    (sampleLength : sample.length = window) (bounded : window ≤ capacity) :
    recent (older ++ sample) capacity =
      recent older (capacity - window) ++ sample := by
  unfold recent
  simp only [List.length_append, sampleLength]
  have index : older.length + window - capacity = older.length - (capacity - window) := by
    omega
  rw [index, List.drop_append_of_le_length (Nat.sub_le _ _)]

/-- A positive suffix bound cannot erase a nonempty chronology. -/
theorem recent_ne_nil (history : List α) (width : Nat) (historyNonempty : history ≠ [])
    (positive : 0 < width) : recent history width ≠ [] := by
  intro empty
  have zero : (recent history width).length = 0 := by simp [empty]
  rw [recent_length] at zero
  have historyPositive : 0 < history.length := List.length_pos_iff.mpr historyNonempty
  omega

/-- Array parent lookup agrees with the final member of its chronological list. -/
theorem array_parent_matches (headers : Array HeaderRecord) :
    headers[headers.size - 1]? = headers.toList.getLast? := by
  rw [← Array.getElem?_toList, ← Array.length_toList]
  exact List.getLast?_eq_getElem?.symm

/-- A chronological target suffix is recovered from an append decomposition. -/
theorem recent_append (older targets : List α) :
    recent (older ++ targets) targets.length = targets := by
  simp [recent]

/-- Once only a suffix is retained, retaining it again after extending the
history gives the same suffix as retaining from the complete history. -/
theorem recent_append_recent (history suffix : List α) (width : Nat) :
    recent (recent history width ++ suffix) width = recent (history ++ suffix) width := by
  apply List.reverse_inj.mp
  rw [← reverse_take_recent, ← reverse_take_recent]
  simp only [List.reverse_append, ← reverse_take_recent]
  rw [List.take_append, List.take_append, List.take_take]
  rw [Nat.min_eq_left (Nat.sub_le _ _)]

/-- A retained array whose chronological history is longer than the selected
window decomposes into a nonempty older context and that exact target suffix. -/
theorem retargetAncestors_from_array (headers : Array HeaderRecord) (window : Nat)
    (long : window < headers.size) :
    RetargetAncestors headers.toList window
      (headers.toList.take (headers.size - window - 1 + 1))
      (recent headers.toList window) := by
  have split : headers.toList = headers.toList.take (headers.size - window) ++
      headers.toList.drop (headers.size - window) := (List.take_append_drop _ _).symm
  have index : headers.size - window - 1 + 1 = headers.size - window := by omega
  have recent_eq : recent headers.toList window = headers.toList.drop (headers.size - window) := by
    simp [recent, Array.length_toList]
  refine ⟨?_, ?_, ?_⟩
  · rw [index, recent_eq]
    exact split
  · rw [index]
    intro empty
    rw [List.take_eq_nil_iff] at empty
    cases empty with
    | inl zero => omega
    | inr headers_empty =>
      have size_zero : headers.size = 0 := by
        rw [← Array.length_toList, headers_empty]
        rfl
      omega
  · unfold recent
    rw [List.length_drop, Array.length_toList]
    exact Nat.sub_sub_self (Nat.le_of_lt long)

/-- Equal target-window lengths make the chronological split unique; no ordering
property of timestamps or targets is required. -/
theorem retargetAncestors_unique {history older₁ targets₁ older₂ targets₂ : List HeaderRecord}
    {window : Nat} (first : RetargetAncestors history window older₁ targets₁)
    (second : RetargetAncestors history window older₂ targets₂) :
    older₁ = older₂ ∧ targets₁ = targets₂ := by
  rcases first with ⟨first_history, _, first_length⟩
  rcases second with ⟨second_history, _, second_length⟩
  have first_targets : targets₁ = recent history window := by
    rw [first_history, ← first_length]
    exact (recent_append older₁ targets₁).symm
  have second_targets : targets₂ = recent history window := by
    rw [second_history, ← second_length]
    exact (recent_append older₂ targets₂).symm
  have targets_eq : targets₁ = targets₂ := first_targets.trans second_targets.symm
  refine ⟨?_, targets_eq⟩
  apply (List.append_left_inj targets₂).mp
  calc
    older₁ ++ targets₂ = older₁ ++ targets₁ := by rw [targets_eq]
    _ = history := first_history.symm
    _ = older₂ ++ targets₂ := second_history

/-- Retaining a header preserves the chronological suffix of the old retained
headers followed by that header. -/
theorem retainHeaders_content (headers : Array HeaderRecord) (next : HeaderRecord)
    (bounded : headers.size ≤ historicalHeaderCapacity) :
    (retainHeaders headers next).toList =
      recent (headers.toList ++ [next]) historicalHeaderCapacity := by
  unfold retainHeaders
  split
  · rw [Array.toList_push]
    have length_bounded : (headers.toList ++ [next]).length ≤ historicalHeaderCapacity := by
      simp only [List.length_append, List.length_singleton, Array.length_toList]
      omega
    have drop_zero : (headers.toList ++ [next]).length - historicalHeaderCapacity = 0 :=
      Nat.sub_eq_zero_of_le length_bounded
    unfold recent
    rw [drop_zero, List.drop_zero]
  · have full : headers.size = historicalHeaderCapacity := by omega
    simp only [Array.toList_push, Array.toList_extract]
    rw [full]
    simp only [recent, List.length_append, List.length_singleton, Array.length_toList, full]
    rw [List.extract_eq_take_drop]
    have capacity_positive : 0 < historicalHeaderCapacity := by decide
    have drop_length : (headers.toList.drop 1).length = historicalHeaderCapacity - 1 := by
      rw [List.length_drop, Array.length_toList, full]
    rw [show historicalHeaderCapacity - 1 = (headers.toList.drop 1).length from drop_length.symm,
      List.take_length]
    rw [List.drop_append_of_le_length]
    · rfl
    · rw [Array.length_toList, full]
      exact Nat.succ_le_of_lt capacity_positive

/-- Provenance from a complete history implies the cache has the declared
capped size. -/
theorem DifficultyContext.DerivedFrom.wellSized {context : DifficultyContext}
    {history : List HeaderRecord} (derived : context.DerivedFrom history) : context.WellSized := by
  rcases derived with ⟨complete, cached⟩
  unfold DifficultyContext.WellSized
  rw [cached, recent_length, complete]

/-- Extending complete provenance advances the positional parent height and
caches the chronological suffix of that extended history. -/
theorem DifficultyContext.DerivedFrom.extend {context : DifficultyContext}
    {history : List HeaderRecord} {next : HeaderRecord} (candidateTime : Nat)
    (derived : context.DerivedFrom history) :
    DifficultyContext.DerivedFrom
      { parentHeight := context.parentHeight + 1,
        ancestors := recent (history ++ [next]) historicalHeaderCapacity,
        candidateTime := candidateTime }
      (history ++ [next]) := by
  rcases derived with ⟨complete, _⟩
  unfold DifficultyContext.DerivedFrom
  constructor
  · simp only [List.length_append, List.length_singleton, complete]
  · rfl

/-- If an array represents a derived context cache, executable retention is the
cache for the complete history extended by the next header. -/
theorem retainHeaders_extends_derived_history (headers : Array HeaderRecord) (next : HeaderRecord)
    (context : DifficultyContext) (history : List HeaderRecord)
    (represented : headers.toList = context.ancestors)
    (derived : context.DerivedFrom history)
    (bounded : headers.size ≤ historicalHeaderCapacity) :
    (retainHeaders headers next).toList = recent (history ++ [next]) historicalHeaderCapacity := by
  rw [retainHeaders_content headers next bounded, represented]
  rcases derived with ⟨_, cached⟩
  rw [cached, recent_append_recent]

end Zcash.Header.Historical
