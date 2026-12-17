module

public import Init.Data.SInt.Lemmas
public import Zcash.Accounting.Arithmetic

@[expose] public section

namespace Zcash.Accounting

/-- A checked amount succeeds exactly for a value in the selected mathematical range. -/
theorem checkedAmount_iff (signed : Bool) (value result : Int) :
    checkedAmount signed value = some result ↔
      ValidAmount signed value ∧ result = value := by
  constructor
  · intro checked
    by_cases valid : ValidAmount signed value
    · have same : value = result := by
        simpa [checkedAmount, valid] using checked
      exact ⟨valid, same.symm⟩
    · simp [checkedAmount, valid] at checked
  · intro specification
    rcases specification with ⟨valid, same⟩
    subst result
    simp [checkedAmount, valid]

/-- Checked addition succeeds exactly when both inputs and their mathematical sum are valid. -/
theorem checkedAdd_iff (signed : Bool) (lhs rhs result : Int) :
    checkedAdd signed lhs rhs = some result ↔
      ValidAmount signed lhs ∧ ValidAmount signed rhs ∧
        result = lhs + rhs ∧ ValidAmount signed result := by
  constructor
  · intro checked
    unfold checkedAdd at checked
    by_cases leftValid : ValidAmount signed lhs
    · by_cases rightValid : ValidAmount signed rhs
      · have resultChecked : checkedAmount signed (lhs + rhs) = some result := by
          simpa [leftValid, rightValid] using checked
        obtain ⟨sumValid, same⟩ :=
          (checkedAmount_iff signed (lhs + rhs) result).mp resultChecked
        refine ⟨leftValid, rightValid, same, ?_⟩
        rw [same]
        exact sumValid
      · simp [leftValid, rightValid] at checked
    · simp [leftValid] at checked
  · intro specification
    rcases specification with ⟨leftValid, rightValid, same, resultValid⟩
    have sumValid : ValidAmount signed (lhs + rhs) := by
      rw [← same]
      exact resultValid
    have resultChecked : checkedAmount signed (lhs + rhs) = some result :=
      (checkedAmount_iff signed (lhs + rhs) result).mpr ⟨sumValid, same⟩
    simpa [checkedAdd, leftValid, rightValid] using resultChecked

/-- Checked subtraction succeeds exactly when both inputs and their mathematical difference are valid. -/
theorem checkedSub_iff (signed : Bool) (lhs rhs result : Int) :
    checkedSub signed lhs rhs = some result ↔
      ValidAmount signed lhs ∧ ValidAmount signed rhs ∧
        result = lhs - rhs ∧ ValidAmount signed result := by
  constructor
  · intro checked
    unfold checkedSub at checked
    by_cases leftValid : ValidAmount signed lhs
    · by_cases rightValid : ValidAmount signed rhs
      · have resultChecked : checkedAmount signed (lhs - rhs) = some result := by
          simpa [leftValid, rightValid] using checked
        obtain ⟨differenceValid, same⟩ :=
          (checkedAmount_iff signed (lhs - rhs) result).mp resultChecked
        refine ⟨leftValid, rightValid, same, ?_⟩
        rw [same]
        exact differenceValid
      · simp [leftValid, rightValid] at checked
    · simp [leftValid] at checked
  · intro specification
    rcases specification with ⟨leftValid, rightValid, same, resultValid⟩
    have differenceValid : ValidAmount signed (lhs - rhs) := by
      rw [← same]
      exact resultValid
    have resultChecked : checkedAmount signed (lhs - rhs) = some result :=
      (checkedAmount_iff signed (lhs - rhs) result).mpr ⟨differenceValid, same⟩
    simpa [checkedSub, leftValid, rightValid] using resultChecked

/-- The word conversion is the signed modulo-`2^64` interpretation of its raw bits. -/
theorem signedOfWord_representation (word : UInt64) :
    signedOfWord word = Int.bmod (Int.ofNat word.toNat) ((2 : Nat) ^ 64) := by
  change word.toBitVec.toInt = Int.bmod (Int.ofNat word.toNat) ((2 : Nat) ^ 64)
  exact BitVec.toInt_eq_toNat_bmod word.toBitVec

/-- Every decoded signed word lies in the complete signed 64-bit range. -/
theorem signedOfWord_range (word : UInt64) :
    -(9223372036854775808 : Int) ≤ signedOfWord word ∧
      signedOfWord word ≤ 9223372036854775807 := by
  constructor
  · simpa [signedOfWord, Int64.toInt_minValue] using word.toInt64.minValue_le_toInt
  · simpa [signedOfWord, Int64.toInt_maxValue] using word.toInt64.toInt_le

end Zcash.Accounting
