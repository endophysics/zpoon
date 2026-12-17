module

public import Zcash.Header.Historical.Arithmetic
public import Zcash.Header.Historical.Exec

@[expose] public section

namespace Zcash.Header.Historical

open Zcash.Validation.Historical (median median_has_sorted_permutation)

/-- The executable insertion-sort median realizes the order-statistic source
relation. -/
theorem median_source (values : List Nat) : SourceMedian values (median values) := by
  obtain ⟨ordered, permutation, nondecreasing, rank⟩ :=
    median_has_sorted_permutation values
  exact ⟨ordered, permutation, nondecreasing, rank⟩

/-- An upper median is determined by its input multiset. -/
theorem sourceMedian_unique {values : List Nat} {left right : Nat}
    (leftMedian : SourceMedian values left) (rightMedian : SourceMedian values right) :
    left = right := by
  obtain ⟨leftOrdered, leftPermutation, leftNondecreasing, leftRank⟩ := leftMedian
  obtain ⟨rightOrdered, rightPermutation, rightNondecreasing, rightRank⟩ := rightMedian
  have orderedEqual : leftOrdered = rightOrdered :=
    List.Perm.eq_of_pairwise
      (fun _ _ _ _ leftLeRight rightLeLeft => Nat.le_antisymm leftLeRight rightLeLeft)
      leftNondecreasing rightNondecreasing (leftPermutation.trans rightPermutation.symm)
  subst rightOrdered
  exact leftRank.trans rightRank.symm

/-- The median relation is invariant under reordering its input. -/
theorem sourceMedian_perm {left right : List Nat} (permutation : left.Perm right) (value : Nat) :
    SourceMedian left value ↔ SourceMedian right value := by
  have lengthEqual := permutation.length_eq
  constructor
  · rintro ⟨ordered, orderedPermutation, nondecreasing, rank⟩
    refine ⟨ordered, orderedPermutation.trans permutation, nondecreasing, ?_⟩
    simpa [lengthEqual] using rank
  · rintro ⟨ordered, orderedPermutation, nondecreasing, rank⟩
    refine ⟨ordered, orderedPermutation.trans permutation.symm, nondecreasing, ?_⟩
    simpa [lengthEqual] using rank

/-- The executable signed division has the quotient/remainder characterization
of truncation toward zero. -/
theorem truncDiv_source (numerator : Int) {divisor : Nat} (positive : 0 < divisor) :
    SourceTruncQuotient numerator divisor (truncDiv numerator divisor) := by
  unfold SourceTruncQuotient
  have positiveInt : (0 : Int) < divisor := (Int.natCast_pos).mpr positive
  have nonzeroInt : (divisor : Int) ≠ 0 := Int.ne_of_gt positiveInt
  have nonzeroNat : divisor ≠ 0 := Nat.ne_of_gt positive
  by_cases negative : numerator < 0
  · simp only [truncDiv, ite_eq_right nonzeroNat, ite_eq_left negative]
    let quotient : Int := (-numerator) / (divisor : Int)
    let remainder : Int := (-numerator) % (divisor : Int)
    refine ⟨positive, -remainder, ?_, ?_, ?_⟩
    · change -remainder + (divisor : Int) * -quotient = numerator
      have division : quotient * (divisor : Int) + remainder = -numerator :=
        Int.ediv_mul_add_emod (-numerator) (divisor : Int)
      calc
        -remainder + (divisor : Int) * -quotient =
            -(remainder + (divisor : Int) * quotient) := by
          rw [Int.mul_neg, Int.neg_add]
        _ = -(quotient * (divisor : Int) + remainder) := by
          congr 1
          rw [Int.mul_comm (divisor : Int) quotient, Int.add_comm]
        _ = -(-numerator) := by rw [division]
        _ = numerator := by simp
    · intro _
      refine ⟨Int.neg_lt_neg_iff.mpr (Int.emod_lt_of_pos (-numerator) positiveInt), ?_⟩
      have remainderNonnegative := Int.emod_nonneg (-numerator) nonzeroInt
      omega
    · intro nonnegative
      omega
  · simp only [truncDiv, ite_eq_right nonzeroNat, ite_eq_right negative]
    refine ⟨positive, numerator % (divisor : Int), ?_, ?_, ?_⟩
    · calc
        numerator % (divisor : Int) + (divisor : Int) * (numerator / (divisor : Int)) =
            (numerator / (divisor : Int)) * (divisor : Int) + numerator % (divisor : Int) := by
          rw [Int.mul_comm (divisor : Int) (numerator / (divisor : Int)), Int.add_comm]
        _ = numerator := Int.ediv_mul_add_emod numerator (divisor : Int)
    · intro contradictory
      omega
    · intro _
      exact ⟨Int.emod_nonneg numerator nonzeroInt, Int.emod_lt_of_pos numerator positiveInt⟩

/-- The signed quotient/remainder source relation determines its quotient. -/
theorem sourceTruncQuotient_unique {numerator : Int} {divisor : Nat} {left right : Int}
    (leftQuotient : SourceTruncQuotient numerator divisor left)
    (rightQuotient : SourceTruncQuotient numerator divisor right) : left = right := by
  obtain ⟨positive, leftRemainder, leftReconstruction, leftNegative, leftNonnegative⟩ := leftQuotient
  obtain ⟨_, rightRemainder, rightReconstruction, rightNegative, rightNonnegative⟩ := rightQuotient
  have positiveInt : (0 : Int) < divisor := (Int.natCast_pos).mpr positive
  by_cases negative : numerator < 0
  · have leftBounds : 0 ≤ -leftRemainder ∧ -leftRemainder < (divisor : Int) := by
      obtain ⟨lower, upper⟩ := leftNegative negative
      constructor <;> omega
    have rightBounds : 0 ≤ -rightRemainder ∧ -rightRemainder < (divisor : Int) := by
      obtain ⟨lower, upper⟩ := rightNegative negative
      constructor <;> omega
    have leftNegated : -leftRemainder + (divisor : Int) * -left = -numerator := by
      calc
        -leftRemainder + (divisor : Int) * -left =
            -(leftRemainder + (divisor : Int) * left) := by
          rw [Int.mul_neg, Int.neg_add]
        _ = -numerator := by rw [leftReconstruction]
    have rightNegated : -rightRemainder + (divisor : Int) * -right = -numerator := by
      calc
        -rightRemainder + (divisor : Int) * -right =
            -(rightRemainder + (divisor : Int) * right) := by
          rw [Int.mul_neg, Int.neg_add]
        _ = -numerator := by rw [rightReconstruction]
    have leftEuclidean : (-numerator) / (divisor : Int) = -left :=
      (Int.ediv_emod_unique positiveInt).mpr ⟨leftNegated, leftBounds.1, leftBounds.2⟩ |>.1
    have rightEuclidean : (-numerator) / (divisor : Int) = -right :=
      (Int.ediv_emod_unique positiveInt).mpr ⟨rightNegated, rightBounds.1, rightBounds.2⟩ |>.1
    exact Int.neg_inj.mp (leftEuclidean.symm.trans rightEuclidean)
  · have nonnegative : 0 ≤ numerator := by omega
    have leftBounds := leftNonnegative nonnegative
    have rightBounds := rightNonnegative nonnegative
    have leftEuclidean : numerator / (divisor : Int) = left :=
      (Int.ediv_emod_unique positiveInt).mpr
        ⟨leftReconstruction, leftBounds.1, leftBounds.2⟩ |>.1
    have rightEuclidean : numerator / (divisor : Int) = right :=
      (Int.ediv_emod_unique positiveInt).mpr
        ⟨rightReconstruction, rightBounds.1, rightBounds.2⟩ |>.1
    exact leftEuclidean.symm.trans rightEuclidean

end Zcash.Header.Historical
