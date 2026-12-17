module

public import Zcash.Header.Historical

@[expose] public section

namespace Zcash.Header.Historical

/-- A value is the upper median when it occupies rank `length / 2` in a
nondecreasing permutation of the input. The empty input therefore has median
zero. -/
def SourceMedian (values : List Nat) (value : Nat) : Prop :=
  ∃ ordered : List Nat,
    ordered.Perm values ∧
      ordered.Pairwise (· ≤ ·) ∧
        value = ordered.getD (values.length / 2) 0

/-- A quotient has signed truncation semantics when its remainder reconstructs
the dividend, has the dividend's sign, and has magnitude below the positive
divisor. -/
def SourceTruncQuotient (numerator : Int) (divisor : Nat) (quotient : Int) : Prop :=
  0 < divisor ∧
    ∃ remainder : Int,
      remainder + (divisor : Int) * quotient = numerator ∧
        (numerator < 0 → -(divisor : Int) < remainder ∧ remainder ≤ 0) ∧
          (0 ≤ numerator → 0 ≤ remainder ∧ remainder < divisor)

end Zcash.Header.Historical
