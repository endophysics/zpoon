module

public import Std

@[expose] public section

namespace Zcash.Accounting

/-- The maximum number of zatoshis in a Zcash monetary amount. -/
def maxMoney : Int := 2100000000000000

/-- The mathematical range of a signed Zcash amount. -/
def SignedAmountRange (value : Int) : Prop :=
  -maxMoney ≤ value ∧ value ≤ maxMoney

/-- The mathematical range of a nonnegative Zcash amount. -/
def NonnegativeAmountRange (value : Int) : Prop :=
  0 ≤ value ∧ value ≤ maxMoney

/-- The protocol range selected by an amount's signedness constraint. -/
def ValidAmount (signed : Bool) (value : Int) : Prop :=
  if signed then SignedAmountRange value else NonnegativeAmountRange value

/-- Constructive range decisions used by the executable checker. -/
instance (signed : Bool) (value : Int) : Decidable (ValidAmount signed value) := by
  cases signed
  · exact inferInstanceAs (Decidable (0 ≤ value ∧ value ≤ maxMoney))
  · exact inferInstanceAs (Decidable (-maxMoney ≤ value ∧ value ≤ maxMoney))

end Zcash.Accounting
