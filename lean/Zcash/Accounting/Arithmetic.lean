module

public import Zcash.Accounting.Amount

@[expose] public section

namespace Zcash.Accounting

/-- Retain an amount exactly when it satisfies its signedness-selected protocol range. -/
def checkedAmount (signed : Bool) (value : Int) : Option Int :=
  if ValidAmount signed value then some value else none

/-- Checked mathematical addition: both inputs and the immediate result must be valid amounts. -/
def checkedAdd (signed : Bool) (lhs rhs : Int) : Option Int :=
  if ValidAmount signed lhs then
    if ValidAmount signed rhs then
      checkedAmount signed (lhs + rhs)
    else
      none
  else
    none

/-- Checked mathematical subtraction: both inputs and the immediate result must be valid amounts. -/
def checkedSub (signed : Bool) (lhs rhs : Int) : Option Int :=
  if ValidAmount signed lhs then
    if ValidAmount signed rhs then
      checkedAmount signed (lhs - rhs)
    else
      none
  else
    none

/-- Interpret a 64-bit word as a signed two's-complement integer. -/
def signedOfWord (word : UInt64) : Int :=
  word.toInt64.toInt

end Zcash.Accounting
