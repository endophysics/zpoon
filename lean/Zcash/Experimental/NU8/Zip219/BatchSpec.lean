module

public import Zcash.Experimental.NU8.Zip219.RuleSpec
public import Zcash.Experimental.NU8.Zip219.LegacySpec
public import Zcash.Experimental.NU8.Zip219.ModernSpec
public import Zcash.Experimental.NU8.Zip219.BalanceSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Zip219
open Zcash.Network.Historical Zcash.Upgrades.Historical Zcash.Encoding.Fields

/-- One complete version-specific grammar on the original bounded cursor.
The discriminator and the selected body must describe the very same bytes. -/
def Original (c : Cursor) (f : Facts) : Prop :=
  ∃ w next, LESpec 4 c w next ∧
    ((w = 0x80000005 ∧ Source5 c f) ∨ (w = 0x80000006 ∧ Source6 c f) ∨
     (w = 0x80000007 ∧ Source7 c f))

/-- One source obligation per cons, including the first occurrence. Not a
set of summaries and not a sign test on the net of the batch. -/
inductive Ordered (active : Bool) : List Cursor → List Facts → Prop where
  | nil : Ordered active [] []
  | cons {c cs f fs} : Original c f → Permitted active f → Ordered active cs fs →
      Ordered active (c :: cs) (f :: fs)

def Component (p : Profile) (cut : CandidateContext) (active : Bool)
    (cs : List Cursor) (fs : List Facts) : Prop :=
  Context p cut active ∧ Ordered active cs fs

end Zcash.Experimental.NU8.Zip219
