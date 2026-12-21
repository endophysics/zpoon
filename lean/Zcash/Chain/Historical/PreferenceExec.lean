module

public import Zcash.Chain.Historical.PreferenceSpec

@[expose] public section

namespace Zcash.Chain.Historical.Selection

def choose {α : Type} (work rank : α → Nat) : List α → Option α
  | [] => none
  | x :: xs =>
    match choose work rank xs with
    | none => some x
    | some y => if Dominates work rank x y then some x else some y

end Zcash.Chain.Historical.Selection
