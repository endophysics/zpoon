module

public import Std

@[expose] public section

namespace Zcash.Chain.Historical.Selection

def Dominates {α : Type} (work rank : α → Nat) (a b : α) : Prop :=
  work b ≤ work a ∧ (work b = work a → rank a ≤ rank b)

instance {α : Type} (work rank : α → Nat) (a b : α) : Decidable (Dominates work rank a b) :=
  inferInstanceAs (Decidable (_ ∧ (_ → _)))

def Best {α : Type} (work rank : α → Nat) (xs : List α) (a : α) : Prop :=
  a ∈ xs ∧ ∀ b ∈ xs, Dominates work rank a b

end Zcash.Chain.Historical.Selection
