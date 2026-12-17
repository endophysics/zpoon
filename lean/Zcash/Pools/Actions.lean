module

public import Zcash.Types
public import Zcash.Accounting.Amount

@[expose] public section

namespace Zcash.Pools.Actions

open Zcash.Types (Hash32)

/-- Shared decoded representation; Orchard and Ironwood select their own flag policies. -/
structure Bundle where
  flags : UInt8
  balance : Int
  anchor : Hash32
  nullifiers : List Hash32
  commitments : List Hash32
  proofBytes : Nat
  deriving DecidableEq, BEq

def spendsEnabled (bundle : Bundle) : Prop := bundle.flags.toNat % 2 = 1

def outputsEnabled (bundle : Bundle) : Prop := bundle.flags.toNat / 2 % 2 = 1

instance (bundle : Bundle) : Decidable (spendsEnabled bundle) := by unfold spendsEnabled; infer_instance
instance (bundle : Bundle) : Decidable (outputsEnabled bundle) := by unfold outputsEnabled; infer_instance

def HasInputs : Option Bundle → Prop
  | none => False
  | some bundle => spendsEnabled bundle ∧ bundle.nullifiers ≠ []

def HasOutputs : Option Bundle → Prop
  | none => False
  | some bundle => outputsEnabled bundle ∧ bundle.commitments ≠ []

instance (bundle : Option Bundle) : Decidable (HasInputs bundle) := by
  unfold HasInputs
  split <;> infer_instance

instance (bundle : Option Bundle) : Decidable (HasOutputs bundle) := by
  unfold HasOutputs
  split <;> infer_instance

/-- The exact proof-size constraint is not interchangeable with Halo2 decoder acceptance. -/
def Shape (maxFlags : Nat) : Option Bundle → Prop
  | none => True
  | some bundle =>
      bundle.nullifiers ≠ [] ∧ bundle.nullifiers.length = bundle.commitments.length ∧
        bundle.flags.toNat ≤ maxFlags ∧ bundle.flags.toNat % 4 ≠ 0 ∧
          bundle.proofBytes = 2720 + 2272 * bundle.nullifiers.length ∧
            Zcash.Accounting.ValidAmount true bundle.balance

instance (maxFlags : Nat) (bundle : Option Bundle) : Decidable (Shape maxFlags bundle) := by
  unfold Shape
  split <;> infer_instance

end Zcash.Pools.Actions
