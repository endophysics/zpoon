module

public import Zcash.Experimental.NU8.Policy.Types

@[expose] public section

namespace Zcash.Experimental.NU8.Policy

open Zcash.Upgrades.Historical
open Zcash.Transaction.V7

def txLockTime : Tx → Nat
  | .old (.v5 b) => b.lockTime.toNat
  | .old (.v6 b) => b.lockTime.toNat
  | .v7 v => v.transparent.elim 0 (fun t => (t.body.effects.lockTime.getD 0).toNat)

def txExpiry : Tx → Nat
  | .old (.v5 b) => b.expiryHeight.toNat
  | .old (.v6 b) => b.expiryHeight.toNat
  | .v7 v => v.envelope.header.expiry

def txSequences : Tx → List Nat
  | .old b => b.inputs.map (·.sequence)
  | .v7 v => (Coins.modernInputs v).map (·.sequence)

/-- The strict comparison uses the candidate header time, not host time. -/
def Final (height time : Nat) (t : Tx) : Prop :=
  txLockTime t = 0 ∨ (∀ s ∈ txSequences t, s = 0xffffffff) ∨
    (if txLockTime t < 500000000 then txLockTime t < height else txLockTime t < time)

instance (height time t) : Decidable (Final height time t) := by
  unfold Final
  infer_instance

def Eligible (height time : Nat) (t : Tx) : Prop :=
  Final height time t ∧
  if t.coinbase then txExpiry t = height
  else txExpiry t < 500000000 ∧ (txExpiry t = 0 ∨ height ≤ txExpiry t)

instance (height time t) : Decidable (Eligible height time t) := by
  unfold Eligible
  infer_instance

/-- Counts read all descriptions, including disabled actions and coinbase. -/
def transactionCounts : Tx → Nu7ShieldedCounts
  | .old (.v5 b) => ⟨b.orchard.actions.length, 0, b.sapling.spends.length,
      b.sapling.outputs.length, b.sprout.length⟩
  | .old (.v6 b) => ⟨b.orchard.actions.length, b.ironwood.actions.length,
      b.sapling.spends.length, b.sapling.outputs.length, 0⟩
  | .v7 v => ⟨v.shielded.orchard.elim 0 (fun x => x.body.effects.actions.length),
      v.shielded.ironwood.elim 0 (fun x => x.body.effects.actions.length),
      v.shielded.sapling.elim 0 (fun x => x.body.effects.spends.length),
      v.shielded.sapling.elim 0 (fun x => x.body.effects.outputs.length), 0⟩

/-- Description indices are encoded in two bytes for each individual kind. -/
def DescriptionBound (t : Tx) : Prop :=
  let c := transactionCounts t
  c.orchardActions < 65536 ∧ c.ironwoodActions < 65536 ∧
    c.saplingSpends < 65536 ∧ c.saplingOutputs < 65536

instance (t) : Decidable (DescriptionBound t) := by unfold DescriptionBound; infer_instance

def sourceCounts : List Tx → Nu7ShieldedCounts
  | [] => .zero
  | t :: ts => (transactionCounts t).add (sourceCounts ts)

def WithinLimits (xs : List Tx) : Prop :=
  (∀ t ∈ xs, DescriptionBound t) ∧
  let c := sourceCounts xs
  c.orchardActions ≤ 330 ∧ c.ironwoodActions ≤ 330 ∧
    c.saplingSpends + c.saplingOutputs ≤ 300 ∧ c.joinSplits = 0 ∧ c.sharedActions ≤ 330

instance (xs) : Decidable (WithinLimits xs) := by unfold WithinLimits; infer_instance

end Zcash.Experimental.NU8.Policy
