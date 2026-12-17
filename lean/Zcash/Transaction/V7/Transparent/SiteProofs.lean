module

public import Zcash.Transaction.V7.Transparent.Sites

@[expose] public section

namespace Zcash.Transaction.V7.Transparent
open Zcash.Encoding.Fields Zcash.Types

def LegacyValuesValid (x : Owned) : Prop :=
  ∀ o ∈ x.body.effects.outputs, 0 ≤ o.value ∧ o.value ≤ 2100000000000000

def PQCreationValid (x : Owned) : Prop :=
  ∀ o ∈ x.body.effects.pqOutputs,
    (0 ≤ o.data.value ∧ o.data.value ≤ 2100000000000000) ∧
      o.data.format = 0 ∧ o.data.scheme = 1

def PQNonNullValid (x : Owned) : Prop :=
  ∀ i ∈ x.body.effects.pqInputs,
    ¬ (i.data.previousOutput.hash = Hash32.zero ∧ i.data.previousOutput.index = 0xffffffff)

def CoinbaseInputsValid (x : Owned) : Prop :=
  x.owner.coinbase = true → x.body.effects.inputs = [] ∧ x.body.effects.pqInputs = []

def VariantsValid (x : Owned) (kind : Kind) : Prop :=
  ∀ s ∈ sites x kind, s.variant = some 0

@[simp] theorem legacyValues_iff (x : Owned) :
    (localChecks x).legacyValues = true ↔ LegacyValuesValid x := by
  simp [localChecks, LegacyValuesValid, moneyRange, List.all_eq_true]

@[simp] theorem pqCreation_iff (x : Owned) :
    (localChecks x).pqCreation = true ↔ PQCreationValid x := by
  simp [localChecks, PQCreationValid, moneyRange, List.all_eq_true, Bool.and_eq_true, and_assoc]

@[simp] theorem pqNonNull_iff (x : Owned) :
    (localChecks x).pqNonNull = true ↔ PQNonNullValid x := by
  simp only [localChecks, PQNonNullValid, List.all_eq_true, nonNull, decide_eq_true_eq]

@[simp] theorem coinbaseInputs_iff (x : Owned) :
    (localChecks x).coinbaseInputs = true ↔ CoinbaseInputsValid x := by
  cases h : x.owner.coinbase <;>
    simp [localChecks, CoinbaseInputsValid, h, Bool.and_eq_true, List.isEmpty_iff]

@[simp] theorem pqVariants_iff (x : Owned) :
    (localChecks x).pqVariants = true ↔ VariantsValid x .pq := by
  simp [localChecks, VariantsValid, List.all_eq_true]

@[simp] theorem legacyVariants_iff (x : Owned) :
    (localChecks x).legacyVariants = true ↔ VariantsValid x .legacy := by
  simp [localChecks, VariantsValid, List.all_eq_true]

@[simp] theorem agrees_iff (s : Site) (coin : SuppliedCoin) :
    agrees s coin = true ↔ s.kind = coin.kind ∧ s.input.data.previousOutput = coin.outpoint := by
  simp [agrees]

end Zcash.Transaction.V7.Transparent
