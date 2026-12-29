module

public import Zcash.Pools.Sapling.Statement.JubjubGroup

@[expose] public section

namespace Zcash.Pools.Sapling

open Statement

/-- The BLS12-381 scalar field is the Jubjub **base** field. Its canonical
    representatives are already used by the source plan. -/
abbrev Fr := Statement.Jubjub.F

inductive SaplingCircuitKind where
  | spend
  | output
  deriving DecidableEq, Repr

namespace SaplingCircuitKind

def arity : SaplingCircuitKind → Nat
  | .spend => 7
  | .output => 5

def Inputs : SaplingCircuitKind → Type
  | .spend => SpendInputs
  | .output => OutputInputs

/-- The SDK queue contains only explicit inputs, in statement order. -/
def instances : (k : SaplingCircuitKind) → k.Inputs → List BaseField
  | .spend, i => i.instanceValues
  | .output, i => i.instanceValues

/-- Slot zero of the CS and IC vector, never an extra explicit input. -/
def primary (k : SaplingCircuitKind) (i : k.Inputs) : List Fr :=
  1 :: (k.instances i).map Jubjub.toField

@[simp] theorem instances_length (k : SaplingCircuitKind) (i : k.Inputs) :
    (k.instances i).length = k.arity := by cases k <;> rfl

@[simp] theorem primary_length (k : SaplingCircuitKind) (i : k.Inputs) :
    (k.primary i).length = k.arity + 1 := by simp [primary]

theorem spend_primary (i : SpendInputs) :
    spend.primary i = i.primaryInputs.map Jubjub.toField := rfl

theorem output_primary (i : OutputInputs) :
    output.primary i = i.primaryInputs.map Jubjub.toField := rfl

/-- Recover precisely the canonical input representatives, not an arbitrary
    integer vector congruent to them modulo Fr. -/
theorem primary_recover (k : SaplingCircuitKind) (i : k.Inputs) :
    (k.primary i).map Jubjub.ofField = 1 :: k.instances i := by
  have one : Jubjub.ofField 1 = 1 := rfl
  simp [primary, one, Function.comp_def]

end SaplingCircuitKind
end Zcash.Pools.Sapling
