module

public import Zcash.Pools.Sapling.CircuitInputs
public import Zcash.Pools.Sapling.Statement.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingCircuit

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement

/-- The Fr vector for the proof verifier has no constant-one slot. -/
def explicit (k : SaplingCircuitKind) (i : k.Inputs) : List Fr :=
  (k.instances i).map Jubjub.toField

theorem primary_eq (k : SaplingCircuitKind) (i : k.Inputs) :
    k.primary i = 1 :: explicit k i := rfl

/-- Recover exactly the receipt's unsigned field words and a single constant
slot. The map does not discard high nullifier bits or normalize a receipt. -/
theorem primary_words (k : SaplingCircuitKind) (i : k.Inputs) :
    ((k.primary i).map Jubjub.ofField).map Fin.val = 1 :: (k.instances i).map Fin.val := by
  rw [k.primary_recover i]
  rfl

def InputDomain : (k : SaplingCircuitKind) → k.Inputs → Prop
  | .spend, i => i.Domain
  | .output, i => i.Domain

/-- Equality in Fr identifies the original represented points, not just
coordinates detached from their bytes, and identifies the entire nullifier.
Only canonical on-curve domains are needed, not contextual non-smallness. -/
theorem primary_identifies {k : SaplingCircuitKind} {i j : k.Inputs}
    (di : InputDomain k i) (dj : InputDomain k j) (eq : k.primary i = k.primary j) : i = j := by
  have same := congrArg (List.map Jubjub.ofField) eq
  rw [k.primary_recover, k.primary_recover] at same
  have instances := (List.cons.inj same).2
  cases k with
  | spend => exact i.instance_exact.2.2 j di dj instances
  | output => exact i.instance_exact.2.2 j di dj instances

theorem spend_primary_ne_output (i : SpendInputs) (j : OutputInputs) :
    SaplingCircuitKind.spend.primary i ≠ SaplingCircuitKind.output.primary j := by
  intro eq
  have lengths : 8 = 6 := congrArg List.length eq
  omega

end Zcash.Validation.Historical.SaplingCircuit
