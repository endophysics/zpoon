module

public import Zcash.Pools.Sapling.Circuit.R1CS
public import Zcash.Validation.Historical.SaplingCircuitInputs
public import Zcash.Validation.Historical.SaplingBalanceSpec

@[expose] public section

namespace Zcash.Validation.Historical.SaplingCircuit

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement Zcash.Pools.Sapling.Circuit
open SaplingAuthorization (spendKey outputKey)

/-- The selected verification key role, not the identity of a circuit. -/
def historicalKeyId : SaplingCircuitKind → String
  | .spend => spendKey
  | .output => outputKey

structure Assignments where
  spends : List R1CS.Assignment
  outputs : List R1CS.Assignment

/-- These functions identify *proof bytes at an ordinal*. The transcript
retains ownership; the relation below does not perform input discovery. -/
structure ProofBytes where
  spends : Nat → Option ByteArray
  outputs : Nat → Option ByteArray

/-- This relation concerns only the ordered matrix, the input and the
assignment. No wire decoder, setup selection or concrete hash implementation
is needed to state the public-input condition. -/
def ConstraintInput (k : SaplingCircuitKind) (system : R1CS.System) (i : k.Inputs)
    (assignment : R1CS.Assignment) : Prop :=
  R1CS.Satisfied system assignment ∧ assignment.publicInputs = k.primary i

end Zcash.Validation.Historical.SaplingCircuit
