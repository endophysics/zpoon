module

public import Zcash.Primitives.EthLib.Cryptography.Bls.G1
public import Zcash.Pools.Sapling.CircuitInputs

@[expose] public section

namespace Zcash.Primitives.Groth16

open EthLib.Cryptography.Bls (G1)
open Zcash.Pools

/-- Extend an existing accumulator, requiring both input suffixes to end together. -/
def accumulateFrom (acc : G1) (inputs : List Sapling.Fr) (ic : List G1) : Option G1 :=
  match inputs, ic with
  | [], [] => some acc
  | x :: xs, p :: ps => accumulateFrom (G1.add acc (G1.mulNat p x.val)) xs ps
  | _, _ => none

/-- The caller supplies only the explicit inputs. Slot zero is added once with
    coefficient one, and neither an extra coefficient nor an extra point is ignored. -/
def accumulate (ic : List G1) (inputs : List Sapling.Fr) : Option G1 :=
  match ic with
  | [] => none
  | p :: ps => accumulateFrom p inputs ps

@[simp] theorem accumulate_constant (p : G1) : accumulate [p] [] = some p := rfl

end Zcash.Primitives.Groth16
