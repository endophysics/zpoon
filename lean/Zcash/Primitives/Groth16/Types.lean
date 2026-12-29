module

public import Zcash.Pools.Sapling.CircuitInputs
public import Zcash.Primitives.EthLib.Cryptography.Bls.Compress

@[expose] public section

namespace Zcash.Primitives.Groth16

open EthLib.Cryptography.Bls Zcash.Pools.Sapling

/-- The selected `groth16` 0.2.2 proof is A in G1, B in G2, C in G1. -/
structure Proof where
  a : G1
  b : G2
  c : G1

/-- Preserve even the two fixed G1 points unused by the validation equation. -/
structure VerifyingKey where
  alpha : G1
  betaG1 : G1
  beta : G2
  gamma : G2
  deltaG1 : G1
  delta : G2
  ic : List G1

inductive DecodeError where
  | proofLength | keyLength | icLength
  | invalidG1 | invalidG2 | infinity | subgroup
  deriving Repr, DecidableEq

/-- The parameter prefix ends after six uncompressed points, a big-endian
    u32 count, and exactly `n` uncompressed G1 points. -/
def keySize (n : Nat) : Nat := 868 + 96 * n

end Zcash.Primitives.Groth16
