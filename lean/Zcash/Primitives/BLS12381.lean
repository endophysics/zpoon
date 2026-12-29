module

public import Zcash.Primitives.EthLib.Cryptography.Bls.Pairing

/-! Concrete BLS12-381 arithmetic for Zcash. This leaf does not check point
admission and does not import proof machinery. Bellman proof and key encoding
rules belong to their respective codecs, not to the arithmetic.

The arithmetic and its proof dependencies adapt `ethereum/EthLib` at
`ed875221f0708d5dd52096020423ddbc54185de3`, under the CC0-1.0 terms in
`EthLib/LICENSE-CC0`. Imports use Zcash's existing EthLib source tree and
Mathlib pin; the upstream package and its Ethereum consumers are not selected.
-/

@[expose] public section

namespace Zcash.Primitives.BLS12381

abbrev Fp := EthLib.Cryptography.Bls.Fp
abbrev Fp2 := EthLib.Cryptography.Bls.Fp2 Fp
abbrev Fp6 := EthLib.Cryptography.Bls.Fp6 Fp
abbrev Fp12 := EthLib.Cryptography.Bls.Fp12 Fp

abbrev G1 := EthLib.Cryptography.Bls.G1
abbrev G2 := EthLib.Cryptography.Bls.G2

/-- The concrete optimal-ate pairing. On the prime-order subgroups its values
lie in the group of scalar-order roots of unity in `Fp12`. -/
abbrev pairing (p : G1) (q : G2) : Fp12 :=
  EthLib.Cryptography.Bls.pairing p q

/-- Test the product of pairings against one using a shared Miller loop. -/
abbrev pairingCheck (pairs : Array (G1 × G2)) : Bool :=
  EthLib.Cryptography.Bls.pairingCheck pairs

end Zcash.Primitives.BLS12381
