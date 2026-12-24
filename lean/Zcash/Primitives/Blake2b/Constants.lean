module

/- Adapted from endophysics/EthLib 9ced3fcf25487425bc74e0e9d62fa59829b3f5a1 (CC0-1.0).
   See ../Blake2b256/Compression/LICENSE-CC0. -/

@[expose] public section

namespace Zcash.Primitives.Blake2b

/-! ## Parameters

RFC 7693 §2.1 fixes the parameters of BLAKE2b:

- A word has `w = 64` bits.
- F runs `r = 12` rounds.
- G rotates by `(R1, R2, R3, R4) = (32, 24, 16, 63)`.

A word is a `UInt64`, so `+` is the addition modulo `2^64` of §3.1.

The RFC's `^` is exclusive-or (§2.3), which Lean writes `^^^`. -/

/-- The initialization vector, RFC 7693 §2.6.

Word `i` is `floor(2^64 * frac(sqrt(p)))`, where `p` is the `(i + 1)`-th prime.

These are also the initial words of SHA-512 (FIPS 180-4 §5.3.5). -/
def IV : Vector UInt64 8 := #v[
  0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
  0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179 ]

/-- The message schedule, RFC 7693 §2.7.

Round `i` reads the 16 message words in the order of row `i mod 10`.

So rounds 10 and 11 of BLAKE2b reuse rows 0 and 1. -/
def SIGMA : Vector (Vector (Fin 16) 16) 10 := #v[
  #v[ 0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15],
  #v[14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3],
  #v[11,  8, 12,  0,  5,  2, 15, 13, 10, 14,  3,  6,  7,  1,  9,  4],
  #v[ 7,  9,  3,  1, 13, 12, 11, 14,  2,  6,  5, 10,  4,  0, 15,  8],
  #v[ 9,  0,  5,  7,  2,  4, 10, 15, 14,  1, 11, 12,  6,  8,  3, 13],
  #v[ 2, 12,  6, 10,  0, 11,  8,  3,  4, 13,  7,  5, 15, 14,  1,  9],
  #v[12,  5,  1, 15, 14, 13,  4, 10,  0,  7,  6,  3,  9,  2,  8, 11],
  #v[13, 11,  7, 14, 12,  1,  3,  9,  5,  0, 15,  4,  8,  6,  2, 10],
  #v[ 6, 15, 14,  9, 11,  3,  0,  8, 12,  2, 13,  7,  1,  4, 10,  5],
  #v[10,  2,  8,  4,  7,  6,  1,  5, 15, 11,  9, 14,  3, 12, 13,  0]]

end Zcash.Primitives.Blake2b
