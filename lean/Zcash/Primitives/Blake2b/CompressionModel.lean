module

public import Zcash.Primitives.Blake2b.Constants

/- Adapted from endophysics/EthLib 9ced3fcf25487425bc74e0e9d62fa59829b3f5a1 (CC0-1.0).
   See ../Blake2b256/Compression/LICENSE-CC0. -/

@[expose] public section

namespace Zcash.Primitives.Blake2b

/-! ## The model

The model works on 64-bit vectors and rotates with the rotation of bit vectors.

It shares only the IV and the message schedule with the executable code.
-/

namespace Spec

/-- A word of BLAKE2b, `w = 64` bits, RFC 7693 §2.1.

Its addition is modulo `2^64`, as in §3.1. -/
abbrev Word := BitVec 64

/-- The mixing function G, RFC 7693 §3.1.

It rotates by the constants 32, 24, 16 and 63 of §2.1. -/
def mix (v : Vector Word 16) (a b c d : Fin 16) (x y : Word) : Vector Word 16 :=
  let v := v.set a (v[a] + v[b] + x)
  let v := v.set d ((v[d] ^^^ v[a]).rotateRight 32)
  let v := v.set c (v[c] + v[d])
  let v := v.set b ((v[b] ^^^ v[c]).rotateRight 24)
  let v := v.set a (v[a] + v[b] + y)
  let v := v.set d ((v[d] ^^^ v[a]).rotateRight 16)
  let v := v.set c (v[c] + v[d])
  v.set b ((v[b] ^^^ v[c]).rotateRight 63)

/-- Round `i` of the loop of RFC 7693 §3.2.

It applies G to the four columns and then to the four diagonals of the work vector.

It reads the message words in the order of row `i mod 10` of the message schedule. -/
def round (m : Vector Word 16) (i : Nat) (v : Vector Word 16) : Vector Word 16 :=
  let s := SIGMA[i % 10]
  let v := mix v 0 4  8 12 m[s[0]]  m[s[1]]
  let v := mix v 1 5  9 13 m[s[2]]  m[s[3]]
  let v := mix v 2 6 10 14 m[s[4]]  m[s[5]]
  let v := mix v 3 7 11 15 m[s[6]]  m[s[7]]
  let v := mix v 0 5 10 15 m[s[8]]  m[s[9]]
  let v := mix v 1 6 11 12 m[s[10]] m[s[11]]
  let v := mix v 2 7  8 13 m[s[12]] m[s[13]]
  mix v 3 4  9 14 m[s[14]] m[s[15]]

/-- The work vector after rounds `0` to `n - 1` of the loop of RFC 7693 §3.2. -/
def rounds (m : Vector Word 16) (v : Vector Word 16) : Nat → Vector Word 16
  | 0 => v
  | n + 1 => round m n (rounds m v n)

/-- The compression function F of RFC 7693 §3.2, with `r` rounds.

- `h` is the state and `m` is the message block.
- `t` is the 128-bit offset counter and `f` is the final block flag.

It takes the offset counter as one 128-bit vector, as §3.2 does.

The RFC fixes `r = 12`, and EIP-152 lets the caller choose `r`. -/
def compress (r : Nat) (h : Vector Word 8) (m : Vector Word 16) (t : BitVec 128) (f : Bool) :
    Vector Word 8 :=
  -- The work vector starts as the state followed by the IV.
  let v : Vector Word 16 := h ++ IV.map UInt64.toBitVec
  -- Word 12 takes `t mod 2^64` and word 13 takes `t >> 64`, both by exclusive-or.
  let v := v.set 12 (v[12] ^^^ t.setWidth 64)
  let v := v.set 13 (v[13] ^^^ (t >>> 64).setWidth 64)
  -- The final block inverts all bits of word 14.
  let v := if f then v.set 14 (~~~v[14]) else v
  let v := rounds m v r
  -- After the rounds, word `i` of the result is `h[i] ^ v[i] ^ v[i + 8]`.
  Vector.ofFn fun i => h[i] ^^^ v[i] ^^^ v[i.val + 8]

end Spec

end Zcash.Primitives.Blake2b
