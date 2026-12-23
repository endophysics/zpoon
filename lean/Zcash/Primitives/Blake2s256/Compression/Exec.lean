module

public import Zcash.Primitives.Blake2s256.Compression.Constants

@[expose] public section

/- Adapted for BLAKE2s from ethereum/EthLib c91b04a0b688c48d4f01601b1bf62c2bc9a9f896 (CC0-1.0).
EthLib/Cryptography/Hash/Blake2b.lean. UInt32 arithmetic wraps modulo 2^32. -/

namespace Zcash.Primitives.Blake2s256.Compression

/-- Rotation of a word right by `n` bits, for `0 < n < 32`, RFC 7693 §2.3.

The RFC defines it as `(x >> n) ^ (x << (w - n))`.

Lean's `>>>` is the RFC's shift `>>`, so the rotation is spelled out. -/
@[inline] def rotr (x : UInt32) (n : UInt32) : UInt32 :=
  -- RFC: `x >>> n = (x >> n) ^ (x << (w - n))`, with `w = 32`.
  (x >>> n) ^^^ (x <<< (32 - n))

/-- The mixing function G, RFC 7693 §3.1.

It mixes the message words `x` and `y` into the words `a`, `b`, `c` and `d` of the work vector.
-/
def mix (v : Vector UInt32 16) (a b c d : Fin 16) (x y : UInt32) : Vector UInt32 16 :=
  -- `v[a] := (v[a] + v[b] + x) mod 2**w`.
  let v := v.set a (v[a] + v[b] + x)
  -- `v[d] := (v[d] ^ v[a]) >>> R1`, with `R1 = 16`.
  let v := v.set d (rotr (v[d] ^^^ v[a]) 16)
  -- `v[c] := (v[c] + v[d]) mod 2**w`.
  let v := v.set c (v[c] + v[d])
  -- `v[b] := (v[b] ^ v[c]) >>> R2`, with `R2 = 12`.
  let v := v.set b (rotr (v[b] ^^^ v[c]) 12)
  -- `v[a] := (v[a] + v[b] + y) mod 2**w`.
  let v := v.set a (v[a] + v[b] + y)
  -- `v[d] := (v[d] ^ v[a]) >>> R3`, with `R3 = 8`.
  let v := v.set d (rotr (v[d] ^^^ v[a]) 8)
  -- `v[c] := (v[c] + v[d]) mod 2**w`.
  let v := v.set c (v[c] + v[d])
  -- `v[b] := (v[b] ^ v[c]) >>> R4`.
  v.set b (rotr (v[b] ^^^ v[c]) 7)

/-! ## The compression function F -/

/-- Round `i` of F, RFC 7693 §3.2.

Read the work vector as a 4 x 4 matrix, row by row.

The round mixes its columns, then its diagonals. -/
def round (m : Vector UInt32 16) (i : Nat) (v : Vector UInt32 16) : Vector UInt32 16 :=
  -- `s[0..15] := SIGMA[i mod 10][0..15]`.
  let s := SIGMA[i % 10]
  -- The four columns.
  --
  -- `v := G( v, 0, 4,  8, 12, m[s[ 0]], m[s[ 1]] )`.
  let v := mix v 0 4  8 12 m[s[0]]  m[s[1]]
  -- `v := G( v, 1, 5,  9, 13, m[s[ 2]], m[s[ 3]] )`.
  let v := mix v 1 5  9 13 m[s[2]]  m[s[3]]
  -- `v := G( v, 2, 6, 10, 14, m[s[ 4]], m[s[ 5]] )`.
  let v := mix v 2 6 10 14 m[s[4]]  m[s[5]]
  -- `v := G( v, 3, 7, 11, 15, m[s[ 6]], m[s[ 7]] )`.
  let v := mix v 3 7 11 15 m[s[6]]  m[s[7]]
  -- The four diagonals.
  --
  -- `v := G( v, 0, 5, 10, 15, m[s[ 8]], m[s[ 9]] )`.
  let v := mix v 0 5 10 15 m[s[8]]  m[s[9]]
  -- `v := G( v, 1, 6, 11, 12, m[s[10]], m[s[11]] )`.
  let v := mix v 1 6 11 12 m[s[10]] m[s[11]]
  -- `v := G( v, 2, 7,  8, 13, m[s[12]], m[s[13]] )`.
  let v := mix v 2 7  8 13 m[s[12]] m[s[13]]
  -- `v := G( v, 3, 4,  9, 14, m[s[14]], m[s[15]] )`.
  mix v 3 4  9 14 m[s[14]] m[s[15]]

/-- The rounds `start` to `start + count - 1` of F, in order.

It recurses on the count, so the kernel can unfold it.

It is a tail call, so it compiles to a loop, even for `2^32 - 1` rounds. -/
def roundsFrom (m : Vector UInt32 16) (start : Nat) : Nat → Vector UInt32 16 → Vector UInt32 16
  | 0, v => v
  | count + 1, v => roundsFrom m (start + 1) count (round m start v)

/-- The compression function F, RFC 7693 §3.2, with `rounds` rounds.

- `h` is the state, 8 words.
- `m` is the message block, 16 words.
- `t0` and `t1` are the low and high words of the 64-bit offset counter `t`.
- `f` is the final block flag.

It returns the new state.

With 10 rounds it is the F of BLAKE2s. -/
def compress (rounds : Nat) (h : Vector UInt32 8) (m : Vector UInt32 16) (t0 t1 : UInt32)
    (f : Bool) : Vector UInt32 8 :=
  -- `v[0..7] := h[0..7]` and `v[8..15] := IV[0..7]`.
  let v : Vector UInt32 16 := h ++ IV
  -- `v[12] := v[12] ^ (t mod 2**w)`, the low word of the offset, given as `t0`.
  let v := v.set 12 (v[12] ^^^ t0)
  -- `v[13] := v[13] ^ (t >> w)`, the high word, given as `t1`.
  let v := v.set 13 (v[13] ^^^ t1)
  -- `IF f = TRUE THEN v[14] := v[14] ^ 0xFF..FF`.
  let v := if f then v.set 14 (v[14] ^^^ 0xFFFFFFFF) else v
  -- `FOR i = 0 TO r - 1 DO`, with `r` the given number of rounds.
  let v := roundsFrom m 0 rounds v
  -- `FOR i = 0 TO 7 DO h[i] := h[i] ^ v[i] ^ v[i + 8]`.
  Vector.ofFn fun i => h[i] ^^^ v[i] ^^^ v[i.val + 8]

end Zcash.Primitives.Blake2s256.Compression
