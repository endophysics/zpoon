module

public import Zcash.Primitives.Blake2b256.Spec

/- Frozen model from ddd36172f68236fb346ae8a95aa243200135dd51, not a provider.
   Constants, Compression.Spec and Model below are namespace-renamed only.
   The earlier EthLib port retains its CC0 notice in each section. -/

@[expose] public section

open Zcash.Primitives.Blake2b256


/- Ported from ethereum/EthLib c91b04a0b688c48d4f01601b1bf62c2bc9a9f896 (CC0-1.0).
EthLib/Cryptography/Hash/{Sha512,Blake2b}.lean. The two sides share these RFC 7693 §§2.6–2.7 constants. -/

namespace Tests.PreMigration.Compression

def IV : Vector UInt64 8 := #v[
  0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
  0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179 ]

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

end Tests.PreMigration.Compression

/- Ported from ethereum/EthLib c91b04a0b688c48d4f01601b1bf62c2bc9a9f896 (CC0-1.0).
EthLib/Cryptography/Proofs/Hash/Blake2b.lean, BitVec model of RFC 7693 §§3.1–3.2. -/

namespace Tests.PreMigration.Compression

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

end Tests.PreMigration.Compression

namespace Tests.PreMigration.Model

open Compression.Spec (Word compress)

/-- Read the input as an infinite sequence with zero padding on the right. -/
def padded (bytes : ByteArray) (i : Nat) : UInt8 := (bytes.data[i]?).getD 0

/-- BLAKE2 specification §2.8, Table 1 (the optional fields are not specified
by RFC 7693). The 64 parameter bytes are `20 00 01 01`, 44 zeros, then the
16 personalization bytes. No key, salt, or tree parameters. -/
def parameterByte (p : Personalization) : Nat → UInt8
  | 0 => 32
  | 2 | 3 => 1
  | i => if i < 48 then 0 else padded p.val (i - 48)

/-- Little endian: the first byte is the least significant octet. -/
def word (bytes : Nat → UInt8) (offset : Nat) : Word :=
  let b := fun i => (bytes (offset + i)).toBitVec
  let high := ((b 7 ++ b 6) ++ b 5) ++ b 4
  (((high ++ b 3) ++ b 2) ++ b 1) ++ b 0

def initial (p : Personalization) : Vector Word 8 :=
  Vector.ofFn fun i => Compression.IV[i].toBitVec ^^^ word (parameterByte p) (8 * i.val)

def block (msg : ByteArray) (k : Nat) : Vector Word 16 :=
  Vector.ofFn fun i => word (padded msg) (128 * k + 8 * i.val)

/-- State after the first `k` complete, nonfinal blocks (RFC 7693 §3.3). -/
def fullBlocks (p : Personalization) (msg : ByteArray) : Nat → Vector Word 8
  | 0 => initial p
  | k + 1 => compress 12 (fullBlocks p msg k) (block msg k)
      (BitVec.ofNat 128 (128 * (k + 1))) false

/-- Ceiling division except the empty message also has one block. -/
def blockCount (n : Nat) : Nat := max 1 ((n + 127) / 128)

/-- Emit the low four words in little-endian order, not a display-order ID. -/
def output (h : Vector Word 8) : Digest :=
  let bytes := Vector.ofFn fun i : Fin 32 =>
    UInt8.ofBitVec (h[i.val / 8].extractLsb' (8 * (i.val % 8)) 8)
  ⟨⟨bytes.toArray⟩, bytes.size_toArray⟩

/-- Unkeyed, sequential BLAKE2b-256. Only the final compression sets the flag;
its count is the actual message length, not the padded length. The RFC domain
is `msg.size < 2^128`; the total interpretation uses modular counters beyond it. -/
def hash (p : Personalization) (msg : ByteArray) : Digest :=
  let k := blockCount msg.size - 1
  output (compress 12 (fullBlocks p msg k) (block msg k) (BitVec.ofNat 128 msg.size) true)

end Tests.PreMigration.Model
