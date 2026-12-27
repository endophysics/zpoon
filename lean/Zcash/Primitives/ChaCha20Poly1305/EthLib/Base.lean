module


/- Derived from ethereum/EthLib at f021f6b15d5730de7215e78652f6000f2efa8d66 (CC0-1.0).
   Source slices: Base/{Bytes,Word32,ByteOrder,Nat}.lean.
   See LICENSE-CC0 in this directory. -/

@[expose] public section

namespace Zcash.Primitives.ChaCha20Poly1305.EthLib.Base

/-- The bytes of a fixed-size object, in order.

Examples:
* `(bytesOfVector #v[10, 20]).data = #[10, 20]`
* `(bytesOfVector #v[10, 20]).size = 2`
-/
def bytesOfVector {n : Nat} (v : Vector UInt8 n) : ByteArray :=
  -- The length invariant is discarded, not checked: every object has one.
  ⟨v.toArray⟩

/-- The byte at index `i` of the buffer, or `0` past its end.

Use it only where the specification reads zeros past the end, and cite that rule at the call.

A decoder checks the length first, then reads with a proof that the byte exists.

It reads the byte in place, since the array of all the bytes would cost a copy of the buffer. -/
@[inline] def byteAtOrZero (data : ByteArray) (i : Nat) : UInt8 :=
  if h : i < data.size then data[i] else 0

/-- The exclusive or of two untyped byte strings, byte by byte, over the length of the first.

A byte past the end of the second string reads as zero.

It writes into the first string, so the bytes stay unboxed and an unshared string is not copied. -/
def xorByteArray (a b : ByteArray) : ByteArray :=
  go 0 a
where
  /-- Each byte from the index on is XORed with the byte of the second string. -/
  go (i : Nat) (acc : ByteArray) : ByteArray :=
    if h : i < acc.size then go (i + 1) (acc.set i (acc[i] ^^^ byteAtOrZero b i)) else acc
  termination_by acc.size - i
  decreasing_by simp only [ByteArray.set, ByteArray.size, Array.size_set] at h ⊢; omega

/-- The exclusive or keeps the length of the first string. -/
theorem xorByteArray_size (a b : ByteArray) : (xorByteArray a b).size = a.size := by
  suffices ∀ i acc, (xorByteArray.go b i acc).size = acc.size from this 0 a
  intro i acc
  induction i, acc using xorByteArray.go.induct b with
  | case1 i acc h ih =>
    rw [xorByteArray.go, dite_eq_left h, ih]
    simp only [ByteArray.set, ByteArray.size, Array.size_set]
  | case2 i acc h => rw [xorByteArray.go, dite_eq_right h]
/-- Rotate a 32-bit word left by `shift` bits, counted modulo 32. -/
@[inline] def rotl32 (x shift : UInt32) : UInt32 :=
  -- The bits shifted out at the top come back in at the bottom.
  (x <<< shift) ||| (x >>> (32 - shift))

/-- Four bytes, least significant first, read as a 32-bit word. -/
@[inline] def uint32OfBytes (b0 b1 b2 b3 : UInt8) : UInt32 :=
  -- Byte `i` lands at bits `8i` to `8i + 7`.
  b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24

/-- Byte `i` of the little-endian encoding of a 32-bit word, for `i` below 4.

For example, byte 1 of `0x12345678` is `0x56`. -/
@[inline] def uint32Byte (word : UInt32) (i : Nat) : UInt8 :=
  -- Bring bits `8i` to `8i + 7` to the bottom, then keep the low byte.
  (word >>> UInt32.ofNat (8 * i)).toUInt8

end Zcash.Primitives.ChaCha20Poly1305.EthLib.Base
namespace Zcash.Primitives.ChaCha20Poly1305.EthLib.Base.ByteOrder

/-- The `n` low bytes of `x`, least significant first.

A number below `256 ^ n` is written exactly, and a larger one keeps only `x % 256 ^ n`.

For example, the two low bytes of `0x1234` are `[0x34, 0x12]`. -/
def toLE (n x : Nat) : Vector UInt8 n :=
  -- Byte `i` holds bits `8i` to `8i + 7`.
  Vector.ofFn fun i => UInt8.ofNat (x >>> (8 * i.val))

/-- The number whose `n` bytes these are, the least significant first.

It is below `256 ^ n`.

For example, `[0x34, 0x12]` reads as `0x1234`. -/
def ofLE {n : Nat} (bytes : Vector UInt8 n) : Nat :=
  -- Horner's rule from the most significant byte, the last one, down.
  bytes.toArray.foldr (fun b acc => b.toNat + 256 * acc) 0

end Zcash.Primitives.ChaCha20Poly1305.EthLib.Base.ByteOrder

namespace Zcash.Primitives.ChaCha20Poly1305.EthLib.Base

/-- The quotient `ceil(a / b)`: the fewest blocks of `b` that cover `a`, and `0` when `b = 0`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

end Zcash.Primitives.ChaCha20Poly1305.EthLib.Base
