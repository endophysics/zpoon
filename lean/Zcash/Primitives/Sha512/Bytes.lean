module

public import Zcash.Primitives.Sha512.Internal.Exec
public import Zcash.Encoding.Fields.Spec
import Zcash.Encoding.Fields.Proofs

/-! Byte entrypoints used by verification without the SHA-512 refinement proof closure. -/

@[expose] public section

namespace Zcash.Primitives.Sha512

open Zcash.Encoding.Fields (littleEndianValue littleEndianValue_in_range)

/-- The SHA-512 digest in standard byte order: eight big-endian words, 64 bytes. -/
def digest (message : ByteArray) : ByteArray := Internal.hash message

/-- The same digest bytes read as one little-endian integer. No point or word is re-encoded. -/
def digestLE (message : ByteArray) : BitVec 512 :=
  BitVec.ofNat 512 (littleEndianValue (digest message) 0 64)

set_option exponentiation.threshold 512 in
/-- No bits are truncated when packing all 64 digest bytes into the Ed25519 challenge word. -/
theorem digestLE_toNat (message : ByteArray) :
    (digestLE message).toNat = littleEndianValue (digest message) 0 64 := by
  have width : (256 : Nat) ^ 64 = 2 ^ 512 := (Nat.pow_mul 2 8 64).symm
  rw [digestLE, BitVec.toNat_ofNat, ← width,
    Nat.mod_eq_of_lt (littleEndianValue_in_range (digest message) 0 64)]

/-- FIPS 180-4 admits byte strings of strictly fewer than `2^125` bytes. -/
def StandardDomain (message : ByteArray) : Prop := message.size < 2 ^ 125

end Zcash.Primitives.Sha512
