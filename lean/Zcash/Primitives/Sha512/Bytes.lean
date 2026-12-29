module

public import Zcash.Primitives.Sha512.Internal.Exec
public import Zcash.Encoding.Fields.Spec

/-! Byte entrypoints used by verification without the SHA-512 refinement proof closure. -/

@[expose] public section

namespace Zcash.Primitives.Sha512

open Zcash.Encoding.Fields (littleEndianValue)

/-- The SHA-512 digest in standard byte order: eight big-endian words, 64 bytes. -/
def digest (message : ByteArray) : ByteArray := Internal.hash message

/-- The same digest bytes read as one little-endian integer. No point or word is re-encoded. -/
def digestLE (message : ByteArray) : BitVec 512 :=
  BitVec.ofNat 512 (littleEndianValue (digest message) 0 64)

end Zcash.Primitives.Sha512
