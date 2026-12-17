module

public import Zcash.Types

@[expose] public section

namespace Zcash.Primitives.Sha256

/-- The SHA-256 digest in its raw output order, not a `uint256` display string. -/
abbrev Digest := { bytes : ByteArray // bytes.size = 32 }

/-- The one cryptographic assumption of the composition: the interpretation
computes one FIPS 180-4 SHA-256 application on the supplied bytes. The pure
model is total; operational transport limits do not restrict transaction grammar. -/
abbrev Interpretation := ByteArray → Digest

/-- The Zcash `uint256` interpretation of raw digest bytes. -/
def Digest.toHash32 (digest : Digest) : Zcash.Types.Hash32 :=
  Zcash.Types.Hash32.ofWireBytes32 digest.val digest.property

end Zcash.Primitives.Sha256
