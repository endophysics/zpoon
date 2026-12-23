module

public import Zcash.Primitives.Blake2b

@[expose] public section

namespace Zcash.Primitives.Blake2b256

/-- The parameter-block personalization, not part of the message. -/
abbrev Personalization := { bytes : ByteArray // bytes.size = 16 }

abbrev parsePersonalization := Blake2b.parsePersonalization
abbrev zeroPersonalization := Blake2b.zeroPersonalization

/-- Raw output bytes in digest order. No transaction-ID display conversion. -/
abbrev Digest := { bytes : ByteArray // bytes.size = 32 }

/-- Unkeyed sequential BLAKE2b with digest length 32, no salt, and this exact
personalization. The algorithm and concrete implementation are not proved here. -/
abbrev Interpretation := Personalization → ByteArray → Digest

/-- ZIP 143 and ZIP 243 use a literal zero digest for a disabled component, not a hash of
an empty message and not a fallback for failed hashing. -/
def zero : Digest := ⟨⟨Array.replicate 32 0⟩, by decide⟩

end Zcash.Primitives.Blake2b256
