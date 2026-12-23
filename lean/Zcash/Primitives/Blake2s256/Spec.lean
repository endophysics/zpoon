module

public import Std

@[expose] public section

namespace Zcash.Primitives.Blake2s256

/-- Exactly eight parameter-block personalization bytes. -/
abbrev Personalization := { bytes : ByteArray // bytes.size = 8 }
/-- The 32 raw digest bytes, in algorithm order. -/
abbrev Digest := { bytes : ByteArray // bytes.size = 32 }
abbrev Interpretation := Personalization → ByteArray → Digest

/-- Reject invalid widths; do not pad or truncate. -/
def parsePersonalization (b : ByteArray) : Option Personalization :=
  if h : b.size = 8 then some ⟨b, h⟩ else none

def zeroPersonalization : Personalization := ⟨⟨Array.replicate 8 0⟩, by decide⟩
def zero : Digest := ⟨⟨Array.replicate 32 0⟩, by decide⟩

end Zcash.Primitives.Blake2s256
