module

public import Zcash.Primitives.Blake2b

@[expose] public section

namespace Zcash.Primitives.Blake2b512

abbrev Personalization := {bytes : ByteArray // bytes.size = 16}
abbrev Digest := {bytes : ByteArray // bytes.size = 64}
abbrev Interpretation := Personalization → ByteArray → Digest
abbrev parsePersonalization := Blake2b.parsePersonalization
abbrev zeroPersonalization := Blake2b.zeroPersonalization

end Zcash.Primitives.Blake2b512
