module

public import Zcash.Pools.Sprout.Statement.Ed25519
public import Zcash.Primitives.Sha512.Bytes

@[expose] public section

namespace Zcash.Pools.Sprout.Statement.Ed25519

/-- SHA-512 with the little-endian interpretation expected by the Ed25519 statement. -/
def concreteSha512 : Sha512 := Zcash.Primitives.Sha512.digestLE

end Zcash.Pools.Sprout.Statement.Ed25519
