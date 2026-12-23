module

public import Zcash.Primitives.Blake2b512.Spec
public import EthLib.Cryptography.Hash.Blake2b.Digest

@[expose] public section

namespace Zcash.Primitives.Blake2b512

/-- All 64 bytes, before any consumer-specific scalar reduction or truncation. -/
def hash (p : Personalization) (msg : ByteArray) : Digest :=
  Blake2b.ofVector (EthLib.Cryptography.Hash.Blake2b.hash512 (Blake2b.toVector p) msg)

def unpersonalized (msg : ByteArray) : Digest := hash zeroPersonalization msg

end Zcash.Primitives.Blake2b512
