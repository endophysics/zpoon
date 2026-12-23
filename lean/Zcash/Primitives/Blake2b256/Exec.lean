module

public import Zcash.Primitives.Blake2b256.Spec
public import Zcash.Primitives.Blake2b256.Compression.Exec
public import EthLib.Cryptography.Hash.Blake2b.Digest

@[expose] public section

namespace Zcash.Primitives.Blake2b256

/-- Synthetic counter probes use the same low/high order as the RFC compression call. -/
def Exec.compression (h : Vector UInt64 8) (m : Vector UInt64 16) (count : Nat) (last : Bool) :=
  Compression.compress 12 h m count.toUInt64 (count / 2^64).toUInt64 last

/-- Parameter length 32 at initialization; not a prefix of the 64-byte digest. -/
def hash (p : Personalization) (msg : ByteArray) : Digest :=
  Blake2b.ofVector (EthLib.Cryptography.Hash.Blake2b.hash256 (Blake2b.toVector p) msg)

def unpersonalized (msg : ByteArray) : Digest := hash zeroPersonalization msg

end Zcash.Primitives.Blake2b256
