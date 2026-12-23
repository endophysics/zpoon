module

public import Zcash.Primitives.Blake2b256.Spec
public import Zcash.Primitives.Blake2b256.Compression.Spec
public import EthLib.Cryptography.Proofs.Hash.Blake2b.Model

@[expose] public section

namespace Zcash.Primitives.Blake2b256.Model

abbrev blockCount := EthLib.Cryptography.Hash.Blake2b.Spec.blockCount

/-- Preserve the total interpretation, including modular counters above the RFC bound. -/
def hash (p : Personalization) (msg : ByteArray) : Digest :=
  Blake2b.ofVector (EthLib.Cryptography.Hash.Blake2b.Spec.hash256 (Blake2b.toVector p) msg)

end Zcash.Primitives.Blake2b256.Model
