module

public import Zcash.Primitives.Blake2b512.Spec
public import EthLib.Cryptography.Proofs.Hash.Blake2b.Model

@[expose] public section

namespace Zcash.Primitives.Blake2b512.Model

def hash (p : Personalization) (msg : ByteArray) : Digest :=
  Blake2b.ofVector (EthLib.Cryptography.Hash.Blake2b.Spec.hash512 (Blake2b.toVector p) msg)

end Zcash.Primitives.Blake2b512.Model
