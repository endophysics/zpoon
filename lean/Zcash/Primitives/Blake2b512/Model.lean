module

public import Zcash.Primitives.Blake2b512.Spec
public import Zcash.Primitives.Blake2b.Model

@[expose] public section

namespace Zcash.Primitives.Blake2b512.Model

def hash (p : Personalization) (msg : ByteArray) : Digest :=
  Blake2b.ofVector (Blake2b.Spec.hash512 (Blake2b.toVector p) msg)

end Zcash.Primitives.Blake2b512.Model
