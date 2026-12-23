module

public import Zcash.Primitives.Blake2b512.Exec
public import Zcash.Primitives.Blake2b512.Model
public import EthLib.Cryptography.Proofs.Hash.Blake2b.Digest

@[expose] public section

namespace Zcash.Primitives.Blake2b512

theorem hash_eq_model (p : Personalization) (msg : ByteArray) : hash p msg = Model.hash p msg :=
  congrArg Blake2b.ofVector (EthLib.Cryptography.Hash.Blake2b.hash512_eq_spec (Blake2b.toVector p) msg)

end Zcash.Primitives.Blake2b512
