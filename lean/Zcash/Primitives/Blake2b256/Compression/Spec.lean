module

public import Zcash.Primitives.Blake2b256.Compression.Constants
public import EthLib.Cryptography.Proofs.Hash.Blake2b.Compression

@[expose] public section

namespace Zcash.Primitives.Blake2b256.Compression.Spec

abbrev Word := EthLib.Cryptography.Hash.Blake2b.Spec.Word
abbrev mix := EthLib.Cryptography.Hash.Blake2b.Spec.mix
abbrev round := EthLib.Cryptography.Hash.Blake2b.Spec.round
abbrev rounds := EthLib.Cryptography.Hash.Blake2b.Spec.rounds
abbrev compress := EthLib.Cryptography.Hash.Blake2b.Spec.compress

end Zcash.Primitives.Blake2b256.Compression.Spec
