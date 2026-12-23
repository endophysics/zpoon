module

public import Zcash.Primitives.Blake2b256.Compression.Constants

@[expose] public section

namespace Zcash.Primitives.Blake2b256.Compression

abbrev rotr := EthLib.Cryptography.Hash.Blake2b.rotr
abbrev mix := EthLib.Cryptography.Hash.Blake2b.mix
abbrev round := EthLib.Cryptography.Hash.Blake2b.round
abbrev roundsFrom := EthLib.Cryptography.Hash.Blake2b.roundsFrom
abbrev compress := EthLib.Cryptography.Hash.Blake2b.compress

end Zcash.Primitives.Blake2b256.Compression
