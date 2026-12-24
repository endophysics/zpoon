module

public import Zcash.Primitives.Blake2b256.Compression.Constants
public import Zcash.Primitives.Blake2b.Compression

@[expose] public section

namespace Zcash.Primitives.Blake2b256.Compression

abbrev rotr := Blake2b.rotr
abbrev mix := Blake2b.mix
abbrev round := Blake2b.round
abbrev roundsFrom := Blake2b.roundsFrom
abbrev compress := Blake2b.compress

end Zcash.Primitives.Blake2b256.Compression
