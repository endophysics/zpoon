module

public import Zcash.Primitives.Blake2b256.Compression.Constants
public import Zcash.Primitives.Blake2b.CompressionModel

@[expose] public section

namespace Zcash.Primitives.Blake2b256.Compression.Spec

abbrev Word := Blake2b.Spec.Word
abbrev mix := Blake2b.Spec.mix
abbrev round := Blake2b.Spec.round
abbrev rounds := Blake2b.Spec.rounds
abbrev compress := Blake2b.Spec.compress

end Zcash.Primitives.Blake2b256.Compression.Spec
