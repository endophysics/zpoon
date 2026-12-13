import Tests.Blake2b256Vectors
import Zcash.Primitives.Blake2b256.Proofs

namespace Tests.Blake2b256

open Zcash.Primitives

#guard (hashCases Blake2b256.hash).all Observation.passed
#guard publishedCases.all Observation.passed
#guard counterCases.all Observation.passed
#guard (stagedIdentity Blake2b256.hash transparent).toOption == some transparentDigest

-- Keep kernel reduction of a full final block independent of the hex encoder.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
example : (Blake2b256.hash personal (counting 128)).val.data.toList = fullBlock := by
  decide +kernel

example : highWord = expectedHighWord := by decide +kernel

end Tests.Blake2b256
