import Zcash.Header.Historical.Exec
import Zcash.Header.Historical.Spec

namespace Zcash.Header.Historical

open Zcash.Network.Historical
open Zcash.Validation.Historical (HeaderRecord)

/-- Relate the actual retarget operation at the selected spacing to the
independent source arithmetic and ordering. -/
theorem expectedBits_matches_source (consensus : Consensus) (parentHeight : Nat)
    (headers : Array HeaderRecord) (candidateTime : Nat) :
    expectedBits consensus.pow (spacingAt consensus.pow (activeAt consensus.activations.blossom (parentHeight + 1)))
      parentHeight headers candidateTime = sourceExpectedBits consensus parentHeight headers candidateTime := rfl

end Zcash.Header.Historical
