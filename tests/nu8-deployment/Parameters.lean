module
import Zcash.Experimental.NU8.Acceptance.Domain
open Zcash.Experimental.NU8.Acceptance

-- This bound is required even if both the executable and its advertised
-- relation omit it; their mutual equivalence alone cannot establish it.
example (p : Zcash.Network.Historical.Profile) (a : Nat)
    (admissible : Deployment.Admissible p a) :
    p.consensus.pow.maxAdjustDown < UInt32.size := by
  rcases admissible.2.1 with ⟨_,_,_,_,_,_,_,bound,_⟩
  exact bound
