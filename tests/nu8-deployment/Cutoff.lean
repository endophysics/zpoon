module
import Zcash.Experimental.NU8.Acceptance.Domain
open Zcash.Experimental.NU8.Acceptance

-- The successor boundary is exclusive, including on the boundary itself.
example (p : Zcash.Network.Historical.Profile) (stop : Nat)
    (boundary : p.consensus.nu8Stop = some stop) : ¬ Deployment.Within p stop := by
  simp [Deployment.Within, boundary]
