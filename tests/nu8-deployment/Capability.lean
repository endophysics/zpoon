module
import Zcash.Experimental.NU8.Acceptance.Domain
open Zcash.Experimental.NU8.Acceptance

-- An unavailable implementation capability does not invalidate a block.
example (p : Zcash.Network.Historical.Profile) (a h : Nat)
    (activation : p.consensus.activations.nu8 = some a)
    (disabled : Deployment.enabled p a = false) :
    Deployment.select p h = .error (.unsupported (Deployment.exclusion p a)) := by
  simp [Deployment.select, activation, disabled]
