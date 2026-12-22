module
import Zcash.Experimental.NU8.Acceptance.Domain
open Zcash.Experimental.NU8.Acceptance

-- A profile is selected by its parameters, not a fixture height or identity.
example (p : Zcash.Network.Historical.Profile) (a : Nat)
    (activation : p.consensus.activations.nu8 = some a)
    (enabled : Deployment.enabled p a = true) (within : Deployment.Within p 641)
    (active : a ≤ 641) : Deployment.select p 641 = .ok (.modern a) := by
  simp [Deployment.select, activation, enabled, within, active]
