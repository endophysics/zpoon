module
import Zcash.Experimental.NU8.Acceptance.Domain
open Zcash.Experimental.NU8.Acceptance

example (s : State) (cut : ActivationCut s) :
    s.profile.consensus.activations.nu8 = some (s.height + 1) := cut
