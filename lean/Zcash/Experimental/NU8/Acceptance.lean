module

public import Zcash.Experimental.NU8.Acceptance.Progress

/-!
Opt-in configured NU8 acceptance. `scope` derives the only original block
request from a complete parent, generation, raw block and receipt time.
`validate` and `validateM` issue tickets; `Retained.switchM` publishes them.
`validateM_sound` proves the source transition on a represented parent;
`accept_history` and `switch_active` carry that representation from a genuine
historical path, without turning a supplied snapshot into ancestry evidence.
`scoped_complete` constructs the prescribed child on both routes from the
independent `Admitted` relation, check-time eligibility and realizing providers.
`activation_history` lifts finite original-byte suffixes from the actual
configured predecessor. There is no public-network or fork-choice policy.
-/
