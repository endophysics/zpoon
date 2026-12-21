module

public import Zcash.Experimental.NU8.Acceptance.Ancestry

/-!
Opt-in configured NU8 acceptance. `scope` derives the only original block
request from a complete parent, generation, raw block and receipt time.
`validate` and `validateM` issue tickets; `Retained.switchM` publishes them.
`validateM_sound` proves the source transition on a represented parent;
`accept_history` and `switch_active` carry that representation from a genuine
historical path, without turning a supplied snapshot into ancestry evidence.
The configured profile, explicit activation override and exclusive successor
cut are research inputs. There is no public-network or fork-choice policy.
-/
