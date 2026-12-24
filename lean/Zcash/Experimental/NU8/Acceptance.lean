module

public import Zcash.Experimental.NU8.Acceptance.SourceHistory
public import Zcash.Experimental.NU8.Acceptance.LocalBonsai
public import Zcash.Experimental.NU8.Acceptance.ConcreteSha

/-!
Opt-in configured NU8 acceptance. `scope` derives the only original block
request from a complete parent, generation, raw block and receipt time.
`validate` and `validateM` issue tickets; `Retained.switchM` publishes them.
`validateM_sound` proves the source transition on a represented parent.
`validateM_concreteSha_sound` fixes the block SHA channel to the shared
implementation, retaining all other provider and parent obligations.
`accept_history` and `switch_active` carry the representation from a genuine
historical path, without turning a supplied snapshot into ancestry evidence.
`scoped_complete` constructs the prescribed child on both routes from the
independent `Admitted` relation, check-time eligibility and realizing providers.
`SourceHistory.Facts.admitted` constructs the plan, answers and canonical
post-state from source obligations. `Admitted.prescription_unique` fixes the
complete child across different realizing backends. `activation_history`
lifts finite original-byte suffixes from the actual configured predecessor;
`SourceHistory.activation_and_spend` constructs the two-step case. There is
no public-network or fork-choice policy.
-/
