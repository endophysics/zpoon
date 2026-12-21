module
import Zcash.Experimental.NU8.Acceptance.Assembly
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance

-- The complete typed inventory, including PQ payloads, and the future
-- lockbox are installed from the computed result rather than the parent.
example (q : Scope) (b : Block.Result) (header : Zcash.Validation.Historical.HeaderRecord)
    (pool : ShieldedState.Candidate) (x : Economics.Checked) (mmr : MMR) :
    (child q b header pool x mmr).entries = retainedEntries pool.prepared.proposal.inventory := rfl

example (q : Scope) (b : Block.Result) (header : Zcash.Validation.Historical.HeaderRecord)
    (pool : ShieldedState.Candidate) (x : Economics.Checked) (mmr : MMR) :
    (child q b header pool x mmr).fdldf = x.balances.fdldf := rfl
