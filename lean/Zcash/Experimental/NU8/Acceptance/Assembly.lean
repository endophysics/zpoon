module

public import Zcash.Experimental.NU8.Acceptance.Domain
public import Zcash.Experimental.NU8.Acceptance.Effects
public import Zcash.Experimental.NU8.Acceptance.Header
public import Zcash.Experimental.NU8.Acceptance.History
public import Zcash.Experimental.NU8.Economics.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Types Zcash.Primitives Zcash.Header.Historical Zcash.Experimental.NU8.ShieldedState
open Zcash.Validation.Historical (TreeState NotePoolState HeaderRecord)

/-- Independent, extensional law for the whole live set. Created-and-spent
outputs are *not* inherited; neither PQ scripts nor creator ordinals are
silently reinterpreted as legacy outpoints. -/
def Live (before : State) (rows : List Coins.Resolved) (after : State) : Prop :=
  ∀ k c, (k,c) ∈ after.entries ↔ k ∉ Coins.consumed rows ∧
    ((k,c) ∈ before.entries ∨ ∃ made, Coins.Born (before.height + 1) rows k made ∧ retainCoin made = c)


abbrev TreesAt := Triple TreeState
abbrev MMR := Zcash.Commitments.Historical.History

def State.pools (s : State) : Triple NotePoolState := ⟨s.sapling,s.orchard,s.ironwood⟩

/-- A value computation, not a way to publish. The private issuing route
checks the economic projection even for physically unchanged pools. -/
def child (q : Scope) (b : Block.Result) (header : HeaderRecord) (pool : ShieldedState.Candidate)
    (x : Economics.Checked) (mmr : MMR) : State :=
  let height := q.before.height + 1
  { profile := q.before.profile, height, tip := b.headerId, chainWork := q.before.chainWork + header.work,
    headers := retainHeaders q.before.headers header,
    entries := retainedEntries pool.prepared.proposal.inventory, sprout := q.before.sprout,
    sapling := pool.pools.sapling, orchard := pool.pools.orchard, ironwood := pool.pools.ironwood,
    history := some mmr, transparentValueBalance := x.balances.physical.transparent,
    deferredValueBalance := x.balances.deferred, fdldf := x.balances.fdldf,
    nsmValueBalance := x.reserve, «prefix» := q.before.prefix.insert height ⟨height,b.headerId,b.fingerprint⟩ }


end Zcash.Experimental.NU8.Acceptance
