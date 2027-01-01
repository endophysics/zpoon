module

public import Zcash.Experimental.NU8.Authorization.Shielded.Plan

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Network.Historical Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V7 (Computed)

/-- The parser fixes the lengths of all three parallel source vectors.
The allocator supplies exactly one local message per site, then a binding. -/
def fill (t : Required) (ds : List Digest) (binding : Digest) : Bundle :=
  let signed := (t.localSites.zip ds).map fun (site, d) => SignedSite.mk site d
  let last : SignedSite := ⟨t.binding, binding⟩
  match t with
  | .sapling x =>
    let spends := ((x.body.effects.spends.zip x.body.auth.spendProofs).zip signed).map
      fun ((s, proof), auth) => Spend.mk s proof auth
    let outputs := (x.body.effects.outputs.zip x.body.auth.outputProofs).map
      fun (o, proof) => Output.mk o proof
    .sapling ⟨x, spends, outputs, last⟩
  | .protocol pool x =>
    let actions := (x.body.effects.actions.zip signed).map fun (a, auth) => Action.mk a auth
    .protocol ⟨pool, x, actions, last⟩

def allocate : List Required → List Digest → Option (List Bundle)
  | [], [] => some []
  | [], _ :: _ => none
  | t :: ts, ds =>
    let n := t.localSites.length
    match ds.drop n with
    | [] => none
    | binding :: rest => (allocate ts rest).map (fill t (ds.take n) binding :: ·)

def schedule (cut : Fees.Cut) : Option Computed → Except String (List Job)
  | none => .error "notV7"
  | some s =>
    if CoinbaseAllowed s.view then
      let ts := required s.view
      if ∀ t ∈ ts, t.Counts then
        match allocate ts (messages s) with
        | none => .error "inventory"
        | some bs => .ok (bs.map (job cut s))
      else .error "count"
    else .error "coinbaseShielded"

def prepare (p : Profile) (q : Coins.Request) : Except String Plan := do
  let proposal ← (Authorization.submit p q).2.mapError Coins.ResolverError.diagnostic
  let rows ← proposal.signatures.mapM (schedule q.parent.economics.cut)
  return ⟨proposal, rows⟩

end Zcash.Experimental.NU8.Authorization.Shielded
