module

public import Zcash.Experimental.NU8.ShieldedState.EventSpec

@[expose] public section

namespace Zcash.Experimental.NU8.ShieldedState
open Zcash.Types Zcash.Transaction.V7 Zcash.Pools

def saplingFields (spends : List Sapling.WireV5.Spend.View)
    (outputs : List Sapling.WireV5.Output.View) : List Field × List Field :=
  (spends.zipIdx.map fun (s,i) => fieldAt i s.span.start 32 s.nullifier,
   outputs.zipIdx.map fun (s,i) => fieldAt i s.span.start 32 s.cmu)

def actionFields (actions : List Orchard.WireV5.Action.View) : List Field × List Field :=
  (actions.zipIdx.map fun (s,i) => fieldAt i s.span.start 32 s.nullifier,
   actions.zipIdx.map fun (s,i) => fieldAt i s.span.start 96 s.cmx)

def oldSapling (v : Sapling.WireV5.View) : Option Bundle :=
  v.balance.map fun (balance,_) =>
    let fields := saplingFields v.spends v.outputs
    ⟨balance,v.anchor,fields.1,fields.2⟩

def oldAction (v : Orchard.WireV5.View) : Option Bundle :=
  v.tail.map fun t =>
    let fields := actionFields v.actions
    ⟨t.balance,some (t.anchor,t.anchorSpan),fields.1,fields.2⟩

def modernSapling (v : Option (Shielded.Owned Shielded.Sapling.View)) : Option Bundle :=
  v.map fun s =>
    let fields := saplingFields s.body.effects.spends s.body.effects.outputs
    ⟨s.owner.balance,s.body.auth.anchor.map (fun a => (anchorValue s.owner.authCursor.bytes a,a)),
      fields.1,fields.2⟩

def modernAction (v : Option (Shielded.Owned Shielded.Protocol.View)) : Option Bundle :=
  v.map fun s =>
    let fields := actionFields s.body.effects.actions
    ⟨s.owner.balance,some (anchorValue s.owner.authCursor.bytes s.body.auth.anchor,s.body.auth.anchor),
      fields.1,fields.2⟩

/-- Project every physical field, independently of flags and balancing value. -/
def events (r : Coins.Resolved) : Events :=
  let (s,o,i) := match r.frame.body with
    | .old (.v5 b) => (oldSapling b.sapling,oldAction b.orchard,none)
    | .old (.v6 b) => (oldSapling b.sapling,oldAction b.orchard,oldAction b.ironwood)
    | .modern v _ => (modernSapling v.shielded.sapling,modernAction v.shielded.orchard,
        modernAction v.shielded.ironwood)
  ⟨r.frame.request.ordinal,r.frame.request.source,r.frame.version,r.frame.coinbase,s,o,i⟩

end Zcash.Experimental.NU8.ShieldedState
