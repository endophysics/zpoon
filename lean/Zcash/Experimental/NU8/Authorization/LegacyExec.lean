module

public import Zcash.Experimental.NU8.Authorization.Legacy
public import Zcash.Experimental.NU8.Authorization.Scope
public import Zcash.Pools.Transparent.Script.VM.Exec
public import Zcash.Pools.Transparent.Script.VM.Replay

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Legacy
open Zcash.Network.Historical Zcash.Pools.Transparent.Script

def program (input : Job) := VM.execute input.context input.unlock input.lock

/-- Replay consumes one event at each suspension. Width alone is insufficient:
each verification must have used this input's actual concrete message. -/
def replay (record : Record) : Except VM.Mismatch (Except VM.Failure Unit) :=
  if record.events.all (fun e => match e with
      | .verify _ d _ => decide (d = record.input.message.val)
      | _ => true) then
    VM.replay (program record.input) record.events
  else .error .foreign

def accepted (records : List Record) : Bool :=
  records.all fun r => match replay r with
    | .ok (.ok _) => true
    | _ => false

structure Coverage where
  proposal : Coins.Proposal
  legacy : List Record

/-- Only use with a locally prepared proposal. `check` is the external
transcript boundary; the native runner uses this same finalizer. -/
def finish (p : Profile) (q : Coins.Request) (out : Coins.Proposal) (t : Transcript) :
    Except String Coverage :=
  if t.scope = binding p q ∧ t.records.map Record.input = jobs out then
    if accepted t.records then .ok ⟨out, t.records⟩ else .error "execution"
  else .error "association"

/-- No partial output, continuation or mutable cache escapes a failed call.
A truthful primitive interpretation is a separate premise, not checked by echo. -/
def check (p : Profile) (q : Coins.Request) (t : Transcript) : Coins.Parent × Except String Coverage :=
  (q.parent, (Authorization.submit p q).2.bind fun out => finish p q out t)

end Zcash.Experimental.NU8.Authorization.Legacy
