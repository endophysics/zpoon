module

public import Zcash.Pools.Orchard.Recovery.Exec

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery

/-- The SDK success transcript cannot turn absence into authenticated failure.
Only instantiate the next request after checking this exact reply. -/
def Plan.replay : Plan α → List Call → Except Error α
  | .done a, [] => .ok a
  | .failed e, _ => .error e
  | .request op next, c :: cs =>
      if op.Valid ∧ c.role = op.role ∧ c.input = op.input ∧ c.output.size = op.width then
        (next c.output).replay cs
      else .error .transcript
  | _, _ => .error .transcript

def check (input : Input) (calls : List Call) : Except Error Note :=
  (plan input).replay calls

end Zcash.Pools.Orchard.Recovery
