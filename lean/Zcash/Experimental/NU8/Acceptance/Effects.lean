module

public import Zcash.Experimental.NU8.Acceptance.Contract
public import Zcash.Experimental.NU8.ShieldedState.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Primitives Zcash.Experimental.NU8.ShieldedState


def treeFailure : Trees.Error → Failure
  | .sapling .resourceLimit | .modern .resourceLimit => .quota {resource := .checkerBudget}
  | e@(.sapling .capacity) | e@(.modern (.capacity _)) => .rejected (.tree e)
  | e@(.sapling (.commitmentEncoding ..)) | e@(.modern (.commitmentEncoding ..)) => .rejected (.tree e)
  | e => .provider (reprStr e)

/-- Only the post-resolution half of the state adapter. No second parse,
manifest, resolver, caller-supplied prior-output list or economic proposal. -/
def effects (s : State) (p : Policy.Prepared) : Except Failure Prepared := do
  if !(s.sapling.active && s.orchard.active && s.ironwood.active) then
    throw (.unsupported "inactive retained pool")
  let rows := p.proposal.rows.map events
  if let some row := rows.find? (fun row => !decide (OrchardRule row)) then
    throw (.rejected (.orchardRestriction row.ordinal))
  let fresh ← (Inventory.check s.asState rows).mapError (.rejected ∘ .inventory)
  let inputs ← (Trees.prepare s.asState rows).mapError treeFailure
  return ⟨p.block,p.request,p.proposal,rows,fresh,inputs⟩

def stateRequest (q : Scope) (f : Fees.Scope) (p : Policy.Prepared) : ShieldedState.Request :=
  ⟨q.input,p.flight.context.block,q.before.parent,f⟩


end Zcash.Experimental.NU8.Acceptance
