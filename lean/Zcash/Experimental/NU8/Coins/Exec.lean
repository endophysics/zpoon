module

public import Zcash.Experimental.NU8.Coins.InventoryExec
public import Zcash.Experimental.NU8.Coins.FrameExec
public import Zcash.Experimental.NU8.Coins.SigningExec
public import Zcash.Experimental.NU8.Coins.EconomicsExec

@[expose] public section

namespace Zcash.Experimental.NU8.Coins
open Zcash.Network.Historical

structure Proposal where
  inventory : Table
  rows : List Resolved
  signatures : List (Option Zcash.Transaction.Digest.V7.Computed)
  economics : EconomicProposal

/-- The selected profile governs deployment and maturity. The epoch is an
independent input checked against every original transaction's branch word. -/
def analyze (p : Profile) (q : Request) : Except ResolverError Proposal := do
  let base := q.parent.economics
  let funding ← (Fees.selectFunding p base.cut q.funding).mapError .funding
  Fees.enforce (0 < q.parameters.epoch ∧ q.parameters.epoch < UInt32.size) .epoch
  let t ← load p.consensus base.cut q.parent.entries
  let (rows, inventory) ← walk p.consensus base.cut.height (readFrame q.parameters)
    (retainedIds q.parent) 0 ∅ t q.transactions
  let signatures ← rows.mapM (sign q.parameters)
  let economics ← assess p base funding rows
  return ⟨inventory,rows,signatures,economics⟩

/-- No installation or reuse of speculative state. Both consumers use the
same ordered resolutions; the only reusable state is the original parent. -/
def submit (p : Profile) (q : Request) : Parent × Except ResolverError Proposal :=
  (q.parent, analyze p q)

end Zcash.Experimental.NU8.Coins
