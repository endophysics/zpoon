module

public import Zcash.Experimental.NU8.Coins.EconomicsSpec
public import Zcash.Experimental.NU8.Zip219.RuleSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Economics
open Zcash.Network.Historical Zcash.Validation.Historical Zcash.Upgrades.Historical
open Zcash.Accounting.Historical

structure Plan where
  revision : String
  decision : String
  cut : Fees.Cut
  scheduled : Int
  additional : Int
  deferred : Int
  fdldf : Int
  required : List CoinbaseOutputObligation
  deriving DecidableEq

def Plan.subsidy (p : Plan) := p.scheduled + p.additional

def Plan.funding (p : Plan) : Fees.Funding :=
  ⟨p.cut,p.subsidy,deposits p.deferred p.fdldf⟩

/-- The selected funding meaning is a function only of the deployment and
parent cut. No current claim or resolver output selects a recipient. -/
def obligations (co : Consensus) (cut : Fees.Cut) (reserve : Int) : Plan :=
  let h := cut.height
  let total := sourceTotalBlockSubsidy co h reserve
  ⟨revision,decision,cut,sourceBlockSubsidy co h,sourceAdditionalBlockSubsidy co h reserve,
    sourceDeferredContribution co h total,sourceFuture co h total,sourcePayments co h total⟩

/-- Source domain at an already coherent parent. The zero-credit test
checks the parent debit; actual credits belong to ordered settlement. -/
def FundingSchedule (p : Profile) (b : Fees.Parent) (plan : Plan) : Prop :=
  let co := p.consensus
  let h := b.cut.height
  Zip219.Context p b.cut.candidate true ∧
  (co.activations.nu8 = some h → b.balances.fdldf = 0) ∧
  sourceScheduledLockboxDisbursements co h = [] ∧
  (∃ basis, Fees.ReserveSource co h b.reserve 0 0 basis) ∧
  plan = obligations co b.cut b.reserve

/-- Read the physical vector, not the spendable index. A PQ key commitment
is not an encoding of a transparent script or a shielded recipient. -/
def eligible (row : Coins.Resolved) : List Output :=
  row.frame.outputs.filterMap fun
    | .legacy o => some ⟨o.value,o.scriptPubKey⟩
    | .pq _ => none

def Payouts (required : List CoinbaseOutputObligation) (rows : List Coins.Resolved) : Prop :=
  ∃ cb tail, rows = cb :: tail ∧
    SourceConsumeCoinbaseOutputs SourceTransparentCoinbaseOutputMatch (eligible cb) required []

/-- Ordered monetary assessment. Recovery and full block authentication
are separate refinements of the very same original occurrences. -/
def Settlement (profile : Profile) (parent : Fees.Parent) (plan : Plan)
    (rows : List Coins.Resolved) (out : Coins.EconomicProposal) : Prop :=
  FundingSchedule profile parent plan ∧ Coins.Assessed profile parent plan.funding rows out ∧
    Payouts plan.required rows

end Zcash.Experimental.NU8.Economics
