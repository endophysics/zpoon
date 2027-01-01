module

public import Zcash.Experimental.NU8.Fees.BatchSpec
public import Zcash.Experimental.NU8.Fees.LegacyExec
public import Zcash.Experimental.NU8.Fees.ModernExec
public import Zcash.Experimental.NU8.Fees.ReserveExec
public import Zcash.Experimental.NU8.Zip219.BatchExec
public import Zcash.Transaction.V7.Coinbase.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Fees
open Zcash.Network.Historical Zcash.Encoding.Fields Zcash.Transaction.V7
open Zcash.Accounting.PoolEffects Zcash.Validation.Historical Zcash.Upgrades.Historical

def enforce (condition : Prop) [Decidable condition] (reason : ε) : Except ε Unit :=
  if condition then .ok () else .error reason

def need (reason : ε) : Option α → Except ε α
  | some a => .ok a
  | none => .error reason

def economic (m : Int) (v : Envelope.View) : Except String (Option Coinbase.View) :=
  match (v.join 1).effect with
  | none => .ok none
  | some (_, l) => do
    let b ← need "coinbasePayload" (Coinbase.decode m (Envelope.payloadCursor v l))
    return some b

def modernAt (c : Cursor) : Bool := (readLE 4 c).toOption.any (·.1 == 0x80000007)

def readDetail (co : Consensus) (h : Nat) (x : Input) : Except String Detail := do
  if modernAt x.source then
    let v ← declare7 co.subsidy.maxMoney x.source
    enforce x.previous.isEmpty "previous"
    let p ← bind7 co.subsidy.maxMoney x.source v
    let b ← economic co.subsidy.maxMoney v
    return .modern v p b
  else
    let l ← legacy co h x.source x.previous
    let _ ← need "zip219" (Zip219.inspectOne true x.source x.ordinal).accepted
    return .old l

def inspect (co : Consensus) (h i : Nat) (x : Input) : Except String Row := do
  enforce (x.ordinal = i) "ordinal"
  let d ← readDetail co h x
  enforce (d.coinbase = decide (i = 0)) "shape"
  return ⟨x,d⟩

def readRows (co : Consensus) (h i : Nat) (xs : List Input) : Except String (List Row) :=
  (xs.zipIdx i).mapM fun (x,j) => inspect co h j x

def prepare (co : Consensus) (h : Nat) (xs : List Input) : Except String Trace := do
  let rows ← readRows co h 0 xs
  match rows with
  | [] => .error "shape"
  | first :: ordinary => .ok ⟨first,ordinary⟩

/-- The historical owner checks deferred debits and the exact claim. Add
FDLDF as an output, not as a fee or a second credit to the deferred pool. -/
def oldClaim (co : Consensus) (h : Nat) (parent fees value : Int) (f : Funding) (r : Reserve) : Bool :=
  let rules := rewardsAt co h
  let n := Economics.future co h r.subsidy
  rules.exactCoinbase && (scheduledLockboxDisbursements co h).isEmpty &&
    match checkedCoinbaseClaimAndDelta rules co h (value + n) fees parent with
    | none => false
    | some reward =>
      let d := reward.deferredNetChange
      reward.claim && signedMoneyRange co value && moneyRange co d && moneyRange co n &&
        d + n ≤ r.subsidy && decide (f.deposits = Economics.deposits d n)

inductive CoinbaseRule where
  | legacyClaim | payload | height | subsidy | deposits | collection | delta | claimRange
  deriving DecidableEq, Repr

def CoinbaseRule.diagnostic : CoinbaseRule → String
  | .legacyClaim => "legacyClaim"
  | .payload => "coinbasePayload"
  | .height | .subsidy | .deposits => "funding"
  | .collection => "collection"
  | .delta => "coinbaseDelta"
  | .claimRange => "claimRange"

def entitlement (co : Consensus) (h : Nat) (parent fees : Int) (f : Funding) (r : Reserve) :
    Detail → Except CoinbaseRule Unit
  | .old l => enforce (oldClaim co h parent fees l.flows.deltas.total f r) .legacyClaim
  | .modern _ _ none => .error .payload
  | .modern v _ (some b) => do
    enforce (b.height = h) .height
    enforce (b.subsidy = r.subsidy) .subsidy
    enforce (b.deposits = f.deposits) .deposits
    enforce (delta v 5 = fees) .collection
    enforce (delta v 1 = r.subsidy - f.total - r.base.feeContribution) .delta
    enforce (moneyRange co (r.subsidy + r.base.minerFees)) .claimRange

def poolsOk (co : Consensus) (b : Deltas) :=
  moneyRange co b.transparent && moneyRange co b.sprout && moneyRange co b.sapling &&
    moneyRange co b.orchard && moneyRange co b.ironwood

def issuedOk (co : Consensus) (b : Balances) :=
  poolsOk co b.physical && moneyRange co b.deferred && moneyRange co b.fdldf && moneyRange co b.issued

/-- Check each completed transaction, accumulating changes in chain signs. -/
def blockDeltas (co : Consensus) (change : α → Deltas) : Deltas → List α → Option Deltas
  | d, [] => some d
  | d, x :: xs =>
    let n := d.add (change x)
    if signedPoolAmounts co n.transparent n.sprout n.sapling n.orchard n.ironwood then
      blockDeltas co change n xs
    else none

def poolLoop (co : Consensus) (change : α → Deltas) (before : Deltas) (rs : List α) : Option Deltas :=
  (blockDeltas co change Deltas.zero rs).map before.add

def settleBy (co : Consensus) (b : Balances) (f : Funding) (change : α → Deltas)
    (rs : List α) : Option Balances := do
  if !issuedOk co b then none else
    let physical ← poolLoop co change b.physical rs
    let d := credit f.deposits 0
    let other := credit f.deposits 1
    let out : Balances := ⟨physical,b.deferred+d,b.fdldf+other⟩
    if f.total = d + other ∧ issuedOk co out then some out else none

def settle (co : Consensus) (b : Balances) (f : Funding) (rs : List Row) : Option Balances :=
  settleBy co b f (fun r => r.detail.physical) rs

inductive FundingError where
  | invalidDeployment | unresolvedCandidate | inactive | context
  deriving DecidableEq, Repr

def FundingError.diagnostic : FundingError → String
  | .invalidDeployment => "invalidDeployment"
  | .unresolvedCandidate => "unresolvedCandidate"
  | .inactive => "inactive"
  | .context => "context"

def selectFunding (p : Profile) (k : Cut) (scope : Scope) : Except FundingError Funding :=
  match Zip219.resolve p k.candidate with
  | .error .invalidDeployment => .error .invalidDeployment
  | .error .unresolvedCandidate => .error .unresolvedCandidate
  | .ok false => .error .inactive
  | .ok true => match scope with
    | .unresolved => .error .context
    | .feesAndFields f => if Selected p k ∧ f.cut = k then .ok f else .error .context

def analyze (p : Profile) (base : Parent) (scope : Scope) (xs : List Input) : Except String Proposal := do
  let f ← (selectFunding p base.cut scope).mapError FundingError.diagnostic
  let t ← prepare p.consensus base.cut.height xs
  let r ← need "reserve" (reserve p.consensus base.cut.height base.reserve t.fees t.removals)
  enforce (f.subsidy = r.subsidy) "funding"
  (entitlement p.consensus base.cut.height base.reserve t.fees f r t.first.detail).mapError CoinbaseRule.diagnostic
  let after ← need "pools" (settle p.consensus base.balances f t.rows)
  return ⟨base,f,t,r,after⟩

/-- No install operation and no input slot for replaying a previously computed proposal. -/
def submit (p : Profile) (base : Parent) (scope : Scope) (xs : List Input) :=
  (base, analyze p base scope xs)

end Zcash.Experimental.NU8.Fees
