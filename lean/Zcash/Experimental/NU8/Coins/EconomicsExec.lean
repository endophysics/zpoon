module

public import Zcash.Experimental.NU8.Coins.EconomicsSpec
public import Zcash.Experimental.NU8.Coins.Failure

@[expose] public section

namespace Zcash.Experimental.NU8.Coins
open Zcash.Network.Historical Zcash.Encoding.Fields Zcash.Transaction.V7
open Zcash.Accounting.PoolEffects Zcash.Validation.Historical

/-- The legacy adapter takes values and scripts directly from the resolved vector.
The inventory relation, not a forged creation height, establishes their origins. -/
def previous (cs : List Coin) : List Fees.Previous := cs.filterMap fun c =>
  match c.payload with
  | .legacy o => some ⟨c.point.hash.toWireBytes, c.point.index.toNat, o.value, o.scriptPubKey, c.created⟩
  | .pq _ => none

def legacyAmounts (co : Consensus) (b : Fees.LegacyBody) (ps : List Fees.Previous) :
    Except EconomicRule Fees.Legacy := do
  if b.coinbase then
    Fees.enforce (ps = [] ∧ b.noCoinbaseSpends = true) .legacyPrevious
    match Fees.legacyCoinbaseValue co b, Fees.legacyValueOut co b, Fees.legacyShieldedIn co b with
    | some _, some _, some _ => return ⟨b.version, true, 0, b.flows ps⟩
    | _, _, _ => .error .legacyAmounts
  else
    match sourceSumMoney co (ps.map Fees.Previous.value), Fees.legacyShieldedIn co b,
        Fees.legacyValueOut co b with
    | some ti, some si, some vo =>
      match sourceCheckedAdd co ti si with
      | some vi =>
        if vo ≤ vi ∧ 0 ≤ vi - vo ∧ vi - vo ≤ co.subsidy.maxMoney then
          return ⟨b.version, false, vi - vo, b.flows ps⟩
        else .error .legacyAmounts
      | none => .error .legacyAmounts
    | _, _, _ => .error .legacyAmounts

def legacyResolved (co : Consensus) (b : Fees.LegacyBody) (cs : List Coin) :
    Except EconomicRule Fees.Legacy := do
  let ps := previous cs
  Fees.enforce (ps.length = cs.length) .legacyPrevious
  legacyAmounts co b ps

def modernFlows (r : Resolved) (p : Shielded.Projection) : Contributions :=
  { Fees.flows7 p with transparent := r.flow }

def economicDetail (co : Consensus) (r : Resolved) : Except EconomicRule Fees.Detail :=
  match r.frame.body with
    | .old b => do
      let l ← legacyResolved co b r.spent
      Fees.enforce (Zip219.Permitted true (legacyFacts b)) .zip219
      pure (Fees.Detail.old l)
    | .modern v _ => do
      let e := v.envelope
      Fees.enforce (Fees.Registry7 e) .registry
      Fees.enforce (Fees.checkFee7 co.subsidy.maxMoney e) .fee
      Fees.enforce (Fees.checkRemoval7 co.subsidy.maxMoney e) .removal
      Fees.enforce (Fees.Balance7 e) .balance
      Fees.enforce (Fees.Linked7 e v.shielded) .shielded
      Fees.enforce (Zip219.Permitted true (Fees.saplingFacts v.shielded)) .zip219
      Fees.enforce (Fees.BundleRange7 co.subsidy.maxMoney v.shielded) .bundleRange
      Fees.enforce (Direction v ∧ Fees.BundleDirection7 v.shielded.orchard ∧
        Fees.BundleDirection7 v.shielded.ironwood) .direction
      Fees.enforce (Fees.delta e 0 = r.flow.release - r.flow.deposit) .delta
      match v.coinbase with
      | none => pure ()
      | some b => Fees.enforce (Coinbase.Shape co.subsidy.maxMoney b) .coinbasePayload
      pure (Fees.Detail.modern e v.shielded v.coinbase)

def economicRow (co : Consensus) (r : Resolved) : Except ResolverError EconomicRow := do
  let d ← (economicDetail co r).mapError fun cause => .rule (.economics r.frame.request.ordinal cause)
  let flows := match r.frame.body with
    | .old _ => d.flows
    | .modern v _ => modernFlows r v.shielded
  return ⟨r,d,flows⟩

def EconomicRow.physical (r : EconomicRow) : Deltas := r.flows.deltas

def settleCandidate (co : Consensus) (before : Fees.Balances) (funding : Fees.Funding)
    (rows : List EconomicRow) : Except ResolverError Fees.Balances :=
  match Fees.settleBy co before funding EconomicRow.physical rows with
  | some after => .ok after
  | none =>
    -- The supplied opening range is the first settlement guard. Recheck
    -- only on failure, so an invalid cut cannot masquerade as a pool rule.
    if Fees.issuedOk co before then .error (.rule .pools) else .error .parent

def assess (p : Profile) (base : Fees.Parent) (f : Fees.Funding)
    (rs : List Resolved) : Except ResolverError EconomicProposal := do
  let rows ← rs.mapM (economicRow p.consensus)
  match rows with
  | [] => .error (.rule .empty)
  | first :: ordinary => do
    let fees := (ordinary.map EconomicRow.paid).sum
    let removals := (rows.map EconomicRow.voluntary).sum
    let change ← Fees.need (.rule .reserve) (Fees.reserve p.consensus base.cut.height base.reserve fees removals)
    Fees.enforce (f.subsidy = change.subsidy) .fundingSubsidy
    (Fees.entitlement p.consensus base.cut.height base.reserve fees f change first.detail).mapError
      fun cause => .rule (.coinbase first.resolved.frame.request.ordinal cause)
    let after ← settleCandidate p.consensus base.balances f rows
    return ⟨base,f,rows,change,after⟩

end Zcash.Experimental.NU8.Coins
