module

public import Zcash.Experimental.NU8.Coins.Types
public import Zcash.Experimental.NU8.Fees.BatchSpec
public import Zcash.Experimental.NU8.Zip219.LegacySpec

@[expose] public section

namespace Zcash.Experimental.NU8.Coins
open Zcash.Network.Historical Zcash.Encoding.Fields Zcash.Transaction.V7
open Zcash.Accounting.PoolEffects Zcash.Validation.Historical

structure EconomicRow where
  resolved : Resolved
  detail : Fees.Detail
  flows : Contributions

def EconomicRow.paid (r : EconomicRow) : Int := r.detail.paid
def EconomicRow.voluntary (r : EconomicRow) : Int := r.detail.voluntary
def EconomicRow.gross (pick : Flow → Int) (r : EconomicRow) : Int := Deltas.total (r.flows.map pick)

structure EconomicProposal where
  parent : Fees.Parent
  funding : Fees.Funding
  rows : List EconomicRow
  change : Fees.Reserve
  after : Fees.Balances

def EconomicProposal.fees (q : EconomicProposal) : Int := ((q.rows.drop 1).map EconomicRow.paid).sum
def EconomicProposal.removals (q : EconomicProposal) : Int := (q.rows.map EconomicRow.voluntary).sum

/-- The selected source's transparent and shielded directions are counted by
physical entries, including zero-value entries. -/
def Direction (v : Zcash.Transaction.Digest.V7.Joined) : Prop :=
  let p := v.shielded
  (Fees.isCB7 v.envelope = true ∨ 0 < (modernInputs v).length ∨
    0 < p.sapling.elim 0 (fun s => s.body.effects.spends.length) ∨
    Fees.enabled Shielded.Protocol.enableSpends p.orchard = true ∨
    Fees.enabled Shielded.Protocol.enableSpends p.ironwood = true) ∧
  (0 < (modernOutputs v).length ∨
    0 < p.sapling.elim 0 (fun s => s.body.effects.outputs.length) ∨
    Fees.enabled Shielded.Protocol.enableOutputs p.orchard = true ∨
    Fees.enabled Shielded.Protocol.enableOutputs p.ironwood = true ∨ Fees.delta v.envelope 6 < 0) ∧
  (0 < Fees.ownedBalance p.sapling → 0 < p.sapling.elim 0 (fun s => s.body.effects.spends.length)) ∧
  (Fees.ownedBalance p.sapling < 0 → 0 < p.sapling.elim 0 (fun s => s.body.effects.outputs.length)) ∧
  (0 < Fees.ownedBalance p.orchard → Fees.enabled Shielded.Protocol.enableSpends p.orchard = true) ∧
  (Fees.ownedBalance p.orchard < 0 → Fees.enabled Shielded.Protocol.enableOutputs p.orchard = true) ∧
  (0 < Fees.ownedBalance p.ironwood → Fees.enabled Shielded.Protocol.enableSpends p.ironwood = true) ∧
  (Fees.ownedBalance p.ironwood < 0 → Fees.enabled Shielded.Protocol.enableOutputs p.ironwood = true) ∧
  (Fees.isCB7 v.envelope = true →
    p.sapling.elim 0 (fun s => s.body.effects.spends.length) = 0 ∧
      Fees.noSpends p.orchard ∧ Fees.noSpends p.ironwood)
instance (v) : Decidable (Direction v) := by unfold Direction; infer_instance
instance (x) : Decidable (Fees.BundleDirection7 x) := by
  unfold Fees.BundleDirection7
  infer_instance

def legacyFacts : Fees.LegacyBody → Zip219.Facts
  | .v5 b => ⟨5,b.branchId.toNat,!(b.sapling.spends.isEmpty && b.sapling.outputs.isEmpty),
      b.sapling.balance.map Prod.fst,b.sapling.spends.length,b.sapling.outputs.length,
      Zip219.legacyCoinbase b.inputs,some b.inputs.length⟩
  | .v6 b => ⟨6,b.branchId.toNat,!(b.sapling.spends.isEmpty && b.sapling.outputs.isEmpty),
      b.sapling.balance.map Prod.fst,b.sapling.spends.length,b.sapling.outputs.length,
      Zip219.legacyCoinbase b.inputs,some b.inputs.length⟩

/-- Legacy previous-output material is a projection of exactly these coins. -/
def PreviousCoins : List Coin → List Fees.Previous → Prop
  | [], [] => True
  | c :: cs, p :: ps =>
    (∃ o, c.payload = .legacy o ∧ p.txid = c.point.hash.toWireBytes ∧
      p.index = c.point.index.toNat ∧ p.value = o.value ∧ p.script = o.scriptPubKey ∧
      p.created = c.created) ∧ PreviousCoins cs ps
  | _, _ => False

/-- Selected ZIP 248 rules on the original V7 projection and its resolved
transparent values. Individual transparent values and origins are constrained
by the inventory; these rules add no cut on exact aggregate turnover. -/
abbrev ModernRules (co : Consensus) (r : Resolved) (v : Zcash.Transaction.Digest.V7.Joined) : Prop :=
  Fees.Registry7 v.envelope ∧ Fees.Fee7 co.subsidy.maxMoney v.envelope ∧
  Fees.Removal7 co.subsidy.maxMoney v.envelope ∧ Fees.Balance7 v.envelope ∧
  Fees.Linked7 v.envelope v.shielded ∧ Zip219.Permitted true (Fees.saplingFacts v.shielded) ∧
  Fees.BundleRange7 co.subsidy.maxMoney v.shielded ∧ Direction v ∧
  Fees.BundleDirection7 v.shielded.orchard ∧ Fees.BundleDirection7 v.shielded.ironwood ∧
  Fees.delta v.envelope 0 = r.flow.release - r.flow.deposit ∧
  (∀ b ∈ v.coinbase, Coinbase.Shape co.subsidy.maxMoney b)

/-- A source row constructs its accounting readback from the original occurrence;
there is no independently supplied detail, flow, or acceptance verdict. -/
inductive RowSource (co : Consensus) (r : Resolved) : EconomicRow → Prop where
  | old {b ps fee} : r.frame.body = .old b → PreviousCoins r.spent ps →
      Fees.LegacyAmounts co b ps fee → Zip219.Permitted true (legacyFacts b) →
      RowSource co r ⟨r, .old ⟨b.version, b.coinbase, fee, b.flows ps⟩, b.flows ps⟩
  | modern {v roots} : r.frame.body = .modern v roots → ModernRules co r v →
      RowSource co r ⟨r, .modern v.envelope v.shielded v.coinbase,
        { Fees.flows7 v.shielded with transparent := r.flow }⟩

inductive SourceRows (co : Consensus) : List Resolved → List EconomicRow → Prop where
  | nil : SourceRows co [] []
  | cons {r rs x xs} : RowSource co r x → SourceRows co rs xs → SourceRows co (r :: rs) (x :: xs)

/-- Readback omits ancestry: the ordered inventory relation supplies it. -/
def EconomicReadback (co : Consensus) (r : Resolved) (d : Fees.Detail)
    (flows : Contributions) : Prop :=
  match r.frame.body, d with
  | .old b, .old l =>
    ∃ ps, PreviousCoins r.spent ps ∧ Fees.LegacyAmounts co b ps l.fee ∧
      l.version = b.version ∧ l.coinbase = b.coinbase ∧ l.flows = b.flows ps ∧
      flows = l.flows ∧ Zip219.Permitted true (legacyFacts b)
  | .modern v _, .modern e p cb =>
    e = v.envelope ∧ p = v.shielded ∧ cb = v.coinbase ∧
    Fees.Registry7 e ∧ Fees.Fee7 co.subsidy.maxMoney e ∧
    Fees.Removal7 co.subsidy.maxMoney e ∧ Fees.Balance7 e ∧
    Fees.Linked7 e p ∧ Zip219.Permitted true (Fees.saplingFacts p) ∧
    Fees.BundleRange7 co.subsidy.maxMoney p ∧ Direction v ∧
    Fees.BundleDirection7 p.orchard ∧ Fees.BundleDirection7 p.ironwood ∧
    Fees.delta e 0 = r.flow.release - r.flow.deposit ∧
    (∀ b ∈ cb, Coinbase.Shape co.subsidy.maxMoney b) ∧
    flows = { Fees.flows7 p with transparent := r.flow }
  | _, _ => False

inductive EconomicRows (co : Consensus) : List Resolved → List EconomicRow → Prop where
  | nil : EconomicRows co [] []
  | cons {r rs x xs} : x.resolved = r → EconomicReadback co r x.detail x.flows →
      EconomicRows co rs xs → EconomicRows co (r :: rs) (x :: xs)

/-- Project the actual ordered resolution, not the standalone fee readback. -/
def EconomicPoolSteps (co : Consensus) (before : Deltas) (rs : List EconomicRow) (after : Deltas) : Prop :=
  Fees.Installed co before (rs.map fun x => x.flows.deltas) after

def EconomicSettlement (co : Consensus) (b : Fees.Balances) (f : Fees.Funding)
    (rs : List EconomicRow) (out : Fees.Balances) : Prop :=
  Fees.IssuedRange co b ∧ EconomicPoolSteps co b.physical rs out.physical ∧
  out.deferred = b.deferred + Fees.credit f.deposits 0 ∧
  out.fdldf = b.fdldf + Fees.credit f.deposits 1 ∧
  f.total = Fees.credit f.deposits 0 + Fees.credit f.deposits 1 ∧ Fees.IssuedRange co out

/-- The ordered settlement is separate from the exact per-transaction map rule.
Funding selection and inventory provenance are supplied by their own source relations. -/
abbrev BlockEconomics (p : Profile) (base : Fees.Parent) (f : Fees.Funding)
    (q : EconomicProposal) : Prop :=
  ∃ first ordinary, q.rows = first :: ordinary ∧
    Fees.ReserveSource p.consensus base.cut.height base.reserve
      ((ordinary.map EconomicRow.paid).sum) q.removals q.change ∧
    f.subsidy = q.change.subsidy ∧
    Fees.Entitled p.consensus base.cut.height f ((ordinary.map EconomicRow.paid).sum)
      q.change first.detail ∧ EconomicSettlement p.consensus base.balances f q.rows q.after

structure AssessmentSource (p : Profile) (base : Fees.Parent) (f : Fees.Funding)
    (rs : List Resolved) (q : EconomicProposal) : Prop where
  parent : q.parent = base
  funding : q.funding = f
  rows : SourceRows p.consensus rs q.rows
  settlement : BlockEconomics p base f q

def Assessed (p : Profile) (base : Fees.Parent) (f : Fees.Funding)
    (rs : List Resolved) (q : EconomicProposal) : Prop :=
  q.parent = base ∧ q.funding = f ∧ EconomicRows p.consensus rs q.rows ∧ BlockEconomics p base f q

end Zcash.Experimental.NU8.Coins
