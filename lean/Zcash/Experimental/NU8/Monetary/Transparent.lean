module

public import Zcash.Experimental.NU8.Monetary.Coins
public import Zcash.Experimental.NU8.Acceptance.Source

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary
open Zcash.Accounting.PoolEffects

def transparentChange (es : List Coins.EconomicRow) : Int :=
  (es.map fun e => e.flows.deltas.transparent).sum

private theorem readbackChange {co rs es} (rows : Coins.EconomicRows co rs es) :
    transparentChange es = (rs.map fun r => r.flow.delta).sum := by
  induction rows with
  | nil => rfl
  | @cons r rs x xs _ read _ _ _ ih =>
    simp only [transparentChange, List.map_cons, List.sum_cons] at ih ⊢
    change x.flows.transparent.delta + _ = _
    rw [read.transparent, ih]

theorem typedCoinValue_step {p q out before after} (ok : (Coins.submit p q).2 = .ok out)
    (parent : q.parent.entries = before.entries)
    (installed : after.entries = Acceptance.retainedEntries out.inventory) :
    typedCoinValue after + skippedOutputValue out.rows =
      typedCoinValue before + transparentChange out.economics.rows := by
  have component := (Coins.submit_iff ..).mp ok
  have exactValue := (component_coinValues component).1
  obtain ⟨_,_,_,_,_,_,_,_,_,assessed⟩ := component
  rw [typedCoinValue, typedCoinValue, installed, ← parent, readbackChange assessed.2.2.1]
  exact exactValue

private theorem sumTransparent (deltas : List Deltas) :
    (Deltas.sum deltas).transparent = (deltas.map Coordinates.transparent).sum := by
  induction deltas with
  | nil => rfl
  | cons d ds ih =>
    change d.transparent + (Deltas.sum ds).transparent =
      d.transparent + (ds.map Coordinates.transparent).sum
    rw [ih]

/-- Account for the exact installed typed table and public transparent pool.
The difference is transported from the entering state, not assumed zero. -/
theorem source_transparent {sha prim q c r x after} (a : Economics.Source sha prim q c r x)
    (coins : after.entries = Acceptance.retainedEntries c.prepared.proposal.inventory)
    (installed : Acceptance.Installed after x.balances x.reserve) :
    (typedCoinValue after + skippedOutputValue c.prepared.proposal.rows - typedCoinValue q.before =
      after.transparentValueBalance - q.before.transparentValueBalance) ∧
    0 ≤ skippedOutputValue c.prepared.proposal.rows ∧
    ∀ e ∈ after.entries, Coins.ValidPayload q.before.profile.consensus e.2.payload := by
  obtain ⟨component,parent,_⟩ := a.ready.component
  have exactValue := typedCoinValue_step ((Coins.submit_iff ..).mpr component)
    (congrArg Coins.Parent.entries parent) coins
  have skip := (component_coinValues component).2
  have coordinate := congrArg (fun b : Fees.Balances => b.physical.transparent) installed.1
  have publicChange := congrArg Coordinates.transparent a.coordinates.2.2.2.1
  change after.transparentValueBalance = x.balances.physical.transparent at coordinate
  change x.balances.physical.transparent = q.before.transparentValueBalance +
    (Deltas.sum (c.prepared.proposal.economics.rows.map fun e => e.flows.deltas)).transparent at publicChange
  rw [sumTransparent, List.map_map] at publicChange
  change x.balances.physical.transparent = q.before.transparentValueBalance +
    transparentChange c.prepared.proposal.economics.rows at publicChange
  exact ⟨by omega, skip.1, by rw [coins]; exact skip.2⟩

theorem transition_transparent {m q s build c w r a trees mmr}
    (t : Acceptance.Transition m q s build c w r a trees mmr) :
    (typedCoinValue s + skippedOutputValue c.prepared.proposal.rows - typedCoinValue q.before =
      s.transparentValueBalance - q.before.transparentValueBalance) ∧
    0 ≤ skippedOutputValue c.prepared.proposal.rows := by
  have exactValue := source_transparent t.economic (t.sameRows ▸ t.writes.coins) t.writes.ledger
  exact ⟨exactValue.1, exactValue.2.1⟩

def transparentDiscrepancy (s : Acceptance.State) : Int := s.transparentValueBalance - typedCoinValue s

/-- A discrepancy at the historical cut is inherited. Only independently
measured skipped outputs increase the discrepancy on this edge. -/
theorem transition_transparent_discrepancy {m q s build c w r a trees mmr}
    (t : Acceptance.Transition m q s build c w r a trees mmr) :
    transparentDiscrepancy s = transparentDiscrepancy q.before +
      skippedOutputValue c.prepared.proposal.rows := by
  have h := (transition_transparent t).1
  unfold transparentDiscrepancy
  omega

theorem transition_typedCoinValue_nonneg {m q s build c w r a trees mmr}
    (t : Acceptance.Transition m q s build c w r a trees mmr) : 0 ≤ typedCoinValue s := by
  exact typedCoinValue_nonneg
    (source_transparent t.economic (t.sameRows ▸ t.writes.coins) t.writes.ledger).2.2

end Zcash.Experimental.NU8.Monetary
