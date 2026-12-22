module

public import Zcash.Experimental.NU8.Acceptance.OldScriptProofs
public import Zcash.Experimental.NU8.Acceptance.MixedShielded

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.AuthorizationProgress
open Zcash.Experimental.NU8 Zcash.Validation.Historical
open Zcash.Pools.Transparent.Script

/-- The old row is certified by its original complete wire grammar, not by
an executable decoder result. The body determines the permitted version. -/
inductive OldWire (r : Coins.Resolved) : OldScript.Decoded → Prop where
  | v5 (v : Zcash.Transaction.V5.View)
      (body : r.frame.body = .old (.v5 (V5Projection.fields v)))
      (wire : Zcash.Transaction.V5.ViewWireSpec r.frame.request.source v
        {r.frame.request.source with position := r.frame.request.source.limit}) :
      OldWire r ⟨.v5 v, (Fees.LegacyBody.v5 (V5Projection.fields v)).coinbase⟩
  | v6 (v : Zcash.Transaction.V6.View)
      (body : r.frame.body = .old (.v6 (V6Projection.fields v)))
      (wire : Zcash.Transaction.V6.ViewWireSpec r.frame.request.source v
        {r.frame.request.source with position := r.frame.request.source.limit}) :
      OldWire r ⟨.v6 v, (Fees.LegacyBody.v6 (V6Projection.fields v)).coinbase⟩

theorem old_decode_complete {r d} (h : OldWire r d) : OldScript.decode r = .ok (some d) := by
  cases h with
  | v5 v body wire =>
    have decoded := (Zcash.Transaction.V5.decodeExact_view_iff _ _).mpr wire
    simp [OldScript.decode, body, decoded]
  | v6 v body wire =>
    have decoded := (Zcash.Transaction.V6.decodeExact_view_iff _ _).mpr wire
    simp [OldScript.decode, body, decoded]

theorem old_outputs_complete {occ coins outputs} (h : MixedShielded.LegacyPrevious coins outputs) :
    OldScript.outputs occ coins = .ok outputs := by
  induction h with
  | nil => rfl
  | cons payload rest ih =>
    simp [OldScript.outputs, payload, ih, bind, Except.bind, pure, Except.pure]

inductive OldRowSource (epoch : Nat) (r : Coins.Resolved) : List OldScript.Job → Prop where
  | modern {view roots} (body : r.frame.body = .modern view roots) : OldRowSource epoch r []
  | coinbase (d : OldScript.Decoded) (wire : OldWire r d)
      (branch : d.tx.branch = epoch) (cb : d.coinbase = true) (empty : r.spent = []) :
      OldRowSource epoch r []
  | spends (d : OldScript.Decoded) (previous : List Output) (jobs : List OldScript.Job)
      (wire : OldWire r d) (branch : d.tx.branch = epoch) (cb : d.coinbase = false)
      (coins : MixedShielded.LegacyPrevious r.spent previous)
      (paired : OldScript.Paired r.frame.request.ordinal d.tx previous 0 d.tx.supported.inputs
        r.spent previous jobs) : OldRowSource epoch r jobs

inductive OldRowsSource (epoch : Nat) : List Coins.Resolved → List OldScript.Job → Prop where
  | nil : OldRowsSource epoch [] []
  | cons : OldRowSource epoch row front → OldRowsSource epoch rows back →
      OldRowsSource epoch (row :: rows) (front ++ back)

theorem old_row_coverage {epoch r jobs} (h : OldRowSource epoch r jobs) :
    OldScript.RowCoverage epoch r jobs := by
  cases h with
  | modern body => exact .modern (by simp [OldScript.decode, body])
  | coinbase d wire branch cb empty =>
    exact .coinbase d (old_decode_complete wire) branch cb (by simp [empty])
  | spends d previous jobs wire branch cb coins paired =>
    exact .spends d previous jobs (old_decode_complete wire) branch cb
      (old_outputs_complete coins) paired

theorem old_rows_coverage {epoch rows jobs} (h : OldRowsSource epoch rows jobs) :
    OldScript.RowsCoverage epoch rows jobs := by
  induction h with
  | nil => exact .nil
  | cons first tail ih => exact .cons (old_row_coverage first) ih

/-- Complete ordered old-format demand and per-input source execution. -/
def OldSource (hash : Zcash.Primitives.Blake2b256.Interpretation) (prim : VM.Primitives)
    (p : Policy.Prepared) (t : OldScript.Transcript) : Prop :=
  t.scope = Authorization.Legacy.binding p.flight.context.profile p.request ∧
  ∃ jobs, OldRowsSource p.request.parameters.epoch p.proposal.rows jobs ∧
    OldScript.Covered hash prim jobs t.records

theorem OldSource.coverage {hash prim p t} (h : OldSource hash prim p t) :
    OldScript.Source hash prim p t := by
  obtain ⟨scope, jobs, rows, covered⟩ := h
  exact ⟨scope, jobs, old_rows_coverage rows, covered⟩

end Zcash.Experimental.NU8.Acceptance.AuthorizationProgress
