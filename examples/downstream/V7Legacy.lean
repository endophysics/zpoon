module

public import Zcash.Experimental.NU8

public section

namespace Downstream.V7Legacy
open Zcash.Experimental.NU8.Authorization Zcash.Experimental.NU8.Authorization.Legacy
open Zcash.Pools.Transparent.Script

/-- The caller does not supply a message, script, resolved output or a
second list of payments. Each field comes from the same checked occurrence. -/
theorem covered_input {p q t c} (ok : (Legacy.check p q t).2 = .ok c)
    {j i : Nat} {x r v roots bundle input} (tx : q.transactions[j]? = some x)
    (row : c.proposal.rows[j]? = some r) (modern : r.frame.body = .modern v roots)
    (present : v.transparent = some bundle) (used : bundle.body.effects.inputs[i]? = some input) :
    ∃ s record e, c.legacy[offset c.proposal j + i]? = some record ∧
      OriginalJob j i x r s v bundle input record.input ∧ Execution record (.ok ()) ∧
      c.proposal.economics.rows[j]? = some e ∧ e.resolved = r ∧ e.flows.transparent = r.flow := by
  obtain ⟨s, _, scope, _, _, all⟩ := every_input ok tx row modern present
  obtain ⟨record, here, source, execution⟩ := all i input used
  obtain ⟨e, atRow, same, _, flow, _⟩ := scope.accounting
  exact ⟨s, record, e, here, source, execution, atRow, same, flow⟩

theorem verified {p q t c} (ok : (Legacy.check p q t).2 = .ok c)
    {primitives} (truth : Truthful primitives c.legacy) {record} (member : record ∈ c.legacy)
    {trial digest b} (called : VM.Event.verify trial digest b ∈ record.events) :
    b = primitives.verify trial.candidate.key trial.der record.input.message.val := by
  have same := ((check_iff ..).mp ok).execution record member |>.2 trial digest b called
  rw [← same]
  exact truth _ member _ called

/-- No caller-supplied resolution premise is needed to locate a rejection.
The speculative accounting row is identified but is never installed. -/
theorem rejected {p q t j i reason} (bad : (Legacy.check p q t).2 = .error (.script j i reason)) :
    (Legacy.check p q t).1 = q.parent ∧
    ∃ out before failed x r v roots s bundle input,
      t.records = before ++ [failed] ∧ before.length = offset out j + i ∧
      (∀ a ∈ before, Execution a (.ok ())) ∧
      Bound p q out j x r v roots s ∧ OriginalJob j i x r s v bundle input failed.input ∧
      Execution failed (.error reason) := by
  obtain ⟨out, before, failed, _, x, r, v, roots, s, bundle, input, _, _, records,
    _, position, success, row, _, _, source, execution⟩ := rejected_input bad
  exact ⟨rfl, out, before, failed, x, r, v, roots, s, bundle, input, records, position,
    success, row, source, execution⟩

end Downstream.V7Legacy
