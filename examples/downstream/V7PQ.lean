module

public import Zcash.Experimental.NU8

public section

namespace Downstream.V7PQ
open Zcash.Experimental.NU8.Authorization Zcash.Experimental.NU8.Authorization.PQ

/-- Read an occurrence without supplying another coin, digest, body or flow. -/
theorem covered_input {p q b t c} (ok : (PQ.check p q b t).2 = .ok c)
    {j i : Nat} {x r v roots bundle input} (tx : q.transactions[j]? = some x)
    (row : c.proposal.rows[j]? = some r) (modern : r.frame.body = .modern v roots)
    (present : v.transparent = some bundle) (used : bundle.body.effects.pqInputs[i]? = some input) :
    ∃ s record e, c.records[offset c.proposal j + i]? = some record ∧
      OriginalJob j i r s bundle input record.input ∧ Execution t.session record ∧
      record.input.script = record.input.span.extract x.source.bytes ∧
      record.resource.dynamic ≤ record.input.span.length / 7812 ∧
      c.proposal.economics.rows[j]? = some e ∧ e.resolved = r ∧ e.flows.transparent = r.flow := by
  obtain ⟨s, scope, _, _, all⟩ := every_input ok tx row modern present
  obtain ⟨record, _, _, here, origin, run, script, _⟩ := all i input used
  obtain ⟨e, atRow, same, _, flow, _⟩ := scope.accounting
  exact ⟨s, record, e, here, origin, run, script, run.cost.1, atRow, same, flow⟩

/-- Recover the framed run and its actual terminal state. The alternate stack
    is bounded, not required to be empty. -/
theorem clean_input {p q b t c} (ok : (PQ.check p q b t).2 = .ok c)
    {j i : Nat} {x r v roots bundle input} (tx : q.transactions[j]? = some x)
    (row : c.proposal.rows[j]? = some r) (modern : r.frame.body = .modern v roots)
    (present : v.transparent = some bundle) (used : bundle.body.effects.pqInputs[i]? = some input) :
    ∃ record opened last top, c.records[offset c.proposal j + i]? = some record ∧
      VM.parse record.input.script record.input.commitment = .ok opened ∧
      VM.BodyRun ⟨(bundle.body.effects.lockTime.getD 0).toNat, input.data.sequence.toNat⟩
        record.input.script.size opened record.events last record.resource.dynamic ∧
      last.stack = [top] ∧ Zcash.Pools.Transparent.Script.VM.truth top = true ∧ VM.Fits last := by
  obtain ⟨_, record, opened, last, _, here, _, _, _, parsed, _, run⟩ :=
    input_execution ok tx row modern present used
  obtain ⟨top, stack, truth⟩ := run.clean
  exact ⟨record, opened, last, top, here, parsed, run, stack, truth, run.bounded⟩

theorem authorized_call {p q b t c} (ok : (PQ.check p q b t).2 = .ok c)
    {a h sha} (adapter : Refines a b h sha) (authentic : Authentic a t)
    {r} (covered : r ∈ c.records) {site key sig result}
    (reached : VM.Event.verify site key sig result ∈ r.events) :
    result = true ∧ Bonsai.Valid h key r.input.message.val "ZcashT".toUTF8 sig :=
  verified ok adapter authentic covered reached

end Downstream.V7PQ
