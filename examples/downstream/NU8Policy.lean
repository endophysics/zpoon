module

public import Zcash.Experimental.NU8.Policy.CoveredTimingProofs

public section
namespace Downstream.NU8Policy
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Policy

/-- An external consumer can recover the exact selected header and original
resolver inventory before receiving any Script or PQ answers. -/
theorem inventory {sha q p} (ok : prepare q (pureBuilder sha q.input) = .ok p) :
    p.request.transactions = Block.Resolver.manifest p.block ∧
    p.proposal.rows.length = p.flight.transactions.length := by
  obtain ⟨_,_,_,_,_,_,manifest,_,_,count⟩ := (prepare_pure ok).bindings
  exact ⟨manifest,count⟩

theorem budget {sha q b a r} (ok : (submit sha q b a).2 = .ok r) :
    r.charges.total ≤ 20000 ∧ r.charges.dynamic ≤ r.charges.covered / 7812 := by
  obtain ⟨_,checked⟩ := submit_sound ok
  obtain ⟨_,_,_,_,_,_,limit,bytes,_⟩ := checked.resources
  exact ⟨limit,bytes⟩

/-- CLTV consumes these values if it executes. No CLTV or native success is
inferred just from a job being in the checked coverage. -/
theorem legacyTiming {sha q b a r} (ok : (submit sha q b a).2 = .ok r)
    {record : Authorization.Legacy.Record} (covered : record ∈ a.legacy.records) :
    ∃ raw v t input,
      Origin raw (.v7 v) ∧ v.transparent = some t ∧
      t.body.effects.inputs[record.input.context.inputIndex]? = some input ∧
      record.input.context.lockTime = txLockTime (.v7 v) ∧
      record.input.context.sequence = input.data.sequence.toNat := by
  obtain ⟨_, checked⟩ := submit_sound ok
  obtain ⟨_, raw, v, _, _, _, t, site, _, _, source, _, _, _, _, _, _, ht,
    _, _, indexed, _, index, seq, lock⟩ := checked.legacyCoveredTiming covered
  exact ⟨raw, v, t, site.input, source, ht, by rw [index, indexed], lock, seq⟩

theorem pqTiming {sha q b a r} (ok : (submit sha q b a).2 = .ok r)
    {record : Authorization.PQ.Record} (covered : record ∈ a.pq.records) :
    ∃ raw v t input,
      Origin raw (.v7 v) ∧ v.transparent = some t ∧
      t.body.effects.pqInputs[record.input.index]? = some input ∧
      record.input.lockTime = txLockTime (.v7 v) ∧
      record.input.sequence = input.data.sequence.toNat := by
  obtain ⟨_, checked⟩ := submit_sound ok
  obtain ⟨_, raw, v, _, _, _, t, site, _, _, source, _, _, _, _, _, _, ht,
    _, _, indexed, _, index, seq, lock⟩ := checked.pqCoveredTiming covered
  exact ⟨raw, v, t, site.input, source, ht, by rw [index, indexed], lock, seq⟩

end Downstream.NU8Policy
