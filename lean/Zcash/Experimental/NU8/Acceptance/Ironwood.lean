import Zcash.Experimental.NU8.Authorization.Shielded.Ironwood.Knowledge

namespace Zcash.Experimental.NU8.Acceptance.Ironwood

open Zcash.Primitives.Ironwood Zcash.Experimental.NU8.Authorization.Shielded.Ironwood Zcash.Primitives.Ironwood.Deployment
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Pools.Orchard.Statement Zcash.Primitives.Pallas

/-- Select by coverage, not by inspecting the verifier rows. Apply the
checker to the resulting use, retaining both original signature sites. -/
theorem consume {m p plan es i tx r v roots pool source}
    (coverage : Acceptance.Coverage m p plan es)
    (hit : p.block.view.transactions[i]? = some (.v7 tx))
    (resolved : p.proposal.rows[i]? = some r) (body : r.frame.body = .modern v roots)
    (present : v.shielded.protocol pool = some source) :
    ∃ u : Zcash.Experimental.NU8.Authorization.Shielded.Ironwood.Occurrence, u.ordinal = i ∧ u.tx = tx ∧ u.resolved = r ∧ u.view = v ∧
      u.action.pool = pool ∧ u.action.source = source ∧
      ∃ use : AcceptedUse m p plan es u, use.input.check use.supported postNu63 = true →
        FormalUse use ∧
        (∃ ps, (Zcash.Snark.readProof? (postNu63.shape use.input.actions.length)).run
          (source.body.auth.proof.extract tx.cursor.bytes).data.toList = some (ps, [])) ∧
        (∀ j effect, source.body.effects.actions[j]? = some effect →
          ∃ a row, u.action.actions[j]? = some a ∧ a.effect = effect ∧ use.input.actions[j]? = some row ∧
            RowSource u.action use.rows.flags a row ∧ SiteMeaning i r v u.signing a.auth ∧
            m.shielded.meaning (u.job p) ⟨.actionSignature j, .signature a.effect.rk a.auth.message a.auth.signature⟩) ∧
        SiteMeaning i r v u.signing u.action.binding ∧
        (∀ {primitives : Primitives} {f : Family use.input}, Matches use.supported f →
          Zcash.Pools.Orchard.Statement.Ironwood.Compatible primitives → Exclusions f → m.group = group →
          ∃ ws, Extracted use.input f primitives ws ∧
            ∀ {sem : ActionSemanticAlgorithms} {T : Type} (t : T),
              (m.shielded.meaning (u.job p) ⟨.binding,
                .signature u.evidence.derived u.action.binding.message u.action.binding.signature⟩ →
                sem.bindingSignature u.action.pool (bindingKey m.group u.action use.input.actions)
                  u.action.binding.message u.action.binding.signature) →
              BindingConditions m.group primitives sem u.action (bindingKey m.group u.action use.input.actions) ws t →
              Fees.delta v.envelope pool.typeId = totalNet ws) := by
  obtain ⟨u, idx, atTx, frame, view, _, owner, src, use⟩ := ofCoverage coverage hit resolved body present
  refine ⟨u, idx, atTx, frame, view, owner, src, use, ?_⟩
  intro passed
  have ok := use.check_iff.mp passed
  refine ⟨ok, ?_, ?_, ?_, ?_⟩
  · obtain ⟨ps, consumed, _⟩ := ok.consumed
    exact ⟨ps, by rw [← src, ← atTx]; exact consumed⟩
  · intro j effect selected
    rw [← src] at selected
    obtain ⟨a, row, _, found, same, _, _, atRow, readback, _⟩ := use.actionAt selected
    obtain ⟨site, signature⟩ := use.spendSite found
    exact ⟨a, row, found, same, atRow, readback, by rw [← idx, ← frame, ← view]; exact site, signature⟩
  · rw [← idx, ← frame, ← view]
    exact use.bindingSite.1
  · intro primitives f linked agree events application
    obtain ⟨ws, inv, fee⟩ := ok.extraction linked agree events application
    refine ⟨ws, inv, ?_⟩
    intro sem T t binding conditions
    rw [← view, ← owner]
    exact fee t binding conditions

end Zcash.Experimental.NU8.Acceptance.Ironwood
