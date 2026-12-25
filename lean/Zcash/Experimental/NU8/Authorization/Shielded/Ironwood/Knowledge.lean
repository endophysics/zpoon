import Zcash.Experimental.NU8.Authorization.Shielded.Ironwood.Formal
import Zcash.Primitives.Ironwood.Deployment.Knowledge

namespace Zcash.Experimental.NU8.Authorization.Shielded.Ironwood

open Zcash.Primitives.Ironwood

open Zcash.Pools.Orchard.Statement Zcash.Experimental.NU8
open Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Primitives.Pallas Zcash.Pools.Orchard.Statement.Ironwood Zcash.Primitives.Ironwood.Deployment

/-- V7 supplies different spend and binding sites. No premise converts a
common V5/V6 message to a V7 signature. The fee delta names the selected
transaction envelope, not an independently supplied accounting row. -/
theorem FormalUse.extraction {m p plan es u} {use : AcceptedUse m p plan es u}
    (ok : FormalUse use) {f : Family use.input} {primitives : Primitives}
    (linked : Matches use.supported f) (agree : Compatible primitives) (events : Exclusions f)
    (application : m.group = group) :
    ∃ ws, Extracted use.input f primitives ws ∧
      ∀ {sem : ActionSemanticAlgorithms} {T : Type} (t : T),
        (m.shielded.meaning (u.job p) ⟨.binding,
          .signature u.evidence.derived u.action.binding.message u.action.binding.signature⟩ →
          sem.bindingSignature u.action.pool (bindingKey m.group u.action use.input.actions)
            u.action.binding.message u.action.binding.signature) →
        BindingConditions m.group primitives sem u.action
          (bindingKey m.group u.action use.input.actions) ws t →
        Fees.delta u.view.envelope u.action.pool.typeId = totalNet ws := by
  obtain ⟨ws, inv⟩ := linked.extract ok.formal agree events
  refine ⟨ws, inv, ?_⟩
  intro sem T t binding conditions
  exact use.hiddenBalance (application.symm ▸ inv.ordered) (application.symm ▸ laws) binding conditions

end Zcash.Experimental.NU8.Authorization.Shielded.Ironwood
