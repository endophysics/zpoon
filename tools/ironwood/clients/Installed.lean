import Zcash.Chain.Historical.Ironwood
import Zcash.Meta.IronwoodAudit

open Zcash.Primitives.Ironwood Zcash.Primitives.Ironwood.Deployment
open Zcash.Pools.Orchard.Statement Zcash.Primitives.Pallas

/-- The supported-input witness, producer linkage, primitive equations and
readback of a true checker result do not justify throwing away a failure. -/
example {b : Input} {p : Primitives} (h : Supported b) {family : Family b}
    (run : Matches h family) (agree : Zcash.Pools.Orchard.Statement.Ironwood.Compatible p)
    (accepted : b.check h postNu63 = true) :
    (∃ ws, Extracted b family p ws ∧
      OrderedActions (ActionRelation group p .postNu63) b.actions ws) ∨ Failure family := by
  rcases run.alternatives ((Input.check_iff h _).mp accepted) agree with ⟨ws, e⟩ | failure
  · exact Or.inl ⟨ws, e, e.ordered⟩
  · exact Or.inr failure

run_cmd Zcash.Meta.IronwoodAudit.report #[
  ``Zcash.Chain.Historical.Ironwood.contribution, ``Zcash.Pools.Orchard.Statement.Ironwood.action, ``Zcash.Pools.Orchard.Statement.Ironwood.inventory,
  ``Zcash.Primitives.Ironwood.Deployment.columns, ``Zcash.Primitives.Ironwood.Deployment.key,
  ``Zcash.Primitives.Ironwood.Deployment.commit, ``Zcash.Primitives.Ironwood.Deployment.Matches.bytes,
  ``Zcash.Primitives.Ironwood.Deployment.Matches.accepts, ``Zcash.Primitives.Ironwood.Deployment.Matches.alternatives,
  ``Zcash.Primitives.Ironwood.Deployment.Matches.extract, ``Zcash.Validation.Historical.Ironwood.FormalUse.installed,
  ``Zcash.Validation.Historical.Ironwood.FormalUse.alternatives,
  ``Zcash.Snark.Keygen.vk_eq_toVerifierKey, ``Zcash.Snark.Keygen.commitLagrange_eq_commitInstance,
  ``Zcash.Circuits.Action.ActionSpec, ``Zcash.Circuits.Action.actionCircuit_spec_iff,
  ``Zcash.Snark.ComputedAdaptiveActionStatementFSFamily.accepts_of_acceptsBytes,
  ``Zcash.Snark.ComputedAdaptiveActionStatementFSFamily.adaptiveStatementKnowledgeOutcome,
  ``Zcash.Snark.ComputedAdaptiveActionStatementFSFamily.adaptiveStatementKnowledgeFailureEvent_subset,
  ``Zcash.Snark.ComputedAdaptiveActionStatementFSFamily.adaptiveStatementKnowledgeExtractor_isSome_of_no_events,
  ``Zcash.Snark.Capstone.orchard_action_adaptiveStatement_knowledge_error_bound,
  ``Zcash.Pools.Orchard.Statement.conditionalBalance] #[
  ``Zcash.Snark.ComputedAdaptiveActionStatementFSFamily.adaptiveStatementKnowledgeOutcomeV,
  ``Zcash.Snark.ComputedAdaptiveActionStatementFSFamily.adaptiveStatementKnowledgeExtractor]
