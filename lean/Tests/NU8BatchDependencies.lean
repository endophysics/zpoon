module

import Lean
import Lean.Util.CollectAxioms
import all Tests.ConcreteBlakeDependencies
import Zcash.Experimental.NU8.Parallel.SpendBatch.Quantified

-- BEGIN generated private audit imports (tools/module_audits.py)
-- END generated private audit imports

namespace Tests.NU8BatchDependencies

open Lean Elab Command Tests.ConcreteBlakeDependencies
open Zcash.Experimental.NU8.Parallel.SpendBatch

-- The numerical conclusion must actually reach the finite counting and
-- original-member equation proofs, not a certificate correctness premise.
run_cmd do
  let env ← getEnv
  let checks := [
    (``Session.original_action_error_le, [``Execution.accepted_original_action,
      ``Session.false_accept_le, ``CoupledAttempt.false_accept_le, ``CoupledAttempt.raw_marginal,
      ``Opportunity.raw_false_accept_le, ``raw_completion_count_le, ``one_completion,
      ``coefficient_nsmul_injective, ``Group.v7_origin, ``Group.valid_action]),
    (``Opportunity.admitted_false_accept_le, [``admitted_completion_count_le, ``admitted_count,
      ``one_completion, ``Opportunity.prior_and_draws_le]),
    (``Opportunity.raw_draw_abort_le, [``Opportunity.draw_check_iff, ``raw_drawAbort_le]),
    (``Opportunity.admitted_available, [``admitted_nonempty]),
    (``Opportunity.singleton_no_error, [``chunkEquation_singleton_iff]),
    (``Opportunity.malformed_ne_positive, [``encodingPrefix_full]),
    (``Opportunity.all_valid_positive, [``chunkEquation_all_valid]),
    (``Opportunity.idealEquation_iff_signedMSM, [``weightedSum_eq_signedMSM]),
    (``allocation_slot_eq_worker_words, [``coefficientOfWords_eq_littleEndian]),
    (``CoupledAttempt.byte_marginal, [``rawProbability_eq_byte_count]),
    (``Execution.Observed.owned, [``Group.owned]),
    (``Observation.completed_report, [``Opportunity.completed]),
    (``Run.Accounting.prefix_cost, [``Execution.prefix_call_bounds, ``partition_length,
      ``Run.Accounting.aggregate_cost, ``Run.Accounting.individual_cost]),
    (``Execution.strict_complete_individual_cost, [``Run.strict_complete_individual_cost]),
    (``Session.selected_budget_ideal_bound, [``Session.false_accept_le])]
  for (root, required) in checks do
    let some (.thmInfo info) := env.find? root | throwError "not a theorem: {root}"
    let used := dependencies env root
    for dep in required do
      unless used.contains dep do throwError "{root} omitted {dep}"
    for dep in [``Run.NoBadEvents, ``Certificate.NoBadEvent] do
      if used.contains dep then throwError "{root} relies on {dep}"
    let axioms ← collectAxioms root
    for name in axioms do
      unless [``Classical.choice, ``propext, ``Quot.sound].contains name do
        throwError "unreviewed axiom {name}: {root}"
    IO.println s!"NU8_BATCH_THEOREM {root} {info.type.hash} {axioms}"

end Tests.NU8BatchDependencies
