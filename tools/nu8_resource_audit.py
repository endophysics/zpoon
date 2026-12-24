"""Focused resource proof audit. Import private declarations, not just facades."""
import argparse
import json
import os
from pathlib import Path
import subprocess

from nu8_acceptance_audit import ROOT, audit_source, inventory, invoke

PREFIX = 'Zcash.Experimental.NU8.'
RES = PREFIX + 'Resources.'
MODULES = [PREFIX + 'Resources', 'Zcash.Runtime.NU8Selection', 'Zcash.Runtime.NU8ResourceTransport',
           'Zcash.Runtime.NU8PQDiagnosis', 'Zcash.Runtime.NU8ExecutionWork']
ROOTS = [RES + n for n in (
    'sufficient', 'Domain.facts', 'Domain.selected', 'Capacity.Frame.monotone', 'Capacity.plan_enough',
    'ResolutionCost.original', 'ResolutionCost.signed', 'ResolutionCost.SourceResolution.complete',
    'Wire.measuredLoop_refines', 'Wire.block_infeasible_count', 'Wire.block_over_budget', 'Wire.bytes_truncated',
    'Wire.V7.allowed', 'Wire.V7.map_infeasible', 'Wire.V7.map_over_budget', 'materialized_bound', 'append_bound',
    'Hash.Attempts.run_erasure', 'Hash.Attempts.run_budget', 'Hash.signCached_lengths',
    'PQ.execute_work', 'PQ.stopped_work', 'PQ.resources_runs', 'Legacy.scan_failure_budget', 'Legacy.prefix_length',
    'Bonsai.countedVerify_erasure', 'Bonsai.countedVerify_cost_eq_all', 'Bonsai.countedVerify_fits',
    'Recovery.checkRecovery_work', 'Recovery.observed_hash_bytes', 'Recovery.paired_replay_work',
    'Shielded.scheduled_prefix_counts', 'transparent_bound', 'shielded_bound', 'tree_bound',
    'State.loadRun_bounds', 'State.consumeRun_bounds', 'State.installRun_bounds', 'State.insertRun_bounds',
    'HistoryCost.importPlan_calls', 'HistoryCost.nextPlan_calls', 'HistoryCost.reset_append_calls',
    'Retention.switch_erases', 'Retention.budget_covers', 'Retention.failed_rebuild_unpublished',
    'SelectionCost.publish_refines', 'SelectionCost.capacity_mono',
    'WalkCoins.loaded_result', 'WalkCoins.loaded_bounds', 'WalkInventory.check_result', 'WalkInventory.check_bound',
    'WalkConsume.consume_result', 'WalkConsume.consume_bound', 'WalkIdentity.retained_counts',
    'WalkTree.coinLookup', 'WalkTree.inventoryLookup', 'WalkCompare.entries_result',
    'ResolutionRoute.erases', 'ResolutionRoute.bound', 'TreeRoute.run_erases', 'TreeRoute.source_bound',
    'HistoryRoute.run_erases', 'HistoryRoute.bound', 'Nomination.sound', 'Nomination.common_sound',
    'OldScript.planned_source_success', 'OldScript.planned_source_failure', 'OldDigest.transaction_calls',
    'OldDigest.messageM_tree', 'OldDigest.message_tree', 'OldDigest.three_pass_scan_bound',
    'OldDigest.prefix_with_pending_unconditional', 'Attempt.collected_bound',
    'Attempt.source_projection', 'Attempt.attempt_bound', 'Replacement.rebuild_bound',
    'Replacement.rebuild_erases', 'Replacement.replacement_bound', 'Transport.completed_result_mono',
    'Transport.oversized_last', 'Transport.boundJobs_lines', 'Transport.checkWidths_sound',
    'LegacyWalk.old_verify_interrupted', 'LegacyWalk.legacy_pending_trace', 'LegacyWalk.old_pending_trace',
    'LegacyWalk.legacy_complete_trace', 'LegacyWalk.old_complete_trace', 'LegacyWalk.pending_length',
    'PQWalk.job_run', 'PQWalk.job_stopped', 'PQWalk.checker_run', 'PQWalk.erase_execute',
    'SourceWalk.run_refines', 'SourceWalk.admissionStage_first_error', 'SourceWalk.run_unlocking_bytes',
    'SourceWalk.run_admission_bytes', 'SourceWalk.run_call_bound', 'SourceWalk.run_element_bound',
    'Collector.passBound', 'Collector.collectedBound', 'Collector.prescribed',
    'PreflightSchedule.preparation_erasure', 'PreflightSchedule.prefix_first_error',
    'PreflightWork.bound', 'PreflightWork.payload_eq', 'PreflightWork.staticLegacy_eq',
    'PreflightWork.scheduleNodes_bound', 'PreflightWork.scheduleBytes_bound',
    'BlockRoots.build_bound', 'BlockRoots.build_prefix', 'BlockRoots.schedule_metrics',
    'FrameRoots.read_modern', 'FrameRoots.read_old', 'FrameRoots.request_bound', 'FrameRoots.loaded_bound',
    'LookupWork.bound', 'SigningWork.copies_eq', 'SigningWork.scan_bound', 'JobSlices.legacy_bound',
    'JobSlices.pq_bound', 'PreparationWork.same_walk', 'PreparationWork.bound', 'ReplayWork.signing_erases',
    'ReplayWork.legacyScan_erases', 'ReplayWork.pqScan_erases', 'ReplayWork.oldScan_erases',
    'ReplayWork.result_eq', 'ReplayWork.bound',
    'LocalRoute.attempt_bound', 'LocalRoute.prescribed_bound', 'LocalRoute.replacement_bound')] + [
    PREFIX + 'Coins.sign_unshared'] + ['Zcash.Runtime.' + n for n in (
    'NU8PQDiagnosis.diagnosisAdvances_bound', 'NU8PQDiagnosis.diagnosed_refines', 'NU8PQDiagnosis.diagnosis_replay',
    'NU8ScriptDrive.Trace.erases', 'NU8ScriptDrive.legacy_visit', 'NU8ScriptDrive.old_visit',
    'NU8LegacyWork.LegacyLoop.erases', 'NU8LegacyWork.OldLoop.erases', 'NU8LegacyWork.legacy_bound',
    'NU8LegacyWork.old_bound', 'NU8LegacyReplies.legacy_records', 'NU8LegacyReplies.old_replies',
    'NU8LegacyRetention.legacy_bound', 'NU8LegacyRetention.old_bound', 'NU8PQRetention.bound',
    'NU8PQDrive.driveRun_result', 'NU8PQDrive.driveRun_pending', 'NU8PQDrive.drive_identity_mismatch',
    'NU8PQDrive.diagnosisEvents_bound', 'NU8PQDrive.diagnosisCost_bound', 'NU8PQWork.bound', 'NU8PQReplies.records',
    'NU8DriverWork.modern_erases', 'NU8DriverWork.drivers_erases', 'NU8DriverWork.collect_erases',
    'NU8DriverWork.authorization_erases', 'NU8DriverWork.post_erases', 'NU8DriverWork.total_entries',
    'NU8DriverReplies.post_bound', 'NU8ExecutionWork.outcome_eq', 'NU8ExecutionWork.source_at_demand',
    'NU8ExecutionWork.attempt_bound', 'NU8ExecutionWork.branch_bound', 'NU8ExecutionWork.replacement_bound',
    'NU8Compact.render_le', 'NU8Framing.retain_prefix', 'NU8Framing.source_packed', 'NU8Framing.refused',
    'NU8ResourceTransport.requests_of_project', 'NU8ResourceTransport.Selected.mono',
    'NU8ResourceTransport.deliver', 'NU8ResourceTransport.sufficient')]

# An application with the precise public interface rejects extra premises,
# including hidden answer, fit, result or validation-success arguments.
INTERFACE = '''
namespace DownstreamResourceAudit
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical
example {m s g raw i build} (d : Resources.Domain m s g raw i)
    (source : SourceReplies.Source m (scope s g raw) (i.retained s) build)
    (config : Configured s) (active : s.profile.consensus.activations.nu8.getD 0 ≤ s.height + 1)
    (generation : g < 2 ^ 64) (prior : Fidelity m s)
    (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen s.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (eligible : Header.Eligible (scope s g raw) i.block) :
    ∃ trees mmr plan answers, SourceHistory.Canonical m s g raw i trees mmr ∧
      ∀ b : Backend Id, b.build = build →
        Realizes m (scope s g raw) (i.fill trees mmr) plan answers b →
        ScopedProgress m (scope s g raw) (i.fill trees mmr) b answers :=
  Resources.sufficient d source config active generation prior initialS initialM eligible
example {m b q src} (d : Resources.Attempt.Domain m b q src) :
    (Resources.Attempt.run m.sha b q).result = validateM (m := Id) b q ∧
    ∀ axis, (Resources.Attempt.run m.sha b q).spent axis ≤ Resources.Attempt.budget m.sha q src axis :=
  Resources.Attempt.attempt_bound d
example {m} {v : Resources.Replacement.Host m} {s key parents}
    (d : Resources.Replacement.Sources v s key parents) :
    (Resources.Replacement.execute v s key).1 = Selection.publishM v.validators s key ∧
    ∀ axis, (Resources.Replacement.execute v s key).2 axis ≤ Resources.Replacement.ceiling v s key parents axis :=
  Resources.Replacement.replacement_bound d
example {m b q src w} (d : Resources.Attempt.Domain m b q src) (t : Resources.LocalRoute.Trace m b q w) :
    (Resources.Attempt.run m.sha b q).result = validateM (m := Id) b q ∧
    Resources.Attempt.Below (Resources.Attempt.run m.sha b q).spent (Resources.Attempt.budget m.sha q src) ∧
    Resources.Collector.Below (Resources.LocalRoute.spent q w) (Resources.LocalRoute.budget q src) :=
  Resources.LocalRoute.attempt_bound d t
open Zcash.Runtime
example {u m b q src} (d : Resources.Attempt.Domain m b q src) (link : NU8ExecutionWork.Linked u m b q) :
    (Resources.Attempt.run m.sha b q).result = validateM (m := Id) b q ∧
    Resources.Attempt.Below (Resources.Attempt.run m.sha b q).spent (Resources.Attempt.budget m.sha q src) ∧
    ∃ n, NU8ExecutionWork.Run u m b q n ∧ NU8ExecutionWork.Below n (NU8ExecutionWork.budget m q src) :=
  NU8ExecutionWork.attempt_bound d link
example {m us} {v : Resources.Replacement.Host m} {s key parents}
    (source : Resources.Replacement.Sources v s key parents) (link : NU8ExecutionWork.LinkedSuffix us v s key) :
    (Resources.Replacement.execute v s key).1 = Selection.publishM v.validators s key ∧
    Resources.Attempt.Below (Resources.Replacement.execute v s key).2 (Resources.Replacement.ceiling v s key parents) ∧
    ∃ n, NU8ExecutionWork.Suffix us v s key n ∧ NU8ExecutionWork.Below n (NU8ExecutionWork.suffixLimit m s key parents) :=
  NU8ExecutionWork.replacement_bound source link
example (prim : Zcash.Pools.Transparent.Script.VM.Primitives) (p : NU8Acceptance.Providers)
    (assoc : NU8LegacyWork.Associated p.scripts.legacy) (session log c w s) :
    ∃ n, (NU8DriverWork.post prim p session log c w).spent s n ∧ NU8CostIO.Below n (NU8DriverWork.total c.prepared) ∧
      n (.entries .authorize) = NU8DriverReplies.authorizationEntries p session log c w.plan s :=
  NU8DriverReplies.post_bound prim p assoc session log c w s
#print NU8ExecutionWork.Linked
#print NU8ExecutionWork.Run
#print NU8ExecutionWork.Connected
#print NU8ExecutionWork.LinkedSuffix
#print NU8ExecutionWork.budget
#print NU8LegacyWork.Associated
#print NU8CostIO.Axis
#print Resources.PreparationWork.Axis
#print Resources.PreflightWork.Unit
#print Resources.LocalRoute.Trace
#print Resources.Collector.Collected
#print Resources.LocalRoute.replacement_bound
#print Zcash.Runtime.NU8ResourceTransport.Selected
#print Zcash.Runtime.NU8ResourceTransport.Available
#print Zcash.Runtime.NU8ResourceTransport.sufficient
#print Resources.Attempt.UnitOfWork
#print Resources.Attempt.Domain
#print Resources.Attempt.Aligned
#print Resources.Attempt.budget
#print Resources.Replacement.Evolves
#print Resources.Replacement.Sources
#print Resources.Replacement.ceiling
#print Resources.Domain
#print Resources.Capacity.Frame
#print Resources.Capacity.Original
#print Resources.ResolutionCost.Read
#print Resources.ResolutionCost.Signing
#print Resources.ResolutionCost.SourceResolution
#print Resources.Projections
#print Resources.sufficient
end DownstreamResourceAudit
'''


def audit(out):
    out.mkdir(parents=True, exist_ok=False)
    env = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT')}
    env['LEAN_NUM_THREADS'] = '2'
    with (out / 'Build.log').open('wb') as log:
        subprocess.run(['lake', 'build', *MODULES, 'Zcash.Meta.CompilerLowering'], check=True,
                       cwd=ROOT / 'lean', env=env, stdout=log, stderr=subprocess.STDOUT)
    before = inventory(MODULES)
    (out / 'inventory.json').write_text(json.dumps(before, sort_keys=True, indent=2) + '\n')
    body_roots = [RES + n for n in ('select', 'Capacity.select', 'ResolutionCost.scratch', 'Hash.Attempts.run',
                                    'Bonsai.countedVerify', 'SelectionCost.publish', 'Attempt.run', 'Replacement.execute',
                                    'Attempt.budget', 'Replacement.ceiling', 'Transport.checkWidths')]
    body_roots.extend([PREFIX + 'Coins.sign', 'Zcash.Runtime.NU8Acceptance.run', 'Zcash.Runtime.NU8Selection.run'])
    body_roots.extend([RES + 'PreparationWork.run', 'Zcash.Runtime.NU8DriverWork.post',
                       'Zcash.Runtime.NU8ExecutionWork.Run', 'Zcash.Runtime.NU8ExecutionWork.Suffix'])
    checks = ''.join(f'  safeBodies env `{name}\n' for name in body_roots)
    checks += f'  requireBody env `{PREFIX}Coins.sign [`{PREFIX}Coins.signCached, `Zcash.Transaction.Digest.V7.Build.sign]\n'
    checks += f'  requireBody env `Zcash.Runtime.NU8Acceptance.run [`{PREFIX}Acceptance.validateM, `{PREFIX}Coins.sign]\n'
    checks += f'  requireBody env `Zcash.Runtime.NU8Selection.run [`{PREFIX}Selection.publishM, `{PREFIX}Acceptance.validateM]\n'
    checks += f'  requireBody env `{RES}Attempt.run [`{RES}ResolutionRoute.run, `{RES}TreeRoute.run, `{RES}HistoryRoute.run, `{PREFIX}Acceptance.authorize]\n'
    checks += f'  requireBody env `{RES}Replacement.execute [`{RES}Attempt.run, `{RES}Nomination.run, `{PREFIX}Selection.checkM, `{PREFIX}Selection.finish]\n'
    checks += '  requireBody env `Zcash.Runtime.NU8Acceptance.run [`Zcash.Runtime.NU8OldScript.collect, `Zcash.Validation.Historical.ScriptDigest.messageM, `Zcash.Runtime.NU8PolicyProviders.scriptFailure]\n'
    checks += f'  requireBody env `{RES}Attempt.run [`{RES}SourceWalk.run]\n'
    checks += f'  requireBody env `{RES}PreparationWork.run [`{RES}PreflightWork.run, `{RES}BlockRoots.build, `{RES}FrameRoots.request, `{RES}FrameRoots.loaded, `{RES}LookupWork.run, `{RES}SigningWork.scan]\n'
    checks += '  requireBody env `Zcash.Runtime.NU8DriverWork.post [`Zcash.Runtime.V7LegacyProbe.collect, `Zcash.Runtime.V7PQ.collect, `Zcash.Runtime.NU8OldScript.collect, `Zcash.Runtime.NU8DriverWork.authorization, `Zcash.Runtime.NU8CostIO.Action.collecting]\n'
    checks += f'  requireBody env `Zcash.Runtime.NU8ExecutionWork.Suffix [`Zcash.Runtime.NU8ExecutionWork.Run, `Zcash.Runtime.NU8DriverWork.post, `{RES}PreparationWork.run, `{PREFIX}Selection.checkM]\n'
    checks += '  requireBody env `Zcash.Runtime.NU8MixedShieldedWire.runWithTrace [`Zcash.Runtime.NU8MixedShieldedWire.schema, `Zcash.Runtime.NU8Framing.pack]\n'
    for role in ('V7LegacyProbe', 'V7PQ', 'NU8OldScript'):
        checks += f'  requireBody env `Zcash.Runtime.{role}.collect [`Zcash.Runtime.NU8Framing.retain]\n'
    source = audit_source(MODULES, ROOTS, False) + '\nnamespace AcceptanceAudit\nopen Lean Elab Command\n' + (
        'set_option maxHeartbeats 3000000 in\nrun_cmd do\n  let env ← getEnv\n' + checks + 'end AcceptanceAudit\n')
    if invoke(source, out / 'Private.lean', env):
        raise ValueError('private body, substitution or axiom audit; see Private.log')
    public = ''.join('import ' + MODULES[i] + '\n' for i in (0, 2, 4))
    if invoke('module\n' + public + INTERFACE, out / 'Downstream.lean', env):
        raise ValueError('public source interface audit; see Downstream.log')
    if inventory(MODULES) != before:
        raise ValueError('module closure changed during audit')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out', type=Path)
    audit(parser.parse_args().out.resolve())
