"""Check compiled source, private call paths, axiom closure and runtime substitutions."""
import argparse
import os
from pathlib import Path

import nu8_acceptance_audit as base
from nu8_acceptance_identity import dump, info
from review_transport import require

PARALLEL = 'Zcash.Experimental.NU8.Parallel.'
RUNTIME = 'Zcash.Runtime.NU8Parallel'
BATCH = PARALLEL + 'SpendBatch.'
MODULES = [RUNTIME + 'Cost', PARALLEL + 'SpendBatch', 'Zcash.Runtime.NU8SelectionMain']
ROOTS = [PARALLEL + 'Plan.' + name for name in (
    'at_exact', 'at_absent', 'distinct_slots', 'coverage_of_begin', 'Coverage.original_at',
    'Coverage.legacy_source', 'Coverage.pq_source', 'Coverage.old_source', 'Coverage.shielded_source',
    'Coverage.recovery_task_source')]
ROOTS += [RUNTIME + name for name in (
    'Pool.wave', 'Pool.retired', 'VM.legacyContinuation', 'VM.oldContinuation', 'VM.pqContinuation',
    'Results.Completed.exact', 'Results.Completed.physical', 'Results.vm_prefix', 'Refinement.reconstruction',
    'Refinement.equivalent', 'Refinement.branch', 'Refinement.replacement', 'IO.serial_execution',
    'IO.captured', 'IO.run_view', 'IO.accepted', 'Cost.physical', 'Cost.response_bound', 'Cost.private_prefix', 'Cost.attempt')]
ROOTS += [BATCH + name for name in (
    'Group.v7_origin', 'Group.member_indices', 'Group.calls', 'Group.different_generations',
    'Execution.strict_equivalent', 'Execution.accepted_v7_member', 'Execution.source_call_bounds',
    'Run.conditional_negative_fallback', 'Run.conditional_negative_quota')]
PATHS = ['Zcash.Runtime.NU8Acceptance.collectWith', 'Zcash.Runtime.NU8Acceptance.schedule',
         'Zcash.Runtime.NU8Transparent.collect', 'Zcash.Runtime.NU8MixedShieldedWire.collectWithTrace',
         'Zcash.Experimental.NU8.Acceptance.validateM', 'Zcash.Experimental.NU8.Acceptance.authorize',
         PARALLEL + 'Plan.ofPrepared', RUNTIME + 'Pool.run', RUNTIME + 'VM.collect', RUNTIME + 'Wire.shielded',
         RUNTIME + 'Wire.recovery', 'Zcash.Runtime.NU8Recovery.collect']


# Immutable readback contract for the first distribution. Do not relabel
# its inventory as the elaboration of a later runtime proof.
REVIEWED_ROOTS, REVIEWED_PATHS = tuple(ROOTS), tuple(PATHS)
ROOTS = [r for r in REVIEWED_ROOTS if r not in {RUNTIME + 'Refinement.reconstruction', RUNTIME + 'Cost.response_bound'}]
ROOTS += [RUNTIME + name for name in (
    'Dispatch.run_records', 'Dispatch.Issued.exact_width', 'Dispatch.Joined.exact_count',
    'Dispatch.Executed.summarize', 'Dispatch.Summary.unique', 'Dispatch.Flagged.at_index',
    'Dispatch.Mutation.omitted_rejected', 'Pool.run_records', 'Pool.run_with_ledger',
    'Results.from_dispatch', 'Results.Completed.serial_prefix', 'Results.entry_marked', 'Results.entry_value',
    'Serial.serial', 'ScriptIO.collect', 'WireIO.reference', 'WireIO.scheduled', 'WireIO.response_bound',
    'RecoveryIO.reference', 'RecoveryIO.scheduled', 'IO.schedule_execution', 'IO.reconstruction',
    'Visits.issue', 'Visits.legacy', 'Visits.pq', 'Visits.old', 'Visits.Issued.bound',
    'Cost.record_erases', 'Cost.failing_edge')]
PATHS = [*REVIEWED_PATHS, 'Zcash.Runtime.NU8MixedShieldedWire.process',
         'Zcash.Runtime.NU8MixedShieldedWire.frames', 'Zcash.Runtime.NU8MixedShieldedWire.evidence']
PATHS += [RUNTIME + name for name in ('Dispatch.run', 'Dispatch.issue', 'Dispatch.drain', 'Pool.launch',
                                    'Pool.perform', 'Wire.stream', 'Wire.fetch', 'VM.invoke', 'VM.entry')]
DIRECT = {RUNTIME + root: [RUNTIME + dep for dep in deps] for root, deps in {
    'IO.accepted': ['IO.run_view', 'Refinement.accepted_source'],
    'IO.run_view': ['IO.reconstruction'],
    'IO.reconstruction': ['IO.reconstruct'],
    'Refinement.equivalent': ['Refinement.validation'],
    'Results.from_dispatch': ['Pool.run_with_ledger'],
    'Pool.run_with_ledger': ['Pool.run_records', 'Dispatch.Executed.summarize'],
    'WireIO.scheduled': ['Results.from_dispatch', 'WireIO.joined_bytes'],
    'WireIO.reference': ['WireIO.reference_frames'],
    'ScriptIO.collect': ['ScriptIO.reduction'],
    'Cost.physical': ['IO.reconstruction', 'Visits.issue', 'WireIO.response_bound'],
    'Cost.attempt': ['Cost.physical', 'IO.run_view'],
    'Cost.private_prefix': ['Cost.record_erases', 'IO.run_view'],
}.items()}
DIRECT[BATCH + 'Execution.accepted_v7_member'] = [BATCH + 'Run.accepted_members', BATCH + 'Group.v7_origin']


def kernel():
    text = base.audit_source(MODULES, ROOTS, False)
    prefix, end, tail = text.partition('\nend AcceptanceAudit\n')
    require(end and not tail, 'changed acceptance audit envelope')
    checks = {
        'Zcash.Runtime.NU8Acceptance.run': PATHS,
        'main': PATHS + ['Zcash.Experimental.NU8.Selection.publishM'],
        RUNTIME + 'IO.execute': [p for p in PATHS if p.startswith(RUNTIME) or p.endswith('collectWith')],
    }
    for kind, group in [('requireBody', checks), ('requireDirect', DIRECT)]:
        for name, targets in group.items():
            prefix += f'\n  {kind} env `{name} [' + ', '.join(map(base.lean_name, targets)) + ']'
    prefix += '\n  for root in [`main, `Zcash.Runtime.NU8Acceptance.run, `' + BATCH + 'Aggregate.next] do\n    safeBodies env root'
    return prefix.replace('set_option maxHeartbeats 1000000 in', 'set_option maxHeartbeats 6000000 in') + end


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    output = parser.parse_args().output.resolve()
    require(not output.is_relative_to(base.ROOT), 'use external audit directory')
    output.mkdir(parents=True, exist_ok=False)
    env = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT')}
    inventory = base.inventory(MODULES)
    dump(output / 'inventory.json', inventory)
    require(base.invoke(kernel(), output / 'KernelAudit.lean', env) == 0, 'inspect KernelAudit.log')
    log = (output / 'KernelAudit.log').read_text()
    for root in ROOTS:
        require(f'AXIOMS {root} standard allowlist only' in log, 'missing theorem audit: ' + root)
    require(base.inventory(MODULES) == inventory, 'artifacts changed under audit')
    dump(output / 'manifest.json', {p.name: info(p) for p in output.iterdir()})
    print(f'{len(ROOTS)} roots; {len(inventory)} complete project module groups; both production routes')


if __name__ == '__main__':
    main()
