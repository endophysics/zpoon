#!/usr/bin/env python3
"""Audit the opt-in NU8 selector after its modules have been built.

The detached verifier checks the recorded evidence and its source closure; it
is not an independent replay of Lean or authentication of the evidence.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

import nu8_acceptance_audit as base
from lean_artifacts import module_files, require_package
from mutation_module_closure import Closure

ROOT = Path(__file__).resolve().parents[1]
PREFIX = 'Zcash.Experimental.NU8.Selection.'
RUNTIME = 'Zcash.Runtime.NU8Selection.'
MODULES = ['Zcash.Experimental.NU8.Selection', 'Zcash.Runtime.NU8SelectionMain']
ROOTS = [PREFIX + x for x in (
    'greatest', 'source_greatest', 'publication', 'supply', 'audit_independent', 'checked_publication',
    'issued', 'advance', 'staged_step', 'Valid.inputs', 'Valid.certified', 'SourceTotal.unique',
    'replacement_cost', 'within_capacity_iff',
    'SourceTotal.positive', 'route_old', 'route_new', 'Matches.modern', 'Provenance.readback',
    'Registry.Sound.complete', 'Registry.retry_after_deferral', 'Registry.reorder',
    'managed_start', 'Managed.afterReceive', 'Managed.afterConfigure', 'Managed.afterAttempt',
    'Managed.afterPublish', 'Managed.afterDetach', 'Managed.incumbent', 'Managed.non_decreasing',
    'Atomic.publication', 'Atomic.refused', 'Atomic.stale_owner', 'Atomic.attempt_retired', 'Atomic.detach_success')]
PROOFS = {
    'checked_publication': ['publication', 'source_greatest', 'staged_refines', 'Certified.provenance'],
    'publication': ['Atomic.publication', 'greatest', 'Valid.inputs'],
    'greatest': ['Valid.certified', 'SourceTotal.unique', 'Registry.eligible_iff'],
    'Valid.certified': ['advance', 'issued'],
    'advance': ['route_old', 'route_new', 'Contribution.positive'],
    'staged_refines': ['staged_step'],
    'Managed.afterPublish': ['Atomic.publication', 'Atomic.refused', 'Atomic.preserved'],
    'Managed.non_decreasing': ['Managed.incumbent', 'Registry.winner_best'],
}
EXEC = [PREFIX + x for x in ('checkM', 'completeM', 'plan', 'publishM', 'switchM', 'Ticket.withinCapacity')]
PATHS = {
    'main': [RUNTIME + 'run'],
    RUNTIME + 'run': [RUNTIME + 'runWith'],
    RUNTIME + 'runWith': [PREFIX + x for x in ('receive', 'completeM', 'plan', 'publishM', 'detach', 'audit')] + [
        'Zcash.Runtime.NU8Prefix.replayTo', 'Zcash.Runtime.NU8Acceptance.attempt',
        'Zcash.Experimental.NU8.Acceptance.Digest.send', 'Zcash.Experimental.NU8.Acceptance.Digest.sha',
        'Zcash.Primitives.Sha256.hash', 'Zcash.Primitives.Sha256.Fips.Fast.sha256',
        'Zcash.Runtime.Historical.Frames.Reader.readFrame', 'Zcash.Runtime.Historical.NoteTree.Supervision.confirm',
        'Zcash.Runtime.Historical.NoteTree.terminalTail', 'Zcash.Runtime.Historical.NoteTree.pendingControl',
        PREFIX + 'Ticket.withinCapacity', PREFIX + 'Ticket.required',
        'Zcash.Runtime.Historical.BranchProbe.attemptWith', 'Zcash.Chain.Historical.Branch.validateM',
        'Zcash.Runtime.NU8ProtocolSinsemilla.historical',
        'Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.validateM',
        'Zcash.Experimental.NU8.Acceptance.validateM', 'Zcash.Experimental.NU8.Acceptance.Deployment.select',
        'Zcash.Chain.Historical.Selection.choose', 'Zcash.Chain.Retained.switchM',
        'Zcash.Chain.Retained.rebuildM', 'Zcash.Chain.Retained.settle',
        'Zcash.Experimental.NU8.Economics.finish', 'Zcash.Experimental.NU8.Acceptance.Header.complete'],
    'Zcash.Runtime.Historical.BranchProbe.attemptWith': ['Zcash.Chain.Historical.Branch.validateM'],
    'Zcash.Runtime.NU8ProtocolSinsemilla.historical': [
        'Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.withHistoricalExchange'],
    PREFIX + 'completeM': [PREFIX + 'checkedAt', PREFIX + 'checkM', PREFIX + 'install'],
    PREFIX + 'publishM': [PREFIX + 'nominate', PREFIX + 'ticket', PREFIX + 'switchM', PREFIX + 'finish'],
    PREFIX + 'switchM': [PREFIX + 'rewind', PREFIX + 'rebuildM', PREFIX + 'settle'],
    PREFIX + 'rebuildM': [PREFIX + 'checkM', PREFIX + 'install'],
    PREFIX + 'checkM': [PREFIX + 'route', PREFIX + 'historicalParent', PREFIX + 'modernScope',
                        'Zcash.Chain.Historical.Branch.install', PREFIX + 'extend'],
}
FILES = ['KernelAudit.lean', 'KernelAudit.log', 'Public.lean', 'Public.log',
         'Stable0.lean', 'Stable0.log', 'Stable1.lean', 'Stable1.log',
         'Sealed.lean', 'Sealed.log', 'inventory.json']


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def inventory(root):
    require_package(root / 'lean')
    closure = Closure(root, MODULES, None, package_audit=True)
    return {m: {'source': closure.sources[m], 'artifacts': {
        role: digest(root / 'lean/.lake/build/lib/lean' / path) for role, path in
        module_files(Path(m.replace('.', '/') + '.olean')).items()}}
        for m in closure.order}


def kernel_source(root):
    # Reuse the acceptance audit's private-body traversal and substitution checks.
    old_root = base.ROOT
    try:
        base.ROOT = root
        text = base.audit_source(MODULES, ROOTS, False)
    finally:
        base.ROOT = old_root
    text = text[:text.index('\nrun_cmd do\n')]
    checks = ''.join('  requireBody env `' + name + ' [' +
                     ', '.join('`' + d for d in deps) + ']\n'
                     for name, deps in PATHS.items())
    checks += ''.join('  requireDirect env `' + PREFIX + n + ' [' +
                      ', '.join('`' + PREFIX + d for d in deps) + ']\n'
                      for n, deps in PROOFS.items())
    names = ', '.join('`' + n for n in ROOTS)
    executable = ', '.join('`' + n for n in ['main', RUNTIME + 'runWith'] + EXEC)
    return text + '''
-- A dependency omission and an implemented_by substitution must both be caught.
def missingDependency : Nat := 0
def replacement : Nat := 1
@[implemented_by replacement] def substituted : Nat := 0
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let expected := `Zcash.Experimental.NU8.Selection.publishM
  let good := (bodyClosure env `main).toList.map visible
  let bad := (bodyClosure env ``AcceptanceAudit.missingDependency).toList.map visible
  unless good.contains expected do throwError "dependency control baseline omits publishM"
  if bad.contains expected then throwError "dependency omission control survived"
  IO.println "CONTROL missing publication dependency rejected"
  unless (Compiler.getImplementedBy? env ``AcceptanceAudit.substituted).isSome do
    throwError "implemented_by control was not detected"
  IO.println "CONTROL implemented_by substitution rejected"
  for root in [''' + names + '''] do
    let some (.thmInfo info) := env.find? root | throwError "not a theorem: {root}"
    logInfo m!"STATEMENT {root} {info.type.hash}: {info.type}"
    let axioms ← collectAxioms root
    for ax in axioms do
      unless [``Classical.choice, ``propext, ``Quot.sound].contains ax do
        throwError "{root} has unexpected axiom {ax}"
    IO.println s!"AXIOMS {root}: {repr axioms}"
''' + checks + '''  for root in [''' + executable + '''] do
    safeBodies env root
end AcceptanceAudit
'''


def sources(root):
    result = {'KernelAudit.lean': kernel_source(root),
              'Public.lean': base.facade_source('Zcash.Experimental.NU8.Selection', ROOTS),
              'Sealed.lean': base.facade_source('Zcash.Experimental.NU8.Selection', [PREFIX + 'Checked.mk'])}
    for i, facade in enumerate(('Zcash', 'Zcash.Experimental.NU8')):
        result[f'Stable{i}.lean'] = base.facade_source(facade, [PREFIX + 'greatest'])
    return result


def verify(root: Path, evidence: Path):
    """Verify evidence hashes, source closure, generated probes and recorded outcomes.

    Compiled artifacts may be absent from a detached source tree. Their recorded
    hashes identify the producer's artifact group; they are not revalidated here.
    """
    root, evidence = Path(root).resolve(), Path(evidence).resolve()
    manifest = json.loads((evidence / 'manifest.json').read_text())
    if set(manifest) != {'schema', 'files'} or manifest['schema'] != 1 or set(manifest['files']) != set(FILES):
        raise ValueError('invalid audit manifest')
    for name in FILES:
        p = evidence / name
        if p.is_symlink() or not p.is_file() or digest(p) != manifest['files'][name]:
            raise ValueError('missing or changed evidence: ' + name)
    for name, expected in sources(root).items():
        if (evidence / name).read_text() != expected:
            raise ValueError('changed generated audit: ' + name)
    recorded = json.loads((evidence / 'inventory.json').read_text())
    closure = Closure(root, MODULES, None, package_audit=True)
    if set(recorded) != set(closure.order):
        raise ValueError('module inventory mismatch')
    roles = set(module_files(Path('X.olean')))
    for module in closure.order:
        item = recorded[module]
        if set(item) != {'source', 'artifacts'} or item['source'] != closure.sources[module] or set(item['artifacts']) != roles:
            raise ValueError('source or artifact inventory mismatch: ' + module)
        if any(len(h) != 64 or any(c not in '0123456789abcdef' for c in h) for h in item['artifacts'].values()):
            raise ValueError('invalid artifact hash: ' + module)
    log = (evidence / 'KernelAudit.log').read_text()
    markers = ['CONTROL missing publication dependency rejected', 'CONTROL implemented_by substitution rejected']
    markers += ['AXIOMS ' + n + ':' for n in ROOTS] + ['STATEMENT ' + n + ' ' for n in ROOTS]
    markers += ['DIRECT ' + PREFIX + n + ' -> ' + PREFIX + d for n, deps in PROOFS.items() for d in deps]
    markers += ['PATH ' + n + ' -> ' + d for n, deps in PATHS.items() for d in deps]
    markers += ['BODIES ' + n + ' no unreviewed substitution or sorry in project closure' for n in ['main', RUNTIME + 'runWith'] + EXEC]
    if any(m not in log for m in markers):
        raise ValueError('incomplete kernel audit log')
    for name, symbol in [('Stable0', PREFIX + 'greatest'), ('Stable1', PREFIX + 'greatest'), ('Sealed', PREFIX + 'Checked.mk')]:
        diagnostic = (evidence / (name + '.log')).read_text().lower()
        if symbol.lower() not in diagnostic or not any(x in diagnostic for x in ('unknown constant', 'unknown identifier', 'private')):
            raise ValueError('unrelated negative probe failure: ' + name)
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True, help='fresh directory outside the source tree')
    args = parser.parse_args()
    output = args.output.absolute()
    if output != output.resolve() or output.is_relative_to(ROOT):
        parser.error('output must be a direct path outside the source tree')
    output.mkdir(parents=True, exist_ok=False)
    env = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT')}
    env['LEAN_NUM_THREADS'] = '3'
    try:
        before = inventory(ROOT)
        (output / 'inventory.json').write_text(json.dumps(before, sort_keys=True, indent=2) + '\n')
        for name, source in sources(ROOT).items():
            status = base.invoke(source, output / name, env)
            if (status == 0) != (name in ('KernelAudit.lean', 'Public.lean')):
                raise ValueError('unexpected Lean outcome: ' + name)
        if inventory(ROOT) != before:
            raise ValueError('source or module artifacts changed during audit')
        manifest = {'schema': 1, 'files': {name: digest(output / name) for name in FILES}}
        (output / 'manifest.json').write_text(json.dumps(manifest, sort_keys=True, indent=2) + '\n')
        verify(ROOT, output)
        print('Selection kernel audit passed: ' + str(output))
        return 0
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        print('audit failed: ' + str(exc), file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
