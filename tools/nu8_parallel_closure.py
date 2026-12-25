"""Read the closure capsule and the separately selected, unmodified original archive."""
import argparse
import json
from pathlib import Path

from nu8_acceptance_exact import exact
from nu8_acceptance_identity import info
import nu8_parallel_audit as audit
import nu8_parallel_counterexample as counterexample
from nu8_parallel_fault_review import ONE_SHOT
from nu8_parallel_schedule import EvidenceError
import nu8_parallel_precedence as probe
import nu8_parallel_review as review
from review_transport import digest, load, require

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = 'nu8-parallel-closure-v1'
CHECKPOINT = '0cf984282a80ab62ab80b5613916c1970af2eca7'
CONTRACT = '5ba46efd7de640db5d477b6096ff4f778b10a78f715b86822100d8d7e2f44aff'


# These files changed only in the detached reader. Authenticate the exact
# issued versions too; they remain part of the unmodified build selection.
ISSUED = {
    'tools/nu8_parallel_closure.py': '7d9ebc92964c7dab3d02584cdc4c8bd8b3b7a1c2fd026bb7c83dece4493f3ff7',
    'tools/nu8_parallel_counterexample.py': '42cbbdb8e46325a483d0456dde4c132a7f64e08bd11d9c2e687c234d875dd4f0',
    'tools/nu8_parallel_fault_review.py': 'c609dd6483cb7d76a9032815b5724e00dd2e0cbe5fedb05aa3bc9ca209e3c30f',
    'tools/nu8_parallel_precedence.py': probe.ISSUED_PROBE,
    'tools/nu8_parallel_schedule.py': 'd08651aaf1f9e17f64320a022c8835e4025403468bee655638d933fc0809d949',
}


def audit_receipt(folder, source):
    report = review._audit(folder, source, audit.ROOTS, audit.PATHS)
    rows = (folder / 'KernelAudit.log').read_text().splitlines()
    for root, deps in audit.DIRECT.items():
        for dep in deps:
            require(f'DIRECT {root} -> {dep}' in rows, f'missing proof edge {root} -> {dep}')
    for dep in audit.PATHS:
        if dep.startswith(audit.RUNTIME) or dep.endswith('collectWith'):
            require(f'PATH {audit.RUNTIME}IO.execute -> {dep}' in rows, 'missing entered collector path: ' + dep)
    report['directProofEdges'] = sum(map(len, audit.DIRECT.values()))
    return report


def issuance(evidence, inputs, source):
    bindings = load(evidence / 'build.json')
    for name, pin in bindings['sources'].items():
        exact(info(source / name), pin, 'issued repaired source: ' + name)
    exact(digest(source / 'requirements/current-contract.json'), CONTRACT, 'changed selected contract')
    exact((source / 'lean/lean-toolchain').read_text().strip(), bindings['toolchain'], 'Lean toolchain')
    binaries = bindings['workers']
    exact(set(binaries), {'nu8_acceptance', 'nu8_transport_worker', 'nu8_parallel_faults', 'nu8_parallel_scripts'},
          'worker inventory')
    issued = load(evidence / 'precedence/identity.json')
    exact(issued['sources'], {name: bindings['sources'][name]['sha256'] for name in issued['sources']},
          'precedence issuer and build selection')
    programs = issued['realization']
    exact([binaries['nu8_acceptance'], binaries['nu8_parallel_faults']],
          [programs['worker'], programs['vm-worker']], 'compiled precedence lanes')
    require(programs['worker'] != load(evidence / 'reviewed/identity.json')['worker'], 'same reviewed and fixed client')
    transport = evidence / 'transport'
    expected = {name: programs[key]['sha256'] for key, name in zip(probe.NATIVE,
        ('sha256-batch', 'blake2b256-batch', 'historical-canopy-reference', 'bonsai-native', 'shielded-native'), strict=True)}
    expected.update({role: binaries[role]['sha256'] for role in ('nu8_acceptance', 'nu8_transport_worker')})
    for file in (inputs / 'Prefix-complete/initialize.jsonl', inputs / 'Prefix-complete/advance.jsonl',
                 source / 'fixtures/nu8-acceptance/suffix.json', transport / 'provider'):
        expected[file.name] = digest(file)
    worker = load(transport / 'identity.json')
    header = load(transport / 'header-identity.json')
    actual = worker['sha256']
    exact(len(actual), len(expected), 'unique transport roles')
    exact({Path(p).name: h for p, h in actual.items()}, expected, 'transport realizations and sources')
    exact(header['sha256'], {header['command'][1]: digest(transport / 'header-provider')}, 'header fault provider')
    exact(worker['command'][1:4], ['--parallel', '2', '--legacy-h600'], 'transport route')
    exact(header['command'][2:], ['header-timeout', *worker['command'][1:]], 'header route')
    for name in ONE_SHOT:
        exact(load(transport / f'bounded-{name}.command.json'),
              [*header['command'][:2], name, *worker['command'][1:]], name + ': bounded control')
    for path in ('tools/nu8_transport_exchange.py', 'tools/nu8_recovery_exchange.py', 'tests/nu8-acceptance/Transport.py'):
        require(digest(source / path) + '  ' + path in (evidence / 'logs/darwin-transport.log').read_text(),
                'retirement source: ' + path)
    return programs


def checked(prior, root):
    old = review.checked(prior, probe.PRIOR)
    source, evidence = root / 'source', root / 'evidence'
    inputs = prior / 'evidence/inputs'
    programs = issuance(evidence, inputs, source)
    baseline = counterexample.check(prior, evidence / 'reviewed')
    cases = probe.check(prior, evidence / 'precedence')
    exact(load(evidence / 'precedence/comparison.json'), cases, 'precedence case index')
    fresh = review._transport(evidence / 'transport', inputs)
    review._fault_pool(evidence / 'faults', inputs)
    corpus = prior / 'evidence/legacy.jsonl'
    exact(load(evidence / 'scripts/report.json')['legacyRequests'], digest(corpus), 'VM request source')
    vm = review._vectors(evidence / 'scripts', corpus, programs)
    return {'retained': old, 'reviewedRebuild': baseline, 'repaired': {
        'audit': audit_receipt(evidence / 'audit', source), 'precedence': cases,
        'faults': fresh, 'poolContinuation': 'H601', 'vectors': vm}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bundle', type=Path)
    parser.add_argument('--prior', type=Path, required=True)
    parser.add_argument('--manifest-sha256', required=True)
    args = parser.parse_args()
    root = args.bundle.resolve()
    descriptor = review.authenticate(root, args.manifest_sha256)
    exact([descriptor['schema'], descriptor['prior'], descriptor['checkpoint']],
          [SCHEMA, probe.PRIOR, CHECKPOINT], 'closure selection')
    # The detached process runs trusted code, never imports from the prior archive.
    for name, pin in descriptor['files'].items():
        if name.startswith('source/tools/') and name.endswith('.py'):
            path = Path(name).relative_to('source')
            if pin['sha256'] != ISSUED.get(str(path)):
                exact(info(ROOT / path), pin, 'selected reader: ' + name)
    try:
        result = checked(args.prior.resolve(), root)
    except EvidenceError as exc:
        parser.exit(1, json.dumps({'stage': exc.stage, 'error': str(exc)}) + '\n')
    exact(load(root / 'checked.json'), result, 'derived evidence index')
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
