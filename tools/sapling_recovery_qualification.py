"""Original-byte Sapling recovery, with the same schedule for capture and cold review."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import shutil
import sys

import branch_sessions as branch
import sapling_recovery_build as build
import sapling_recovery_native as native
from sapling_recovery_source import checkout, reader_identity
import sapling_recovery_sessions as sessions
import sapling_recovery_mutations as mutations
from historical_v5_bytes import _strict_equal as equal
from integrity import read_contract
from observations import identity, source_closure
from qualification import MANDATORY_CASES, parse_unittest_count, run_unittest_controls
from review_transport import digest, load, require

GATE = 'sapling-coinbase-recovery'
FAMILIES = {'sapling-recovery-' + x for x in ('native-v5', 'native-v6', 'wrong-ovk', 'absence', 'association',
            'late-check', 'continuation', 'branch', 'reference', 'mutations', 'transport', 'native-comparison',
            'downstream', 'build-provenance')}
SUITES = {'test_sapling_recovery.py': 'RecoveryControls', 'test_sapling_recovery_gate.py': 'SaplingGateTests',
          'test_sapling_recovery_transport.py': 'TransportControls', 'test_sapling_recovery_native.py': 'NativeReceiptTests',
          'test_sapling_recovery_mutations.py': 'SaplingMutationObservationTests',
          'test_sapling_recovery_source.py': 'SourceArchiveTests'}
TESTS = tuple(SUITES)
PROGRAMS = (branch.TARGET, *build.BACKENDS, native.TARGET, *build.ACTORS[1:])
SOURCES = ('requirements/current-contract.json', 'requirements/model.json', 'atlas/source/source.lock.json',
           'requirements/vendor-zebra.json', 'profiles/configured-regtest-nu7.json', 'toolchains.lock.toml',
           'lean/lean-toolchain', 'lean/lakefile.toml', 'crates/offline-native/Cargo.lock', 'Cargo.lock',
           'examples/downstream/SaplingRecovery.lean', 'lean/Tests/SaplingRecovery.lean', 'lean/' + mutations.WITNESS,
           'lean/Tests/ConcreteBlakeRuntime.lean', 'lean/Zcash/Primitives/Historical/Types.lean',
           'lean/Zcash/Chain/Historical/SaplingRecoveryProofs.lean',
           *(f'lean/Zcash/Pools/Sapling/Recovery/{m}.lean' for m in ('Types', 'Spec', 'Exec', 'Proofs', 'Replay', 'ReplayProofs')),
           *(f'lean/Zcash/Validation/Historical/{m}.lean' for m in ('SaplingOwnership', 'SaplingRecoverySpec',
               'SaplingRecoveryExec', 'SaplingRecoveryProofs', 'MixedBlockValidationExec', 'MixedBlockValidationProofs')),
           *(f'lean/Zcash/Runtime/Historical/{m}.lean' for m in ('MixedBlockProbe', 'BranchProbe', 'Protocol', 'SaplingTreePureReplay')),
           *(f'crates/offline-native/src/historical/{m}.rs' for m in ('nu5_primitives', 'nu5_sapling_adapter',
               'sapling_recovery', 'nu5_fixture', 'nu63_fixture', 'sapling_recovery_fixture')),
           *(f'tools/sapling_recovery_{m}.py' for m in ('reference', 'transport', 'sessions', 'mutations', 'qualification')),
           'tools/branch_sessions.py', 'tools/branch_native.py', 'tools/branch_replay.py',
           'tools/historical_reports.py', 'tools/report_transport.py',
           'tools/script_sigops_jobs.py', 'tools/script_sigops_route.py', 'tools/script_sigops_exchange.py',
           'tools/utxo_provenance_reference.py', 'tools/historical_mutation.py', 'tools/lean_artifacts.py',
           'tools/note_tree_semantic_mutations.py', 'tools/v5_wire_mutations.py', 'tools/review_transport.py',
           'tools/sapling_recovery_build.py', 'tools/sapling_recovery_native.py', 'tools/sapling_recovery_source.py',
           'lean/Zcash/Meta/IntegrityExport.lean', 'docs/qualification.md',
           'tools/ironwood_recovery_mutations.py', 'tools/ironwood_recovery_reference.py', 'tools/sapling_reference.py',
           'tools/sapling_tree_vectors.py', 'tools/qualification.py', 'tools/execution.py', 'tools/module_audits.py',
           'tools/sapling_recovery_capsule.py', *(f'tests/{m}' for m in TESTS),
           'fixtures/golden/sapling-recovery-model.json', 'fixtures/golden/sapling-recovery-nu7-h412.json')


def _rows(observations, tests, mutants, challenges):
    controls = observations['groups'] | tests | {'mutations': mutants, 'build-provenance': challenges,
        'native-comparison': [native.TEST], 'downstream': [build.CONSUMER]}
    groups = {'sapling-recovery-' + k: v for k, v in controls.items()}
    require(set(groups) == FAMILIES and all(v and len(v) == len(set(v)) for v in groups.values()),
            'missing or duplicated Sapling recovery controls')
    return ({k: len(v) for k, v in groups.items()},
            [dict(family=k, id=name, executions=1, status='passed') for k, v in sorted(groups.items()) for name in sorted(v)])


def check_rows(cases, families, expected):
    equal(families, expected[0], 'recovery family inventory')
    equal(cases, expected[1], 'recovery case inventory')


def _case_names(script, log, row):
    total, skipped = parse_unittest_count(log, script)
    pattern = r'^(test_\w+) \(__main__\.' + SUITES[script] + r'\.\1\) \.\.\. ok$'
    seen = re.findall(pattern, log, re.M)
    require(skipped == 0 and log.rstrip().endswith('\nOK') and
            len(re.findall(r'^test_\w+ ', log, re.M)) == len(set(seen)) == len(seen) == total and
            {SUITES[script] + '.' + name for name in seen} == MANDATORY_CASES[script] and
            sorted(seen) == row['passedCases'] and
            all(type(row[k]) is int and row[k] == count for k, count in
                [('testsRun', total), ('skipped', 0), ('executions', total)]), 'missing reference work: ' + script)
    return seen


def _tests(output, deps):
    groups = {'reference': [], 'transport': []}
    for script, row in zip(TESTS, load(output / 'controls.json'), strict=True):
        stem = Path(script).stem
        source = str(Path(deps['root']) / 'tests' / script)
        require(type(row['exitCode']) is int and row['exitCode'] == 0 and row['label'] == stem and row['command'] ==
                [deps['pythonCommand'], '-B', source, '-v'] and
                row['script']['path'] == source and row['script'] in deps['sources'], 'substituted reference control')
        log = ''
        for stream in ('stdout', 'stderr'):
            path = output / f'{stem}.{stream}.log'
            equal(row[stream], identity(path) | {'path': str(Path(deps['output']) / path.name)}, 'reference transcript')
            log += path.read_text()
        group = 'transport' if script == 'test_sapling_recovery_transport.py' else 'reference'
        groups[group].extend(_case_names(script, log, row))
    return groups


def _identity(item, resolve=None):
    path = Path(item['path']) if resolve is None else resolve(item['path'])
    require(identity(path) | {'path': item['path']} == item, 'changed recovery dependency: ' + item['path'])
    return path


def check_evidence(output, cases, families, *, resolve=None):
    output = Path(output)
    deps = load(output / 'dependencies.json')
    root = Path(__file__).resolve().parents[1]
    selected = _identity(deps['sources'][0], resolve).parents[1]
    for name, item in zip(SOURCES, deps['sources'], strict=True):
        require(item['path'] == str(Path(deps['root']) / name) and _identity(item, resolve) == selected / name
                and item['sha256'] == digest(root / name), 'wrong recovery source: ' + name)
    basis = deps['checkout']
    require(re.fullmatch('[0-9a-f]{40}', basis['commit']) and basis['reader'] == reader_identity(root) and
            basis['dirty'] is bool(basis['dirtyEntries'] or basis['otherUntrackedCount']) and
            basis['sourceSha256'] == deps['sourceSha256'] == source_closure(root), 'different trusted recovery checkout')
    require(deps['contractDigest'] == read_contract(root / SOURCES[0])['digest'] and
            load(root / SOURCES[2])['commit'] == 'fe4349d6a619e05226c261a9b2517c86a5fe18bf', 'stale recovery contract')
    if resolve is None:
        require(root == selected and str(output) == deps['output'], 'stale recovery source')
        require(identity(Path(deps['pythonCommand'])) == deps['python'], 'substituted Python interpreter')
    for item, name in zip(deps['programs'], PROGRAMS, strict=True):
        require(Path(item['path']).name == name, 'wrong recovery program role')
        _identity(item, resolve)
    for name in ('python', 'lean'):
        _identity(deps[name], resolve)
    challenges = build.check(root, output, deps)
    native.check(output, deps)
    _identity(deps['nativeTest']['executable'], resolve)
    equal({k: digest(output / 'inputs' / k) for k in ('fixture.json', *sessions.FIXTURES.values())},
          deps['fixtures'], 'foreign generated fixture')
    tests = _tests(output, deps)
    mutants = mutations.check(root, output / 'mutations', deps, load(output / 'campaign.json'))
    observed = sessions.observe(root, output, deps)
    equal(load(output / 'observations.json'), observed, 'reconstructed recovery observations')
    check_rows(cases, families, _rows(observed, tests, mutants, challenges))


def run(root, output, args):
    from zpoon import LAKE, toolchain_identities
    contract = read_contract(root / SOURCES[0])['digest']
    require(contract == args.expected_contract_digest, 'independently select the current recovery contract')
    inputs = output / 'inputs'
    inputs.mkdir()
    for path in [args.authority / 'script-vm-capsule.json',
                 *(args.authority / 'output/history' / name for name in sessions.pinned.FILES[:2]),
                 args.corpus / 'manifest.json', args.corpus / 'prefix.index.jsonl',
                 *(args.sapling_recovery_fixtures / name for name in ('fixture.json', *sessions.FIXTURES.values()))]:
        shutil.copyfile(path, inputs / path.name)
    shutil.copyfile(root / 'profiles/configured-regtest-nu7.json', inputs / 'profile.json')
    basis = checkout(root)
    deps = dict(root=str(root), output=str(output), checkout=basis, sourceSha256=basis['sourceSha256'],
                contractDigest=contract, toolchains=toolchain_identities(native=True), pythonCommand=sys.executable,
                python=identity(Path(sys.executable), executable=True), sources=[identity(root / name) for name in SOURCES],
                fixtures={k: digest(inputs / k) for k in ('fixture.json', *sessions.FIXTURES.values())})
    build.issue(root, output, deps, LAKE)
    challenges = build.check(root, output, deps)
    (output / 'dependencies.json').write_bytes(branch.encode(deps))
    _, controls, _ = run_unittest_controls(root, output, gate=GATE, tests=TESTS, family='sapling-recovery-reference')
    (output / 'controls.json').write_bytes(branch.encode(controls))
    with ThreadPoolExecutor(max_workers=1) as pool:
        campaign = pool.submit(mutations.run, root, output / 'mutations', LAKE)
        observed = sessions.observe(root, output, deps, issue=True)
        (output / 'observations.json').write_bytes(branch.encode(observed))
        report = campaign.result()
        (output / 'campaign.json').write_bytes(branch.encode(report))
    families, cases = _rows(observed, _tests(output, deps), [r['id'] for r in report['mutants']], challenges)
    check_evidence(output, cases, families)
    return families, cases, [identity(p) for p in sorted(output.rglob('*')) if p.is_file()]
