"""Bounded Script qualification. No prior execution receipts are inputs."""
from argparse import Namespace
import json
import os
from pathlib import Path

from observations import identity, source_closure
from qualification import MANDATORY_CASES, require, run_unittest_controls, unittest_identities
import script_sigops_cpp as cpp
import script_sigops_mutations as faults
import script_sigops_reference as ref
import script_sigops_route as route
import script_sigops_wire as wire
import script_sigops_legacy as legacy

GATE = 'script-sigops'
TARGET = 'script_sigops_probe'
NATIVE = 'script-sigops-observe'
ROUTES = {'same-block': ('nu5', 34), 'p2sh': ('nu61', 396), 'invalid': ('nu61', 300), 'mixed': ('nu7', 481)}
FAMILIES = {'sigops-' + name for name in
            ('source', 'zebra', 'zcashd', 'context', 'consumer', 'mutations', 'evidence', 'wire', 'legacy')}
CONTROL_TESTS = ('test_script_sigops_reference.py', 'script_sigops_route_controls.py', 'script_sigops_legacy_evidence.py')
SOURCES = ('tools/script_sigops_qualification.py', 'tools/script_sigops_cpp.py', 'tools/script_sigops_mutations.py',
           'tools/script_sigops_reference.py', 'tools/script_sigops_route.py', 'tools/mixed_block_reference.py',
           'tools/utxo_provenance_reference.py', 'tools/utxo_provenance_evidence.py', 'tools/orchard_action_context.py',
           'tools/historical_mutation.py', 'tools/note_tree_semantic_mutations.py', 'tests/test_script_sigops_reference.py',
           'tools/v5_wire_mutations.py', 'tools/lean_header.py', 'tools/lean_artifacts.py',
           'tests/script_sigops_route_controls.py', 'tools/script_sigops_exchange.py', 'tools/script_sigops_wire.py',
           'tools/historical_v5_bytes.py', 'lean/Zcash/Runtime/Historical/Protocol.lean',
           'tools/script_sigops_jobs.py', 'tools/ironwood_recovery_reference.py',
           'lean/Zcash/Validation/Historical/SigopsWireProofs.lean',
           'tests/script_sigops_observe.cpp', 'crates/offline-native/src/bin/script-sigops-observe.rs',
           'crates/offline-native/src/historical/nu5_primitives.rs', 'crates/offline-native/src/historical/main.rs',
           'crates/offline-native/src/historical/nu5_sapling_adapter.rs', 'lean/Zcash/Primitives/Historical/Types.lean',
           'crates/offline-native/Cargo.lock', 'requirements/vendor-zebra.json', 'atlas/source/source.lock.json',
           'toolchains.lock.toml', 'lean/Tests/ScriptSigops.lean', 'lean/Tests/ScriptSigopsControls.lean',
           'lean/Tests/ScriptSigopsDependencies.lean', 'lean/Tests/ScriptSigopsWitness.lean',
           'lean/Zcash/Runtime/Historical/MixedBlockProbe.lean', 'lean/Zcash/Validation/Historical/MixedBlockValidationExec.lean',
           'lean/Zcash/Pools/Transparent/Script/Proofs.lean', 'lean/Zcash/Validation/Historical/SigopsSpec.lean',
           'lean/Zcash/Validation/Historical/SigopsProofs.lean', 'lean/Zcash/Chain/Historical/SigopsSpec.lean',
           'lean/Zcash/Chain/Historical/SigopsProofs.lean', *legacy.SOURCES,
           'crates/historical-native/eras/modern_era_adapter.cpp', 'tools/historical_capture.py',
           'tools/historical_native_mutation.py', 'tools/qualification.py', 'tools/observations.py',
           'lean/' + faults.SPEC, 'lean/' + faults.EXEC, 'lean/' + faults.BLOCK, 'lean/' + faults.FINAL)


def arguments(parser):
    parser.add_argument('--inputs', type=Path, required=True)
    parser.add_argument('--source-archives', type=Path)
    parser.add_argument('--native-dir', type=Path)
    parser.add_argument('--sha-backend', type=Path)
    parser.add_argument('--blake-backend', type=Path)
    parser.add_argument('--lake', default=os.environ.get('ZPOON_LAKE', 'lake'))
    parser.set_defaults(run_component=run)


def inventory():
    return {'source': len(ref.REQUIRED_IDS), 'zebra': len(ref.REQUIRED_IDS),
            **{rev: len(ref.REQUIRED_IDS) for rev in cpp.ARCHIVES},
            'context': 1, **{name: 1 for name in ROUTES}, **{name: 1 for name in faults.MUTANTS},
            **{name: 1 for name in legacy.REQUIRED},
            'wire': wire.COUNT, 'evidence': sum(len(MANDATORY_CASES[name]) for name in CONTROL_TESTS)}


def require_inventory(cases, families):
    expected = inventory()
    require(len(cases) == len(expected) and all(type(c['executions']) is int for c in cases) and
            {c['id']: c['executions'] for c in cases} == expected, 'missing, duplicate or substituted Script observation')
    counts = {'sigops-' + key: expected[key] for key in ('source', 'zebra', 'context', 'evidence', 'wire')}
    counts.update({'sigops-zcashd': sum(expected[key] for key in cpp.ARCHIVES),
                   'sigops-consumer': len(ROUTES), 'sigops-mutations': len(faults.MUTANTS),
                   'sigops-legacy': len(legacy.REQUIRED)})
    require(counts == families and all(type(v) is int for v in families.values()), 'Script family accounting differs')


def check_evidence(output, cases, families):
    require_inventory(cases, families)
    files = {'source': 'component.json', 'zebra': 'component.json', 'evidence': 'controls.json', 'wire': 'wire.json',
             **{rev: 'eras.json' for rev in cpp.ARCHIVES}, **{name: f'{name}/report.json' for name in ROUTES},
             **{name: 'legacy.json' for name in legacy.REQUIRED}}
    for case in cases:
        sealed = case['evidence']
        path = Path(sealed['path']).resolve(strict=True)
        require(path == output / files.get(case['id'], 'campaign.json') and identity(path) == sealed,
                'Script evidence changed, substituted or escaped output')
    controls = json.loads((output / 'controls.json').read_bytes())
    for name, result in zip(CONTROL_TESTS, controls, strict=True):
        expected = MANDATORY_CASES[name]
        stem = Path(name).stem
        transcript = ''.join((output / f'{stem}.{stream}.log').read_text() for stream in ('stdout', 'stderr'))
        identities = unittest_identities(transcript, stem, result['testsRun'], stem)
        require(result['testsRun'] == result['executions'] == len(expected) and
                result['skipped'] == result['exitCode'] == 0 and
                result['passedCases'] == sorted(case.rsplit('.', 1)[-1] for case in expected) and
                set(identities) == {stem + '.' + case for case in expected} and
                Path(result['script']['path']).name == name, 'missing mandatory evidence controls')
    component = json.loads((output / 'component.json').read_bytes())
    ref.check_evidence(component)
    eras = json.loads((output / 'eras.json').read_bytes())
    require(eras.keys() == cpp.ARCHIVES.keys(), 'missing pinned CScript observation')
    for rev, row in eras.items():
        require(len(row['dependencies']) == 8 and row['rows'] == cpp.expected()
                and row['dependencies'][0]['sha256'] == cpp.ARCHIVES[rev]
                and row['dependencies'][1]['sha256'] == cpp.CRATE and
                [launch['exitCode'] for launch in row['launches']] == [0, 0], 'wrong CScript inputs or results')
        for item in row['dependencies']:
            require(identity(Path(item['path'])) == item, 'CScript dependency changed')
        require(Path(row['launches'][1]['stdout']['path']).read_text().splitlines() == row['rows'], 'CScript log differs')
    campaign = json.loads((output / 'campaign.json').read_bytes())
    require(len(campaign['baseline']) == 1 and campaign['baseline'][0]['exitCode'] == 0 and
            [m['id'] for m in campaign['mutants']] == list(faults.MUTANTS), 'mutation inventory differs')
    require(json.loads(Path(campaign['baseline'][0]['stdout']['path']).read_bytes()) == faults.WANTED,
            'unmodified structural and limit observations missing')
    faults.check_refactors(Path(__file__).resolve().parents[1], output / 'mutations', campaign['refactors'])
    for m in campaign['mutants']:
        faults.check(m['id'], m)
        edit = faults.MUTANTS[m['id']][0]
        require([c['path'] for c in m['changes']] == ['lean/' + edit.path] and
                m['baselineLeanSha256'] != m['mutantLeanSha256'], 'wrong mutation target')
        for field in ('compiler', 'witness', 'patch', 'module'):
            require(identity(Path(m[field]['path'])) == m[field], 'changed mutation dependency: ' + field)
        require(json.loads(Path(m['launches'][-1]['stdout']['path']).read_bytes()) == m['actual'], 'mutant log differs')
    frozen = json.loads((output / 'dependencies.json').read_bytes())
    dependencies = frozen['files']
    root = Path(__file__).resolve().parents[1]
    require(frozen['sourceSha256'] == source_closure(root), 'Script qualification source changed')
    require(len(dependencies) == len(SOURCES) + 7 and
            [item['path'] for item in dependencies[:len(SOURCES)]] == [str(root / name) for name in SOURCES] and
            [Path(item['path']).name for item in dependencies[len(SOURCES):]] ==
            ['historical_worker', 'mixed_block_commitments_probe', 'historical-canopy-reference',
             'sha256-batch', 'blake2b256-batch', TARGET, NATIVE], 'qualification dependency inventory differs')
    for item in dependencies:
        require(identity(Path(item['path'])) == item, 'qualification dependency changed')
    worker, probe, canopy, sha, blake, decoder, _ = dependencies[-7:]
    for name, (profile, height) in ROUTES.items():
        directory = output / name
        observed = route.check_evidence(directory)
        require((observed['profile'], observed['height']) == ('configured-regtest-' + profile, height),
                f'{name}: substituted consumer execution')
        require(json.loads((directory / 'report.json').read_bytes())['executables'] ==
                [worker, canopy, probe, sha, blake, canopy], f'{name}: substituted route executable')
    wire.check_evidence(output, Path(decoder['path']), json.loads((output / 'wire.json').read_bytes()))
    adapter = json.loads((output / 'legacy.json').read_bytes())
    require(adapter['directory'] == str(output / 'legacy'), 'legacy evidence from another run')
    legacy.check_evidence(adapter)
    require(adapter['probe'] == decoder, 'legacy readback used a different decoder')
    wire.check_evidence(output, Path(decoder['path']), adapter['roleLaunch'], adapter)


def run(root, output, args):
    assets = args.inputs.resolve(strict=True)
    archives = (args.source_archives or assets / 'sources').resolve(strict=True)
    lean = root / 'lean/.lake/build/bin'
    native = (args.native_dir or root / 'crates/offline-native/target/debug').resolve(strict=True)
    canopy = native / 'historical-canopy-reference'
    sha = args.sha_backend or root / 'target/debug/sha256-batch'
    blake = args.blake_backend or root / 'target/debug/blake2b256-batch'
    probe = lean / 'mixed_block_commitments_probe'
    worker = lean / 'historical_worker'
    paths = [root / path for path in SOURCES] + [worker, probe, canopy, sha, blake, lean / TARGET, native / NATIVE]
    dependencies = [identity(p.resolve(strict=True)) for p in paths]
    cases, families = [], {}

    def store(name, value):
        path = output / (name + '.json')
        path.write_text(json.dumps(value, sort_keys=True) + '\n')
        return identity(path)

    def record(name, family, number, evidence):
        cases.append(dict(id=name, executions=number, evidence=evidence))
        key = 'sigops-' + family
        families[key] = families.get(key, 0) + number

    store('dependencies', dict(sourceSha256=source_closure(root), files=dependencies))
    component = ref.verify(lean / TARGET, native / NATIVE)
    sealed = store('component', component)
    record('source', 'source', len(component['candidate']), sealed)
    record('zebra', 'zebra', len(component['native']), sealed)
    eras = cpp.run(root, output / 'cpp', archives)
    sealed = store('eras', eras)
    for rev, result in eras.items():
        record(rev, 'zcashd', len(result['rows']), sealed)
    adapter = legacy.run(root, output / 'legacy', archives)
    adapter['roleLaunch'] = wire.run(root, output, lean / TARGET, adapter)
    sealed = store('legacy', adapter)
    for name in legacy.REQUIRED:
        record(name, 'legacy', 1, sealed)
    for name, (profile, height) in ROUTES.items():
        directory = output / name
        route.run(Namespace(height=height, output=directory, corpus=assets / 'corpora' / profile,
                            profile=root / 'profiles' / f'configured-regtest-{profile}.json', worker=worker,
                            native=canopy, note=canopy, probe=probe, sha=sha, blake=blake,
                            invalid_control='nu61-old-v5-transparent-authorization' if name == 'invalid' else None,
                            require_p2sh=name == 'p2sh', require_v5=name != 'invalid', require_v6=name == 'mixed'))
        record(name, 'consumer', 1, identity(directory / 'report.json'))
    launch = wire.run(root, output, lean / TARGET)
    record('wire', 'wire', wire.COUNT, store('wire', launch))
    campaign = faults.run(root, output / 'mutations', args.lake)
    sealed = store('campaign', campaign)
    record('context', 'context', len(campaign['baseline']), sealed)
    for case in campaign['mutants']:
        record(case['id'], 'mutations', 1, sealed)
    totals, controls, _ = run_unittest_controls(root, output, gate=GATE, tests=CONTROL_TESTS,
                                                script_args={'script_sigops_route_controls.py': (str(output / 'p2sh'),),
                                                             'script_sigops_legacy_evidence.py': (str(output / 'legacy.json'),)},
                                                family='sigops-evidence')
    record('evidence', 'evidence', totals['sigops-evidence'], store('controls', controls))
    check_evidence(output, cases, families)
    artifacts = [identity(p) for p in sorted(output.rglob('*')) if p.is_file() and
                 'support' not in p.relative_to(output).parts]
    return families, cases, artifacts
