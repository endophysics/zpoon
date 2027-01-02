"""NU6.3 candidate tests and the pinned Sapling loader-input witness."""
from collections import Counter
import os
from pathlib import Path
import re
import subprocess

from historical_v5_bytes import _strict_equal, _strict_load
from observations import identity
from orchard_action_evidence import _one, _sealed
from qualification import require

SDK = {'sapling-crypto': '0.9.0', 'bellman': '0.15.0', 'bls12_381': '0.9.2',
       'jubjub': '0.11.1', 'redjubjub': '0.9.0', 'reddsa': '0.6.1', 'groth16': '0.2.2',
       'zcash_primitives': '0.31.0', 'zcash_proofs': '0.31.0', 'wagyu-zcash-parameters': '0.2.0'}
SOURCES = {
    'sapling-crypto/circuit.rs': '769132963e46597aa2170b7adf453ca6a53b524667bec34bb564d09ad726037b',
    'sapling-crypto/builder.rs': '646ea26b88224b4e56355246c68d5ec5202d88b9c7772ee1ca33bce42c245cba',
    'sapling-crypto/util.rs': '2f88920e71b7f10b1e64f4e4409ab93a59579b252d12f9a7a8fe75254c6e05a6',
    'sapling-crypto/value.rs': '944e9803cdba868f2c7ba5f03292c80088d361d9e93a44b956537edf114eda2c',
    'jubjub/fr.rs': '2f8e5e7a61f6092d510b7ecc2bd7a573001281c113ba7b0ae49cfddb3ddfd4d8',
    'zcash_primitives/transaction/builder.rs': '1e19f921b518d47677fab90416143ed00fabbeb33a1154cf29af78fd18c6ea39',
    'sapling-crypto/verifier.rs': '2ee00d71a590075180feb86896ef869193d74dfc52be6321979cbdbcba29e915',
    'sapling-crypto/verifier/batch.rs': '79e771385a87286b575c1da6ca169b17e0b4775dc07cf31798eeefc26fba327b',
    'zcash_proofs/lib.rs': 'c2050f2e89d86a3c7a4624a144b88599d2520d68e38e62664c5636ce2a02664e',
    'zcash_proofs/prover.rs': 'a0242a3ed972b317697275fb508347b681f2c8285f3d8435b36b9b0829ed4e13',
    'groth16/lib.rs': '318a9235adf6b4d3a80214ef44530993ec740682ed22618b82468917afe17e62',
    'wagyu-zcash-parameters/lib.rs': '42bfd5c94caf0b56f6af3d4bd043dc64a26498aa64fd333a09e76ac26793e96b',
    'bellman/gadgets/multipack.rs': 'dac0f7a2e93c7265d5bd5814e412e47a965bd765d26db58f97e2ca76ad40699d',
}
ZEBRA = 'vendor/zebra/zebra-consensus/src/primitives/sapling.rs'
TEST_REPORT = 'historical-canopy-reference.tested.json'
_PREFIX = 'nu5_primitives::sapling_adapter::tests::sapling_adapter_'
KEY_TEST = _PREFIX + 'verified_parameter_key_identity'
BALANCE_TEST = _PREFIX + 'binding_signs_and_same_count_substitution'
NATIVE_TESTS = {
    _PREFIX + 'source_inventory_rejects_mutations': 'sapling-adapter-multiplicity',
    BALANCE_TEST: 'sapling-adapter-multiplicity',
    KEY_TEST: 'sapling-key-loader-inputs',
}
_KEY_RESULT = ('sapling-verified-parameter-key-identity: spend ic=8 output ic=6; '
               'same-role substitution rejected; private-key correspondence conditional')


def sealed(stage, profile, **kwargs):
    inputs, authority = _sealed(stage, profile, sdk_versions=SDK, **kwargs)
    zebra = identity(profile.parent.parent / ZEBRA)
    require(zebra['sha256'] == '486142019610ae247b0be4537f3b2eb73c388360c2fdaa70f700757b2966e5ef',
            'Sapling bundled key loader source differs')
    inputs.append(zebra)
    authority['loader'] = {'zebra': zebra, 'constructors': SOURCES,
                           'scope': 'verified parameter prefixes; private SDK key correspondence conditional'}
    return inputs, authority


def constructors(root, output):
    """Retain the actual selected registry sources, not a reconstruction from newer crates."""
    command = [os.environ.get('ZPOON_CARGO', 'cargo'), 'metadata', '--offline', '--locked', '--format-version', '1',
               '--manifest-path', str(root / 'crates/offline-native/Cargo.toml')]
    result = subprocess.run(command, cwd=root, stdout=subprocess.PIPE, check=True)
    packages = _strict_load(result.stdout.decode(), 'Sapling Cargo metadata')['packages']
    files = []
    for role, digest in SOURCES.items():
        name, relative = role.split('/', 1)
        package = _one((p for p in packages if p['name'] == name and p['version'] == SDK[name]), role)
        source = Path(package['manifest_path']).parent / 'src' / relative
        destination = output / 'loader' / role
        destination.parent.mkdir(exist_ok=True, parents=True)
        with destination.open('xb') as stream:
            stream.write(source.read_bytes())
        item = identity(destination)
        require(identity(source)['sha256'] == item['sha256'] == digest, f'{role}: unexpected loader source')
        files.append(item)
    return files


def check_result(row, binary, name, *, selected: int, inventory: int | None) -> int:
    """Check a full --exact transcript and recover the binary's test count."""
    command = [binary['path'], '--exact', name, '--test-threads=1', '--show-output']
    if name == KEY_TEST:
        command.append('--ignored')
    _strict_equal(row['command'], command, name + ' exact command')
    _strict_equal(row['exitCode'], 0, name + ' exit')
    # libtest --show-output prints captured output first, then a second
    # successes section listing the actual passing names before the summary.
    lines = [line for line in row['stdout'].splitlines() if line]
    summary = re.fullmatch(
        r'test result: ok\. 1 passed; 0 failed; 0 ignored; 0 measured; '
        r'(0|[1-9][0-9]*) filtered out; finished in [0-9]+(?:\.[0-9]+)?s', lines[-1]) if lines else None
    require(len(lines) >= 6 and summary is not None and
            lines[:3] == ['running 1 test', f'test {name} ... ok', 'successes:'] and
            lines[-3:-1] == ['successes:', f'    {name}'],
            f'{name}: expected exactly one successful native test')
    total = int(summary[1]) + 1
    require(total >= selected and (inventory is None or total == inventory),
            f'{name}: inconsistent test binary inventory')
    captured = lines[3:-3]
    require(not captured or (captured[0] == f'---- {name} stdout ----' and
            not any(line.startswith(('running ', 'test ', 'failures:', 'successes:', '---- '))
                    for line in captured[1:])), f'{name}: ambiguous native test output')
    if name == KEY_TEST:
        require(captured.count(_KEY_RESULT) == 1, 'Sapling verified key witness missing')
    return total


def fixture_openings(cases):
    return _one((case for case in cases if case['id'] == BALANCE_TEST), 'Sapling fixture test')['fixtureOpenings']


def native_cases(stage, report):
    observation = stage.observation
    binary = _one((e for e in observation['executables'] if re.fullmatch(
        'historical_canopy_reference-[0-9a-f]+', Path(e['path']).name)), 'Sapling Rust test executable')
    _strict_equal(report['executable'], binary, 'Sapling Rust test binary')
    cmd = report['buildCommand']
    root = Path(observation['command'][observation['command'].index('--root') + 1])
    _strict_equal(cmd[1:], ['test', '--offline', '--locked', '--release', '--manifest-path',
                            str(root / 'crates/offline-native/Cargo.toml'), '--bin', 'historical-canopy-reference',
                            '--no-run', '--message-format=json'], 'Sapling native build selection')
    results = {r['test']: r for r in report['results']}
    require(len(results) == len(report['results']) and list(results) == report['executedTests'] and
            NATIVE_TESTS.keys() <= results.keys(), 'Sapling mandatory native tests missing or repeated')
    for family, count in Counter(NATIVE_TESTS.values()).items():
        _strict_equal(report['executionsByFamily'][family], count, family)
    cases = []
    inventory = None
    for name, family in NATIVE_TESTS.items():
        inventory = check_result(results[name], binary, name, selected=len(results), inventory=inventory)
        case = {'id': name, 'executions': 1, 'families': [family], 'executable': binary,
                'receiptLevel': 'synthetic-adapter-component', 'sourceSha256': observation['sourceSha256'],
                'contractSha256': observation['contractSha256']}
        if name == BALANCE_TEST:
            prefix = 'sapling-fixture-openings: '
            captures = [line[len(prefix):] for line in results[name]['stdout'].splitlines() if line.startswith(prefix)]
            require(len(captures) == 1, 'Sapling fixture openings missing or repeated')
            case['fixtureOpenings'] = _strict_load(captures[0], 'Sapling fixture openings')
        if name == KEY_TEST:
            case['receiptLevel'] = 'verified-parameter-prefix'
            case['parameters'] = []
            for role in ('spend', 'output'):
                filename = f'sapling-{role}.params'
                pin = _one((p for p in stage.profile['parameters'] if p['name'] == filename), filename)
                selected = _one((p for p in observation['inputs'] if Path(p['path']).name == filename), filename)
                _strict_equal({k: selected[k] for k in ('bytes', 'sha256')},
                              {k: pin[k] for k in ('bytes', 'sha256')}, filename)
                require(str(Path(selected['path']).parent) == results[name]['parametersDirectory'],
                        'Sapling key test used a different parameter directory')
                case['parameters'].append(selected)
        cases.append(case)
    return dict(Counter(NATIVE_TESTS.values())), cases
