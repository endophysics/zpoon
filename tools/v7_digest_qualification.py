"""Original-byte ZIP 248 qualification. Verification consumes data, never archived programs."""
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys
import tomllib

import integrity
from observations import canonical_hash, sha256
from review_transport import archive_files, require
from v7_digest_json import encoded, equal, load, loads
import v7_digest_audit as audit
import v7_digest_cases as corpus
import v7_digest_mutations as mutations
import v7_digest_preservation as preservation
import v7_digest_reference as oracle
import v7_digest_review as review

GATE = 'v7-digests'
ROOT = Path(__file__).resolve().parents[1]
CONTROLS = 'fixtures/v7-digests/controls.json'
COMMANDS = {
    'build': ('lean', ['lake', 'build', 'v7_digest_probe', '+Zcash', '+Zcash.Proofs',
                       '+Zcash.Experimental.NU8', '+Tests.HistoricalSourceDomain',
                       '+Zcash.Runtime.Historical.Protocol', '+Zcash.Validation.Historical.V6PreparedSigningStaged']),
    'example': ('examples/downstream', ['lake', 'env', 'lean', 'V7Digests.lean']),
    'audit': ('lean', ['lake', 'env', 'lean', 'Tests/V7DigestDependencies.lean']),
    'reference': ('.', ['python3', '-B', 'tests/v7_digest_reference_controls.py']),
    'probe': ('.', [review.PROBE]),
    **{key: ('lean', ['lake', 'env', 'lean', path.removeprefix('lean/')])
       for key, path in preservation.SOURCES.items()},
}


def selection(root):
    model = load(root / 'requirements/model.json')
    scenario, = [s for s in model['scenarios'] if s['id'] == 'scenario:experimental-' + GATE]
    controls = load(root / CONTROLS)
    rows = corpus.cases()
    require(canonical_hash(rows) == controls['canonical_case_json_sha256'] and
            canonical_hash(corpus.protocol_cases()) == controls['canonical_protocol_json_sha256'] and
            sha256(root / CONTROLS) == scenario['digest_controls_sha256'], 'different original request inventory')
    require(len({q['id'] for _, q in rows}) == len(rows), 'duplicate original case')
    plan = [{'fault': fault, 'kind': 'behavioral-kill', 'witness': spec[3], 'preserved': mutations.POSITIVE[fault]}
            for fault, spec in mutations.FAULTS.items()]
    require(equal(scenario['digest_mutations'], plan), 'changed mutation selection')
    return scenario, rows


def inputs(root, probe, vendor):
    contract = integrity.read_contract(root / 'requirements/current-contract.json')['digest']
    rows = review.sources(root, vendor)
    pin = load(root / 'requirements/vendor-zebra.json')
    require(dict(rows)['vendor/zebra'] == pin['contentSha256'], 'wrong Zebra source')
    return {'sourceSha256': canonical_hash(rows), 'contractDigest': contract,
            'probe': review.content(probe), 'zipRevision': review.PIN,
            'inputs': {name: review.content(root / name) for name in (*review.EXTRA, CONTROLS)},
            'generator': 'tools/v7_digest_cases.py', 'seed': corpus.SEED,
            'oracle': 'tools/v7_digest_reference.py', 'productionComparison': 'unavailable for selected draft'}


def observe(root, output, key, stdin=None):
    cwd, argv = COMMANDS[key]
    if key == 'reference':
        argv = [sys.executable, *argv[1:]]
    result = subprocess.run(argv, cwd=root / cwd, input=stdin, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=300)
    for stream in ('stdout', 'stderr'):
        (output / (key + '.' + stream)).write_bytes(getattr(result, stream))
    require(result.returncode == 0, f'{key} exited {result.returncode}: see {key}.stdout and {key}.stderr')


def _run_protocol_controls(root, output):
    # A protocol failure aborts runBatch. Never include these inputs in the
    # successful JSONL stream, or count process failures as digest refusals.
    records = []
    for request, _ in corpus.protocol_cases():
        data = encoded(request)
        result = subprocess.run([review.PROBE], cwd=root, input=data, capture_output=True, timeout=30)
        records.append({'cwd': '.', 'argv': result.args, 'stdin': data.decode(), 'exit': result.returncode,
                        'stdout': result.stdout.decode(), 'stderr': result.stderr.decode()})
    (output / 'protocol-errors.json').write_bytes(encoded(records))
    _verify_protocol_controls(output)


def _verify_protocol_controls(output):
    expected = [{'cwd': '.', 'argv': [review.PROBE], 'stdin': encoded(request).decode(), 'exit': 1,
                 'stdout': '', 'stderr': f'uncaught exception: {diagnostic}\n'}
                for request, diagnostic in corpus.protocol_cases()]
    require(equal(load(output / 'protocol-errors.json'), expected), 'wrong input protocol failure')


def compare(rows, observed):
    require(len(observed) == len(rows), 'incomplete digest response sequence')
    cases = []
    for (family, request), actual in zip(rows, observed, strict=True):
        expected, challenge = oracle.expectation(request)
        require(isinstance(actual, dict), f"{request['id']}: not a digest observation")
        if not equal(actual, expected):
            keys = sorted(k for k in set(actual) | set(expected)
                          if k not in actual or k not in expected or not equal(actual[k], expected[k]))
            raise ValueError(f"{request['id']}: different digest observation: {keys}")
        case = {'family': 'digest-' + family, 'id': request['id'],
                'outcome': actual.get('error', actual['status'])}
        if challenge is not None:
            case['challenge'] = challenge
        cases.append(case)
    return cases


def _provider_cases(output, observed):
    # The ordinary staged roots were already checked against the independent
    # reader. The downstream exchange must return those same roots despite
    # refusing an unrelated batch. Check the actual required refusal separately.
    roots, = [row for row in observed if row['id'] == 'provider-roots']
    lines = ['unrelated empty batch refused: true', 'fallible roots success: true',
             'original bytes reconstructed: true', 'fallible signing exact bytes and two messages: true',
             'source bytes: ' + str(list(bytes.fromhex(roots['reconstructed']))),
             'txid bytes: ' + str(list(bytes.fromhex(roots['txid']))),
             'auth bytes: ' + str(list(bytes.fromhex(roots['auth']))),
             'required batch transport failure: true']
    require((output / 'example.stdout').read_text().splitlines() == lines,
            'fallible provider observations differ')
    return [{'family': 'digest-provider', 'id': name, 'outcome': outcome} for name, outcome in (
        ('unrelated-empty-batch', 'refused'), ('fallible-roots', 'ok'),
        ('fallible-signing', 'ok'), ('required-header-batch', 'transport'))]


def commands():
    return [{'cwd': cwd, 'argv': argv, 'stdin': 'requests.jsonl' if key == 'probe' else None,
             'stdout': ('preservation/' if key in preservation.SOURCES else '') + key + '.stdout',
             'stderr': None if key in preservation.SOURCES else key + '.stderr', 'exit': 0}
            for key, (cwd, argv) in COMMANDS.items()]


def observations(root, output, tools):
    scenario, rows = selection(root)
    original = b''.join(encoded(q) for _, q in rows)
    require((output / 'requests.jsonl').read_bytes() == original, 'original requests differ')
    for key in ('audit', 'probe', 'example', 'reference'):
        require(not (output / (key + '.stderr')).read_bytes(), key + ': unexpected stderr')
    require((output / 'audit.stdout').read_bytes() == audit.expected(), 'incomplete declaration audit')
    require((output / 'reference.stdout').read_text() == f'v7 digest independent controls: {len(rows)} cases passed\n',
            'reference controls did not pass')
    build = (output / 'build.stdout').read_text() + (output / 'build.stderr').read_text()
    require('Build completed successfully' in build and 'error:' not in build, 'missing digest build')
    observed = [loads(line) for line in (output / 'probe.stdout').read_bytes().splitlines()]
    cases = compare(rows, observed)
    _verify_protocol_controls(output)
    cases.extend(_provider_cases(output, observed))
    guards = preservation.verify(root, output / 'preservation')
    experiments = mutations.verify(root, output / 'mutations', tools['lean'], tools['sysroot'])
    expected = {r['fault']: r['kind'] for r in scenario['digest_mutations']}
    expected.update({'source-only-domain': 'expected-refinement-failure',
                     'coupled-domain': 'passing-refinement-reference-kill'})
    require(equal(experiments, expected), 'wrong mutation outcomes')
    cases.extend({'family': 'digest-preservation', 'id': name, 'outcome': outcome} for name, outcome in guards.items())
    cases.extend({'family': 'digest-mutations', 'id': name, 'outcome': outcome} for name, outcome in experiments.items())
    families = dict(Counter(row['family'] for row in cases))
    require(set(families) == set(scenario['required_families']), 'missing or unexpected digest family')
    return families, cases


def toolchain(root):
    def lake(*args):
        return subprocess.check_output(['lake', 'env', 'lean', *args], cwd=root / 'lean', text=True).strip()
    prefix = Path(lake('--print-prefix'))
    from mutation_module_closure import sysroot_digest
    return {'version': lake('--version'), 'lean': sha256(prefix / 'bin/lean'), 'sysroot': sysroot_digest(prefix),
            'lake': sha256(prefix / 'bin/lake'), 'python': sha256(Path(sys.executable)),
            'pythonVersion': sys.version.split()[0]}


def artifacts(output):
    return [{'path': name, **review.content(output / name)} for name in sorted(archive_files(output) - {'receipt.json'})]


def verify(root, output, probe, vendor):
    require(probe == root / review.PROBE, 'wrong probe path')
    report = load(output / 'campaign.json')
    tools = report['tools']
    pin = tomllib.loads((root / 'toolchains.lock.toml').read_text())['lean']
    require(set(tools) == {'version', 'lean', 'sysroot', 'lake', 'python', 'pythonVersion'} and
            pin['source_commit'] in tools['version'] and pin['release'].lstrip('v') in tools['version'] and
            all(re.fullmatch('[0-9a-f]{64}', tools[key]) for key in ('lean', 'sysroot', 'lake', 'python')) and
            re.fullmatch(r'3\.\d+\.\d+', tools['pythonVersion']), 'wrong campaign toolchain')
    selected = inputs(root, probe, vendor)
    require(equal(report, dict(selected, tools=tools, commands=commands())), 'wrong campaign selection')
    names = {'requests.jsonl', 'protocol-errors.json', 'campaign.json', 'receipt.json'} | {
        f'{key}.{suffix}' for key in COMMANDS if key not in preservation.SOURCES for suffix in ('stdout', 'stderr')}
    require({p.name for p in output.iterdir()} == names | {'preservation', 'mutations'}, 'unexpected campaign inventory')
    families, cases = observations(root, output, tools)
    receipt = {'schemaVersion': 1, 'gate': GATE, 'status': 'passed', 'families': families,
               'executions': len(cases), 'cases': cases, 'artifacts': artifacts(output), 'failure': None}
    require(equal(load(output / 'receipt.json'), receipt), 'digest receipt differs')
    return {**selected, 'tools': tools, 'families': families, 'executions': len(cases),
            'receiptSha256': sha256(output / 'receipt.json')}


def run(root, output, arguments):
    require(root == ROOT and not output.is_relative_to(root), 'use this checkout and an external output directory')
    probe = arguments.probe.resolve(strict=True)
    require(probe == root / review.PROBE, 'build and select the V7 digest probe')
    vendor = root / 'vendor/zebra'
    selected = inputs(root, probe, vendor)
    require(selected['contractDigest'] == arguments.expected_contract_digest, 'unexpected digest contract')
    _, rows = selection(root)
    payload = b''.join(encoded(request) for _, request in rows)
    (output / 'requests.jsonl').write_bytes(payload)
    tools = toolchain(root)
    for key in ('build', 'example', 'audit', 'reference', 'probe'):
        observe(root, output, key, payload if key == 'probe' else None)
    compare(rows, [loads(line) for line in (output / 'probe.stdout').read_bytes().splitlines()])
    _run_protocol_controls(root, output)
    preservation.run(root, output / 'preservation')
    mutations.run(root, output / 'mutations')
    families, cases = observations(root, output, tools)
    require(selected == inputs(root, probe, vendor) and tools == toolchain(root), 'campaign inputs changed')
    (output / 'campaign.json').write_bytes(encoded(dict(selected, tools=tools, commands=commands())))
    return families, cases, artifacts(output)
