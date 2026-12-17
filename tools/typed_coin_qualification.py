"""Original-buffer coin qualification. The detached path only consumes data."""
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys
import tomllib

import integrity
from observations import canonical_hash, sha256
from review_transport import archive_files, require
import typed_coin_cases as corpus
import typed_coin_legacy as legacy
import typed_coin_mutations as mutations
import typed_coin_reference as reference
import typed_coin_review as review
from v7_digest_json import encoded, equal, load, loads
import v7_digest_preservation as preservation
from v7_digest_qualification import toolchain

GATE = 'typed-coins'
ROOT = Path(__file__).resolve().parents[1]
CONTROLS = 'fixtures/typed-coins/controls.json'
PROFILE = 'profiles/configured-regtest-nu7.json'
COMMANDS = {
    'build': ('lean', ['lake', 'build', 'typed_coin_probe', '+Zcash.Experimental.NU8',
                       '+Tests.HistoricalSourceDomain', '+Zcash.Runtime.Historical.Protocol',
                       '+Zcash.Validation.Historical.V6PreparedSigningStaged',
                       '+Zcash.Runtime.LegacyIdentity.Sha256', '+Zcash.Validation.Historical.SupportedProjectionExec']),
    'policy': ('lean', ['lake', 'env', 'lean', '--run', 'Tests/TypedCoinPolicy.lean']),
    'example': ('examples/downstream', ['lake', 'env', 'lean', 'TypedCoins.lean']),
    'audit': ('lean', ['lake', 'env', 'lean', 'Tests/TypedCoinDependencies.lean']),
    'reference': ('.', ['python3', '-B', 'tests/typed_coin_reference_controls.py']),
    'probe': ('lean', [review.PROBE.removeprefix('lean/')]),
}


def selection(root):
    model = load(root / 'requirements/model.json')
    scenario, = [s for s in model['scenarios'] if s['id'] == 'scenario:experimental-' + GATE]
    controls = load(root / CONTROLS)
    require(sha256(root / CONTROLS) == scenario['coin_controls_sha256'] and
            sha256(root / legacy.FIXTURE) == controls['legacy_sha256'], 'wrong typed input selection')
    rows = corpus.cases()
    rows.append(('native-overlap', legacy.request(root, rows)))
    require(len({q['id'] for _, q in rows}) == len(rows) and
            equal(controls['cases'], [{'family': f, 'id': q['id']} for f, q in rows]) and
            canonical_hash(rows) == controls['canonical_case_json_sha256'], 'different original request inventory')
    require(equal(scenario['coin_mutations'], mutations.inventory()), 'wrong typed mutation selection')
    return scenario, controls, rows


def inputs(root, probe, vendor):
    contract = integrity.read_contract(root / 'requirements/current-contract.json')
    rows = review.sources(root, vendor)
    pin = load(root / 'requirements/vendor-zebra.json')
    require(dict(rows)['vendor/zebra'] == pin['contentSha256'], 'wrong Zebra source')
    native = load(root / legacy.FIXTURE)
    require(sha256(root / PROFILE) == native['profileSha256'] and equal(pin, native['zebra']),
            'different native overlap dependencies')
    claims = [c for c in contract['claims'] if c['rule'] == 'rule:transaction:experimental-typed-coins']
    require(claims and all(set(c['axioms']) <= {'Classical.choice', 'propext', 'Quot.sound'} for c in claims),
            'missing or nonstandard typed claims')
    return {'sourceSha256': canonical_hash(rows), 'contractDigest': contract['digest'],
            'probe': review.content(probe), 'zipRevision': review.PIN,
            'inputs': {name: review.content(root / name) for name in (*review.EXTRA, PROFILE, CONTROLS, legacy.FIXTURE)},
            'generator': 'tools/typed_coin_cases.py', 'oracle': 'tools/typed_coin_reference.py',
            'legacySelection': native['selection'], 'legacyScope': native['scope'],
            'claims': {c['declaration']: canonical_hash(c) for c in claims}}


def commands():
    selected = {**COMMANDS, **{key: ('lean', ['lake', 'env', 'lean', path.removeprefix('lean/')])
                               for key, path in preservation.SOURCES.items()}}
    return [{'cwd': cwd, 'argv': argv, 'stdin': 'requests.jsonl' if key == 'probe' else None,
             'stdout': ('preservation/' if key in preservation.SOURCES else '') + key + '.stdout',
             'stderr': None if key in preservation.SOURCES else key + '.stderr', 'exit': 0}
            for key, (cwd, argv) in selected.items()]


def audit_lines(controls):
    return [*('typed-coins: audited ' + name for name in controls['audited']),
            *(f'typed-coins: {name} -> {dep}' for name, deps in controls['dependencies'].items() for dep in deps),
            *('typed-coins: independent ' + name for name in controls['specifications'])]


def compare(rows, expected, actual):
    require(len(rows) == len(actual) == len(expected), 'incomplete typed response sequence')
    cases = []
    for (family, request), target, observed in zip(rows, expected, actual, strict=True):
        if not equal(target, observed):
            require(isinstance(observed, dict), request['id'] + ': malformed response')
            fields = sorted(k for k in set(target) | set(observed)
                            if k not in target or k not in observed or not equal(target[k], observed[k]))
            raise ValueError(f"{request['id']}: different {fields}, expected {target.get('error', 'proposal')}, "
                             f"observed {observed.get('error', 'proposal')}")
        cases.append({'family': 'typed-' + family, 'id': request['id'],
                      'outcome': target.get('error', 'conditional-proposal')})
    return cases


def challenge(rows, expected, actual):
    """Run the same comparator on missing and retagged responses, live and detached."""
    controls = []
    for row, target, reply in zip(rows, expected, actual, strict=True):
        ident = row[1]['id']
        # Keep the association tag so a mere ID check does not suffice.
        other = actual[0] if 'error' in reply else actual[1] if ident == rows[0][1]['id'] else actual[0]
        replacement = dict(other, id=ident)
        for label, responses in (('omit', []), ('substitute', [replacement])):
            try:
                compare([row], [target], responses)
            except ValueError:
                controls.append([ident, label])
            else:
                raise ValueError(f'{ident}: accepted {label}')
    return controls


def original_observations(root, output):
    scenario, controls, rows = selection(root)
    require((output / 'requests.jsonl').read_bytes() == b''.join(encoded(q) for _, q in rows),
            'changed original requests')
    expected = [reference.expected(q) for _, q in rows]
    require((output / 'expected.jsonl').read_bytes() == b''.join(map(encoded, expected)), 'wrong expectations')
    for key in ('audit', 'probe', 'example', 'reference', 'policy'):
        require(not (output / (key + '.stderr')).read_bytes(), key + ': unexpected stderr')
    require((output / 'audit.stdout').read_text().splitlines() == audit_lines(controls), 'different kernel audit')
    require(not (output / 'example.stdout').read_bytes(), 'unexpected downstream diagnostics')
    require(equal(load(output / 'reference.stdout'), {'status': 'ok', 'tests': sorted(controls['reference'])}),
            'reference controls omitted or changed')
    build = (output / 'build.stdout').read_text() + (output / 'build.stderr').read_text()
    require('Build completed successfully' in build and 'error:' not in build, 'missing component build')
    observed = [loads(line) for line in (output / 'probe.stdout').read_bytes().splitlines()]
    cases = compare(rows, expected, observed)
    legacy.compare(root, observed[-1])
    require((output / 'policy.stdout').read_text().splitlines() ==
            [case['id'] + ' ' + case['outcome'] for case in controls['lean_cases']],
            'wrong creator or coinbase-policy observations')
    cases.extend(controls['lean_cases'])
    require(equal(load(output / 'controls.json'), challenge(rows, expected, observed)),
            'different omission or substitution controls')
    return scenario, cases


def observations(root, output, tools):
    scenario, cases = original_observations(root, output)
    guards = preservation.verify(root, output / 'preservation')
    cases.extend({'family': 'typed-preservation', 'id': name, 'outcome': outcome} for name, outcome in guards.items())
    experiments = mutations.verify(root, output / 'mutations', tools['lean'], tools['sysroot'])
    expected = {r['fault']: r['kind'] for r in scenario['coin_mutations']}
    require(len(experiments) == len(expected) and equal({r['id']: r['outcome'] for r in experiments}, expected),
            'different mutation outcomes')
    cases.extend(experiments)
    families = dict(Counter(c['family'] for c in cases))
    require(set(families) == set(scenario['required_families']), 'missing or unexpected typed family')
    return families, cases


def artifacts(output):
    return [{'path': name, **review.content(output / name)} for name in sorted(archive_files(output) - {'receipt.json'})]


def verify(root, output, probe, vendor):
    require(probe == root / review.PROBE, 'wrong probe path')
    names = {'requests.jsonl', 'expected.jsonl', 'controls.json', 'campaign.json', 'receipt.json', 'preservation', 'mutations'} | {
        f'{key}.{suffix}' for key in COMMANDS for suffix in ('stdout', 'stderr')}
    require({p.name for p in output.iterdir()} == names, 'different campaign inventory')
    report = load(output / 'campaign.json')
    tools = report['tools']
    pin = tomllib.loads((root / 'toolchains.lock.toml').read_text())['lean']
    require(set(tools) == {'version', 'lean', 'sysroot', 'lake', 'python', 'pythonVersion'} and
            pin['source_commit'] in tools['version'] and pin['release'].lstrip('v') in tools['version'] and
            all(re.fullmatch('[0-9a-f]{64}', tools[k]) for k in ('lean', 'sysroot', 'lake', 'python')) and
            re.fullmatch(r'3\.\d+\.\d+', tools['pythonVersion']), 'wrong campaign toolchain')
    selected = inputs(root, probe, vendor)
    require(equal(report, dict(selected, tools=tools, commands=commands())), 'wrong campaign selection')
    families, cases = observations(root, output, tools)
    receipt = {'schemaVersion': 1, 'gate': GATE, 'status': 'passed', 'families': families,
               'executions': len(cases), 'cases': cases, 'artifacts': artifacts(output), 'failure': None}
    require(equal(load(output / 'receipt.json'), receipt), 'typed receipt differs')
    return {**selected, 'tools': tools, 'families': families, 'executions': len(cases),
            'receiptSha256': sha256(output / 'receipt.json')}


def run(root, output, arguments):
    require(root == ROOT and not output.is_relative_to(root), 'use this checkout and an external output directory')
    probe = arguments.probe.resolve(strict=True)
    require(probe == root / review.PROBE, 'build and select the typed coin probe')
    vendor = root / 'vendor/zebra'
    selected = inputs(root, probe, vendor)
    require(selected['contractDigest'] == arguments.expected_contract_digest, 'unexpected typed contract')
    _, _, rows = selection(root)
    payload = b''.join(encoded(q) for _, q in rows)
    (output / 'requests.jsonl').write_bytes(payload)
    expected = [reference.expected(q) for _, q in rows]
    (output / 'expected.jsonl').write_bytes(b''.join(map(encoded, expected)))
    tools = toolchain(root)
    for key, (cwd, argv) in COMMANDS.items():
        if key == 'reference':
            argv = [sys.executable, *argv[1:]]
        result = subprocess.run(argv, cwd=root / cwd, input=payload if key == 'probe' else None,
                                capture_output=True, timeout=300)
        for stream in ('stdout', 'stderr'):
            (output / (key + '.' + stream)).write_bytes(getattr(result, stream))
        require(result.returncode == 0, f'{key} exited {result.returncode}: see {key}.stdout and {key}.stderr')
    actual = [loads(line) for line in (output / 'probe.stdout').read_bytes().splitlines()]
    compare(rows, expected, actual)
    legacy.compare(root, actual[-1])
    (output / 'controls.json').write_bytes(encoded(challenge(rows, expected, actual)))
    preservation.run(root, output / 'preservation')
    mutations.run(root, output / 'mutations')
    families, cases = observations(root, output, tools)
    require(equal(selected, inputs(root, probe, vendor)) and equal(tools, toolchain(root)), 'campaign inputs changed')
    (output / 'campaign.json').write_bytes(encoded(dict(selected, tools=tools, commands=commands())))
    return families, cases, artifacts(output)
