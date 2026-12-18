"""Qualification of resolved-input V7 legacy execution and its primitive transcript."""
from collections import Counter
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import tempfile
import tomllib

import integrity
from observations import canonical_hash, sha256
from review_transport import archive_files, require
import v7_legacy_cases as corpus
import v7_legacy_mutations as mutations
import v7_legacy_reference as reference
import v7_legacy_review as review
from v7_digest_json import encoded, equal, load, loads
from v7_digest_qualification import toolchain

GATE = 'v7-legacy'
ROOT = Path(__file__).resolve().parents[1]
CONTROLS = 'fixtures/v7-legacy/controls.json'
PROFILE = 'profiles/configured-regtest-nu7.json'
COMMANDS = {
    'build': ('lean', ['lake', 'build', 'v7_legacy_probe']),
    'audit': ('lean', ['lake', 'env', 'lean', 'Tests/V7LegacyDependencies.lean']),
    'example': ('examples/downstream', ['lake', 'env', 'lean', 'V7Legacy.lean']),
    'runner-controls': ('.', ['python3', '-B', 'tests/v7_legacy_runner_controls.py', '-v']),
    'reference': ('.', ['python3', '-B', 'tests/v7_legacy_reference_controls.py', '-v']),
    'probe': ('lean', [review.PROBE.removeprefix('lean/'), '<native>']),
}


def selection(root):
    model = load(root / 'requirements/model.json')
    scenario, = [s for s in model['scenarios'] if s['id'] == 'scenario:experimental-' + GATE]
    controls = load(root / CONTROLS)
    require(sha256(root / CONTROLS) == scenario['legacy_controls_sha256'], 'wrong legacy controls')
    rows = corpus.cases()
    require(len({ident for ident, _, _ in rows}) == len(rows) and
            all(ident == q['id'] for ident, _, q in rows) and
            equal(controls['cases'], [{'id': ident, 'family': family} for ident, family, _ in rows]) and
            controls['canonical_case_json_sha256'] == canonical_hash(rows), 'different request inventory')
    require(equal(scenario['legacy_mutations'], mutations.inventory()), 'wrong mutation inventory')
    return scenario, controls, rows


def inputs(root, probe, vendor, native):
    contract = integrity.read_contract(root / 'requirements/current-contract.json')
    rows = review.sources(root, vendor)
    pin = load(root / 'requirements/vendor-zebra.json')
    require(dict(rows)['vendor/zebra'] == pin['contentSha256'], 'wrong Zebra source')
    claims = [c for c in contract['claims'] if c['rule'] == 'rule:transaction:experimental-v7-legacy']
    require(claims and all(set(c['axioms']) <= {'Classical.choice', 'propext', 'Quot.sound'} for c in claims),
            'missing or nonstandard legacy claims')
    return {'sourceSha256': canonical_hash(rows), 'contractDigest': contract['digest'],
            'probe': review.content(probe), 'native': review.content(native), 'zipRevision': review.base.PIN,
            'inputs': {name: review.content(root / name) for name in (*review.EXTRA, PROFILE, CONTROLS)},
            'generator': 'tools/v7_legacy_cases.py', 'oracle': 'tools/v7_legacy_reference.py',
            'claims': {c['declaration']: canonical_hash(c) for c in claims}}


def commands():
    return [{'cwd': cwd, 'argv': argv, 'stdin': 'requests.jsonl' if key == 'probe' else None,
             'stdout': key + '.stdout', 'stderr': key + '.stderr', 'exit': 0}
            for key, (cwd, argv) in COMMANDS.items()]


def audit_lines(controls):
    return [*('v7-legacy: audited ' + name for name in controls['audited']),
            *(f'v7-legacy: {name} -> {dep}' for name, deps in controls['dependencies'].items() for dep in deps),
            *('v7-legacy: independent ' + name for name in controls['specifications'])]


def compare(rows, expected, actual):
    require(len(rows) == len(expected) == len(actual), 'incomplete response sequence')
    cases = []
    for (ident, family, _), target, observed in zip(rows, expected, actual, strict=True):
        require(equal(target, observed), ident + ': different legacy execution response')
        cases.append({'id': ident, 'family': 'legacy-' + family,
                      'outcome': target.get('error', 'conditional-legacy')})
    return cases


def challenge(rows, expected, actual):
    controls = []
    for i, (ident, _, _) in enumerate(rows):
        others = [dict(reply, id=ident) for j, reply in enumerate(actual) if i != j and
                  not equal(dict(reply, id=ident), expected[i])]
        require(others, ident + ': no distinguishing substitution')
        for label, responses in (('omit', []), ('substitute', [others[0]]), ('duplicate', [actual[i], actual[i]])):
            try:
                compare([rows[i]], [expected[i]], responses)
            except ValueError:
                controls.append([ident, label])
            else:
                raise ValueError(ident + ': accepted ' + label)
    return controls


def primitive_records(rows, expected):
    records = []
    for (_, _, q), response in zip(rows, expected, strict=True):
        for record in response.get('coverage', response.get('attempts', [])):
            for index, event in enumerate(record['events']):
                if event['kind'] == 'attempt':
                    continue
                require(event['kind'] in ('verify', 'hash'), 'unexpected event')
                pending = dict(event)
                result = pending['result'] if event['kind'] == 'verify' else pending['output']
                pending['result' if event['kind'] == 'verify' else 'output'] = False if event['kind'] == 'verify' else ''
                context = {'id': q['id'], 'job': q['job'], 'occurrence': record['occurrence'],
                           'index': record['index'], 'event': index, 'message': record['message']}
                request = {'kind': 'event', 'context': context, 'event': pending}
                records.append(([request], [{'request': request, 'result': result}]))
    return records


def check_primitives(rows, expected, requests, replies):
    target = primitive_records(rows, expected)
    require(len(target) == len(requests) == len(replies), 'primitive transcript cardinality')
    for (wanted_request, wanted_reply), request, reply in zip(target, requests, replies, strict=True):
        require(equal(wanted_request, request) and equal(wanted_reply, reply), 'primitive exchange differs')
        event = request[0]['event']
        if event['kind'] == 'hash':
            data = bytes.fromhex(event['input'])
            algorithm = event['algorithm']
            if algorithm == 'hash160':
                digest = hashlib.new('ripemd160', hashlib.sha256(data).digest()).hexdigest()
            elif algorithm == 'hash256':
                digest = hashlib.sha256(hashlib.sha256(data).digest()).hexdigest()
            else:
                digest = hashlib.new(algorithm, data).hexdigest()
            require(reply[0]['result'] == digest, 'incorrect native hash')
    require(target, 'no native primitive exchanges')


def challenge_primitives(rows, expected, requests, replies):
    require(len(requests) > 1, 'primitive substitution needs distinct exchanges')
    other = next((i for i in range(1, len(requests))
                  if not equal(requests[0], requests[i]) or not equal(replies[0], replies[i])), None)
    require(other is not None, 'primitive substitution needs distinct exchanges')
    bad_request = list(requests)
    bad_reply = list(replies)
    bad_request[0], bad_reply[0] = requests[other], replies[other]
    controls = []
    for label, req, rep in (
            ('omit', requests[1:], replies[1:]),
            ('substitute', bad_request, bad_reply),
            ('duplicate', [requests[0], *requests], [replies[0], *replies])):
        try:
            check_primitives(rows, expected, req, rep)
        except ValueError:
            controls.append(label)
        else:
            raise ValueError('accepted primitive ' + label)
    return controls


def original_observations(root, output):
    scenario, controls, rows = selection(root)
    expected = [reference.expected(q) for _, _, q in rows]
    require((output / 'requests.jsonl').read_bytes() == b''.join(encoded(q) for _, _, q in rows), 'changed requests')
    require((output / 'expected.jsonl').read_bytes() == b''.join(map(encoded, expected)), 'changed expectations')
    for key in ('audit', 'probe', 'example'):
        require(not (output / (key + '.stderr')).read_bytes(), key + ': unexpected stderr')
    require((output / 'audit.stdout').read_text().splitlines() == audit_lines(controls), 'different audit')
    require(not (output / 'example.stdout').read_bytes(), 'unexpected downstream diagnostics')
    for key in ('reference', 'runner-controls'):
        transcript = (output / (key + '.stderr')).read_text()
        passed = re.findall(r'^(test_\w+) \(.+\) \.\.\. ok$', transcript, re.MULTILINE)
        require(not (output / (key + '.stdout')).read_bytes() and
                passed == controls[key] and passed and
                re.search(rf'^Ran {len(passed)} tests? in [0-9.]+s\n\nOK\n\Z', transcript, re.MULTILINE),
                key + ': missing, failed or unexpected controls')
    build = (output / 'build.stdout').read_text() + (output / 'build.stderr').read_text()
    require('Build completed successfully' in build and 'error:' not in build, 'missing component build')
    actual = [loads(line) for line in (output / 'probe.stdout').read_bytes().splitlines()]
    cases = compare(rows, expected, actual)
    requests = [loads(line) for line in (output / 'primitive-requests.jsonl').read_bytes().splitlines()]
    replies = [loads(line) for line in (output / 'primitive-replies.jsonl').read_bytes().splitlines()]
    check_primitives(rows, expected, requests, replies)
    require(equal(load(output / 'controls.json'),
                  {'responses': challenge(rows, expected, actual),
                   'primitives': challenge_primitives(rows, expected, requests, replies)}),
            'different comparator controls')
    return scenario, rows, cases


def observations(root, output, native, tools):
    scenario, rows, cases = original_observations(root, output)
    for group in ('runtime', 'refinement'):
        closure = load(output / 'mutations/module-artifacts' / group / 'inventory.json')
        require(closure['compiler'] == tools['lean'] and closure['sysroot'] == tools['sysroot'],
                'fresh closure uses a different toolchain')
    experiments = mutations.verify(root, output / 'mutations', rows, native)
    expected = {r['fault']: r['kind'] for r in scenario['legacy_mutations']}
    require(len(experiments) == len(expected) and equal({r['id']: r['outcome'] for r in experiments}, expected) and
            all(r['family'] == 'legacy-mutation' for r in experiments), 'different mutation outcomes')
    cases.extend(experiments)
    families = dict(Counter(c['family'] for c in cases))
    require(set(families) == set(scenario['required_families']), 'wrong family inventory')
    return families, cases


def artifacts(output):
    return [{'path': name, **review.content(output / name)} for name in sorted(archive_files(output) - {'receipt.json'})]


def verify(root, output, probe, vendor, native):
    require(probe == root / review.PROBE, 'wrong probe path')
    names = {'requests.jsonl', 'expected.jsonl', 'controls.json', 'campaign.json', 'receipt.json', 'mutations',
             'primitive-requests.jsonl', 'primitive-replies.jsonl'} | {
                 f'{key}.{suffix}' for key in COMMANDS for suffix in ('stdout', 'stderr')}
    require({p.name for p in output.iterdir()} == names, 'different campaign inventory')
    report = load(output / 'campaign.json')
    tools = report['tools']
    pin = tomllib.loads((root / 'toolchains.lock.toml').read_text())['lean']
    require(set(tools) == {'version', 'lean', 'sysroot', 'lake', 'python', 'pythonVersion'} and
            pin['source_commit'] in tools['version'] and pin['release'].lstrip('v') in tools['version'] and
            all(re.fullmatch('[0-9a-f]{64}', tools[k]) for k in ('lean', 'sysroot', 'lake', 'python')) and
            re.fullmatch(r'3\.\d+\.\d+', tools['pythonVersion']), 'wrong toolchain')
    selected = inputs(root, probe, vendor, native)
    require(equal(report, dict(selected, tools=tools, commands=commands())), 'wrong campaign selection')
    families, cases = observations(root, output, native, tools)
    receipt = {'schemaVersion': 1, 'gate': GATE, 'status': 'passed', 'families': families,
               'executions': len(cases), 'cases': cases, 'artifacts': artifacts(output), 'failure': None}
    require(equal(load(output / 'receipt.json'), receipt), 'legacy receipt differs')
    return {**selected, 'tools': tools, 'families': families, 'executions': len(cases),
            'receiptSha256': sha256(output / 'receipt.json')}


# The proxy only copies whole frames. It records both directions before releasing
# the reply; the original provider executes every request and supplies every result.
PROXY = '''import os, subprocess, sys\np = subprocess.Popen([os.environ["V7_NATIVE"], *sys.argv[1:]], stdin=subprocess.PIPE, stdout=subprocess.PIPE)\nwith open(os.environ["V7_REQUESTS"], "ab", buffering=0) as requests, open(os.environ["V7_REPLIES"], "ab", buffering=0) as replies:\n    for line in sys.stdin.buffer:\n        requests.write(line)\n        p.stdin.write(line); p.stdin.flush()\n        reply = p.stdout.readline()\n        if not reply: sys.exit(p.wait() or 1)\n        replies.write(reply)\n        sys.stdout.buffer.write(reply); sys.stdout.buffer.flush()\n'''


def run(root, output, arguments):
    require(root == ROOT and not output.is_relative_to(root), 'use this checkout and external output')
    probe, native = arguments.probe.resolve(strict=True), arguments.native.resolve(strict=True)
    require(probe == root / review.PROBE and os.access(native, os.X_OK), 'wrong executables')
    vendor = root / 'vendor/zebra'
    selected = inputs(root, probe, vendor, native)
    require(selected['contractDigest'] == arguments.expected_contract_digest, 'unexpected contract')
    _, _, rows = selection(root)
    payload = b''.join(encoded(q) for _, _, q in rows)
    expected = [reference.expected(q) for _, _, q in rows]
    (output / 'requests.jsonl').write_bytes(payload)
    (output / 'expected.jsonl').write_bytes(b''.join(map(encoded, expected)))
    (output / 'primitive-requests.jsonl').write_bytes(b'')
    (output / 'primitive-replies.jsonl').write_bytes(b'')
    tools = toolchain(root)
    with tempfile.TemporaryDirectory() as temp:
        proxy = Path(temp) / 'native-proxy'
        proxy.write_text('#!' + sys.executable + '\n' + PROXY)
        proxy.chmod(0o700)
        env = dict(os.environ, V7_NATIVE=str(native), V7_REQUESTS=str(output / 'primitive-requests.jsonl'),
                   V7_REPLIES=str(output / 'primitive-replies.jsonl'))
        for key, (cwd, argv) in COMMANDS.items():
            argv = [str(proxy) if arg == '<native>' else arg for arg in argv]
            if key in ('reference', 'runner-controls'):
                argv = [sys.executable, *argv[1:]]
            result = subprocess.run(argv, cwd=root / cwd, input=payload if key == 'probe' else None,
                                    capture_output=True, timeout=300, env=env)
            for stream in ('stdout', 'stderr'):
                (output / (key + '.' + stream)).write_bytes(getattr(result, stream))
            require(result.returncode == 0, f'{key} exited {result.returncode}')
    actual = [loads(line) for line in (output / 'probe.stdout').read_bytes().splitlines()]
    compare(rows, expected, actual)
    requests = [loads(line) for line in (output / 'primitive-requests.jsonl').read_bytes().splitlines()]
    replies = [loads(line) for line in (output / 'primitive-replies.jsonl').read_bytes().splitlines()]
    check_primitives(rows, expected, requests, replies)
    (output / 'controls.json').write_bytes(encoded(
        {'responses': challenge(rows, expected, actual),
         'primitives': challenge_primitives(rows, expected, requests, replies)}))
    mutations.run(root, output / 'mutations', rows, native)
    families, cases = observations(root, output, native, tools)
    require(equal(selected, inputs(root, probe, vendor, native)) and equal(tools, toolchain(root)), 'inputs changed')
    (output / 'campaign.json').write_bytes(encoded(dict(selected, tools=tools, commands=commands())))
    return families, cases, artifacts(output)
