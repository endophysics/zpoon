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
import v7_legacy_proofs as proofs
import v7_legacy_provider as provider
import v7_legacy_reference as reference
import v7_legacy_review as review
from v7_digest_json import encoded, equal, load, loads
from v7_digest_qualification import toolchain

GATE = 'v7-legacy'
ROOT = Path(__file__).resolve().parents[1]
CONTROLS = 'fixtures/v7-legacy/controls.json'
PROFILE = 'profiles/configured-regtest-nu7.json'
COMMANDS = {
    'build': ('lean', ['lake', 'build', 'v7_legacy_probe', 'v7_legacy_outcomes']),
    'proof-controls': ('.', ['python3', '-B', 'tests/v7_legacy_proofs_controls.py', '-v']),
    'outcomes': ('lean', [mutations.OUTCOME_BIN.removeprefix('lean/'), '<native>']),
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
            'outcomes': review.content(root / mutations.OUTCOME_BIN),
            'inputs': {name: review.content(root / name) for name in (*review.EXTRA, PROFILE, CONTROLS)},
            'generator': 'tools/v7_legacy_cases.py', 'oracle': 'tools/v7_legacy_reference.py',
            'claims': {c['declaration']: canonical_hash(c) for c in claims}}


def commands():
    return [{'cwd': cwd, 'argv': argv, 'stdin': {'probe': 'requests.jsonl', 'outcomes': 'outcomes.jsonl'}.get(key),
             'stdout': key + '.stdout', 'stderr': key + '.stderr', 'exit': 0}
            for key, (cwd, argv) in COMMANDS.items()]


def outcome_inputs(rows):
    by_id = {ident: request for ident, _, request in rows}
    return b''.join(encoded(by_id[ident]) for ident in mutations.CLASSIFICATIONS)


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
        other = next((candidate for j, reply in enumerate(actual) if i != j
                      and not equal(candidate := dict(reply, id=ident), expected[i])), None)
        require(other is not None, ident + ': no distinguishing substitution')
        for label, responses in (('omit', []), ('substitute', [other]), ('duplicate', [actual[i], actual[i]])):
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
    for key in ('outcomes', 'probe'):
        require(not (output / (key + '.stderr')).read_bytes(), key + ': unexpected stderr')
    require((output / 'outcomes.jsonl').read_bytes() == outcome_inputs(rows), 'different transcript witnesses')
    by_id = {response['id']: response for response in expected}
    classified = [mutations.classifications(by_id[ident]) for ident in mutations.CLASSIFICATIONS]
    require(equal([loads(line) for line in (output / 'outcomes.stdout').read_bytes().splitlines()], classified),
            'incorrect replay, association or driver classification')
    for key in ('reference', 'runner-controls', 'proof-controls'):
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
    cases.extend({'id': ident + '-' + label, 'family': 'legacy-classification', 'outcome': kind}
                 for ident, labels in mutations.CLASSIFICATIONS.items() for label, kind in labels.items())
    return scenario, rows, expected, cases


def observations(root, output, native, tools, selected):
    scenario, rows, responses, cases = original_observations(root, output)
    faults = provider.verify(root, output / 'provider', root / review.PROBE, native, rows, responses)
    for name in faults['cases']:
        kind = 'provider' if name == 'outage' else 'protocol' if name in provider.FAULTS else 'recovery'
        cases.append({'id': 'legacy-provider-' + name, 'family': faults['family'], 'outcome': kind})
    for group in ('runtime', 'refinement'):
        closure = load(output / 'mutations/module-artifacts' / group / 'inventory.json')
        require(closure['compiler'] == tools['lean'] and closure['sysroot'] == tools['sysroot'],
                'fresh closure uses a different toolchain')
    experiments = mutations.verify(root, output / 'mutations', rows, native)
    expected = {r['fault']: r['kind'] for r in scenario['legacy_mutations']}
    require(len(experiments) == len(expected) and equal({r['id']: r['outcome'] for r in experiments}, expected) and
            all(r['family'] == 'legacy-mutation' for r in experiments), 'different mutation outcomes')
    cases.extend(experiments)
    proof = proofs.verify(root, output / 'proofs', tools, selected['contractDigest'])
    require(equal(proof['claims'], selected['claims']), 'proof and execution claims differ')
    cases.extend({'id': 'legacy-proof-' + name, 'family': 'legacy-proof', 'outcome': outcome}
                 for name, outcome in [('fresh', 'qualified'), ('stale-owner', 'source-inventory'),
                                       ('sentinel', 'elaboration'), ('missing', 'live-inventory'),
                                       ('substituted', 'live-inventory'), ('extra', 'live-inventory'),
                                       ('restored', 'qualified')])
    families = dict(Counter(c['family'] for c in cases))
    require(set(families) == set(scenario['required_families']) and
            len({c['id'] for c in cases}) == len(cases), 'wrong family or case inventory')
    return families, cases, proof


def artifacts(output):
    return [{'path': name, **review.content(output / name)} for name in sorted(archive_files(output) - {'receipt.json'})]


def verify(root, output, probe, vendor, native):
    require(probe == root / review.PROBE, 'wrong probe path')
    names = {'requests.jsonl', 'expected.jsonl', 'controls.json', 'campaign.json', 'receipt.json', 'mutations',
             'proofs', 'outcomes.jsonl', 'provider', 'primitive-requests.jsonl', 'primitive-replies.jsonl'} | {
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
    require(equal(report, dict(selected, tools=tools, commands=commands(), proof=report['proof'])),
            'wrong campaign selection')
    families, cases, proof = observations(root, output, native, tools, selected)
    require(equal(report['proof'], proof), 'wrong proof prerequisite')
    receipt = {'schemaVersion': 1, 'gate': GATE, 'status': 'passed', 'families': families,
               'executions': len(cases), 'cases': cases, 'artifacts': artifacts(output), 'failure': None}
    require(equal(load(output / 'receipt.json'), receipt), 'legacy receipt differs')
    return {**selected, 'tools': tools, 'proof': proof, 'families': families, 'executions': len(cases),
            'receiptSha256': sha256(output / 'receipt.json')}


# The proxy only copies whole frames. It records both directions before releasing
# the reply; the original provider executes every request and supplies every result.
PROXY = '''import os, subprocess, sys\np = subprocess.Popen([os.environ["V7_NATIVE"], *sys.argv[1:]], stdin=subprocess.PIPE, stdout=subprocess.PIPE)\nwith open(os.environ["V7_REQUESTS"], "ab", buffering=0) as requests, open(os.environ["V7_REPLIES"], "ab", buffering=0) as replies:\n    for line in sys.stdin.buffer:\n        requests.write(line)\n        p.stdin.write(line); p.stdin.flush()\n        reply = p.stdout.readline()\n        if not reply: sys.exit(p.wait() or 1)\n        replies.write(reply)\n        sys.stdout.buffer.write(reply); sys.stdout.buffer.flush()\n'''


def run(root, output, arguments):
    require(root == ROOT and not output.is_relative_to(root), 'use this checkout and external output')
    probe, native = arguments.probe.resolve(), arguments.native.resolve(strict=True)
    require(probe == root / review.PROBE and os.access(native, os.X_OK), 'wrong executables')
    vendor = root / 'vendor/zebra'
    require(integrity.read_contract(root / 'requirements/current-contract.json')['digest'] ==
            arguments.expected_contract_digest, 'unexpected contract')
    _, _, rows = selection(root)
    before = canonical_hash(review.sources(root, vendor))
    tools = toolchain(root)
    cwd, argv = COMMANDS['build']
    build = subprocess.run(argv, cwd=root / cwd, capture_output=True, timeout=1200)
    for stream in ('stdout', 'stderr'):
        (output / ('build.' + stream)).write_bytes(getattr(build, stream))
    require(build.returncode == 0, 'legacy build failed')
    selected = inputs(root, probe, vendor, native)
    require(selected['sourceSha256'] == before and selected['contractDigest'] == arguments.expected_contract_digest,
            'build inputs changed')
    payload = b''.join(encoded(q) for _, _, q in rows)
    expected = [reference.expected(q) for _, _, q in rows]
    (output / 'requests.jsonl').write_bytes(payload)
    (output / 'expected.jsonl').write_bytes(b''.join(map(encoded, expected)))
    (output / 'primitive-requests.jsonl').write_bytes(b'')
    (output / 'primitive-replies.jsonl').write_bytes(b'')
    witnesses = outcome_inputs(rows)
    (output / 'outcomes.jsonl').write_bytes(witnesses)
    with tempfile.TemporaryDirectory() as temp:
        proxy = Path(temp) / 'native-proxy'
        proxy.write_text('#!' + sys.executable + '\n' + PROXY)
        proxy.chmod(0o700)
        env = dict(os.environ, V7_NATIVE=str(native), V7_REQUESTS=str(output / 'primitive-requests.jsonl'),
                   V7_REPLIES=str(output / 'primitive-replies.jsonl'))
        for key, (cwd, argv) in COMMANDS.items():
            if key == 'build':
                continue
            backend = proxy if key == 'probe' else native
            argv = [str(backend) if arg == '<native>' else arg for arg in argv]
            if argv[0] == 'python3':
                argv = [sys.executable, *argv[1:]]
            result = subprocess.run(argv, cwd=root / cwd, input={'probe': payload, 'outcomes': witnesses}.get(key),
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
    original_observations(root, output)
    provider.run(root, output / 'provider', probe, native, rows, expected)
    proofs.run(root, output / 'proofs', tools, arguments.expected_contract_digest)
    mutations.run(root, output / 'mutations', rows, native)
    families, cases, proof = observations(root, output, native, tools, selected)
    require(equal(selected, inputs(root, probe, vendor, native)) and equal(tools, toolchain(root)), 'inputs changed')
    (output / 'campaign.json').write_bytes(encoded(dict(selected, tools=tools, commands=commands(), proof=proof)))
    return families, cases, artifacts(output)
