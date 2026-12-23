"""Reconsume bounded Sapling evidence without executing a recorded command or following a recorded path."""
from collections import Counter
from contextlib import contextmanager
from hashlib import sha256
from io import BytesIO
import json
import math
from pathlib import Path
import re

from historical_capture import SessionCapture, records
from historical_v5_bytes import _strict_equal
import mixed_block_context as mixed
from observations import identity
from orchard_action_context import _encoded
from orchard_action_evidence import _one
from qualification import (QualificationError, discovery_command, discovery_identities, parse_unittest_count,
                           require, unittest_assessment, unittest_identities)
import sapling_components as components
import sapling_context as context
import sapling_evidence as retained

LANE = 'configured-regtest-nu63'
SEAL = 'sapling-selection.json'
HISTORY = 'retained/sapling-evidence.json'
FORKS = 'checked/sapling-context-evidence.json'
SNAPSHOT = 'snapshots/primary/0000000428-accepted/candidate'
CAPTURES = ('events.jsonl', 'input-files.jsonl', 'identities.json', 'identities-after.json', 'inputs/profile.json',
            *(f'inputs/corpus/{part}' for part in ('manifest.json', 'prefix.index.jsonl', 'controls.index.jsonl')),
            *(f'frames/{role}.jsonl' for role in ('primary-lean', 'primary-modern-primitives')),
            *(f'logs/{role}.{side}.raw' for role in ('primary-lean', 'primary-modern-primitives') for side in ('stdin', 'stdout')))
LEGACY_ROLES = frozenset({SEAL, HISTORY, FORKS, 'checked/generated/context.json', 'checked/generated/blocks/0000000429.raw',
                   *(f'checked/sapling-context-{actor}.{side}.raw' for actor in ('native', 'worker')
                     for side in ('stdin', 'stdout', 'stderr')),
                   *(f'checked/{label}-{part}.jsonl' for label in context.HISTORIES for part in ('initialize', 'attempts')),
                   *(f'{label}.{side}.log' for label in ('retained/test_sapling_evidence', 'checked/test_sapling_context',
                     'checked/generate-sapling-context', 'sapling-boundary', *('checked/' + x for x in context.HISTORIES))
                     for side in ('stdout', 'stderr')),
                   'sapling-boundary.process.json', *('loader/' + p for p in components.SOURCES)})
ROLES = LEGACY_ROLES | {f'{label}.discovery.{side}.log'
                        for label in ('retained/test_sapling_evidence', 'checked/test_sapling_context')
                        for side in ('stdout', 'stderr')}


def option(argv, flag):
    return Path(argv[_one((i for i, x in enumerate(argv) if x == flag), flag) + 1])


def identified(path, original):
    return {**identity(path), 'path': str(original)}


def roles(artifacts, original, *, legacy_linux=False):
    expected = LEGACY_ROLES if legacy_linux else ROLES
    actual = {item['path']: item for item in artifacts}
    require(len(actual) == len(artifacts) and set(actual) == {str(original / role) for role in expected},
            'Sapling missing, duplicate or foreign evidence role')
    return {role: actual[str(original / role)] for role in expected}


def successful(row, lane, workload, source, contract, toolchains):
    _strict_equal([row[k] for k in ('scenario', 'workload', 'status', 'failure', 'exitCode', 'sourceSha256',
                                   'contractSha256', 'toolchains')],
                  [lane, workload, 'passed', None, 0, source, contract, toolchains], lane + ' successful selection')
    require(type(row['executions']) is int and row['executions'] > 0 and row['executables'] and toolchains,
            lane + ' lacks successful work')


def _historical(root, directory, row):
    """Use retained originals, never absolute source/input paths from the supplied machine."""
    historical = directory / 'runtime'
    old = option(row['command'], '--output')
    _strict_equal(identified(historical / 'qualification.json', old / 'qualification.json'), row['receipt'], 'NU6.3 receipt')
    evidence = {item['path']: item for item in row['evidence']}
    local = []
    for role in CAPTURES:
        item = identity(historical / role)
        _strict_equal(evidence.get(str(old / role)), {**item, 'path': str(old / role)}, 'NU6.3 ' + role)
        local.append(item)
    tests = directory / components.TEST_REPORT
    _strict_equal(evidence.get(str(old.parent / tests.name)), identified(tests, old.parent / tests.name), 'NU6.3 Rust tests')
    profile_path = root / 'profiles' / (LANE + '.json')
    profile = identity(profile_path)
    original_profile = option(row['command'], '--profile')
    require(original_profile == option(row['command'], '--root') / 'profiles' / profile_path.name and
            {**profile, 'path': str(original_profile)} in row['inputs'], 'NU6.3 original profile absent')
    # Keep the original parameter pins. Only the checked profile/capture
    # copies are additional bindings; no recorded path is opened.
    bound = {**row, 'evidence': [profile, *local]}
    profile_data = mixed._profile(root, bound, LANE)
    corpus, manifest, index, controls = mixed._corpus_at(historical / 'inputs/corpus', bound, 'nu63')
    capture = SessionCapture.at(historical, 'primary-lean')
    transitions = mixed._transitions(capture, corpus, index, manifest, LANE)
    states, snapshots = mixed._states(historical, index, manifest, LANE)
    stage = mixed._Stage(LANE, bound, historical, corpus, manifest, profile_data, index, controls,
                         transitions, states, snapshots, mixed._snapshot_offsets(capture.paths['response']))
    return stage, mixed._load(tests, 'Sapling candidate tests')


class _Playback:
    def __init__(self, label, requests, replies):
        self.label, self.requests, self.replies = label, requests, replies
        self.calls = Counter()
        self.jobs_submitted = self.receipts_observed = 0

    def call(self, request):
        wire = request if isinstance(request, bytes) else _encoded(request)
        start, at = self.requests.tell(), self.replies.tell()
        require(self.requests.read(len(wire)) == wire, self.label + ': different request bytes')
        decoded, = records(wire)
        command = decoded['command']
        self.calls[command] += 1
        frames, digest = [], sha256()
        while True:
            line = self.replies.readline()
            require(line.endswith(b'\n'), self.label + ': incomplete reply')
            digest.update(line)
            frame, = records(line)
            _strict_equal(frame['schemaVersion'], 2, self.label + ' schema')
            frames.append(frame)
            if frame['outcome'] not in ('snapshot_begin', 'snapshot_page'):
                break
        snapshot = command == 'snapshot'
        require((snapshot and frames[0]['outcome'] == 'snapshot_begin' and frames[-1]['outcome'] == 'snapshot_end')
                or (not snapshot and len(frames) == 1), self.label + ': wrong reply framing')
        return (frames if snapshot else frames[0]), {
            'session': self.label, 'call': sum(self.calls.values()), 'responseFrames': len(frames),
            'request': {'offset': start, 'bytes': len(wire), 'sha256': sha256(wire).hexdigest()},
            'response': {'offset': at, 'bytes': self.replies.tell() - at, 'sha256': digest.hexdigest()}}


def test_counts(text, required, label):
    total, skipped = parse_unittest_count(text, label)
    lines = text.splitlines()
    passed = re.findall(r'^(test_[a-zA-Z0-9_]+) \(__main__\.\w+\.\1\) \.\.\. ok$', text, re.MULTILINE)
    require(skipped == 0 and total == len(passed) == len(required) and set(passed) == required and
            len(lines) == total + 5 and lines[total:total + 2] == ['', '-' * 70] and
            re.fullmatch(r'Ran \d+ tests in [\d.]+s', lines[-3]) and lines[-2:] == ['', 'OK'],
            label + ': required test results missing, duplicated, skipped or unsuccessful')
    return {'executions': total, 'testsRun': total, 'skipped': skipped, 'passedCases': sorted(passed)}


def _challenge_publication(checked, fork, evaluate, connect):
    """After authenticating the positive, replay the genuine session with only
    the final monetary field changed. _Playback hashes the edited response."""
    response = fork['frames']['installed']['response']
    live = fork['installation']['live']
    start = response['offset']
    stream = BytesIO((checked / 'sapling-context-worker.stdout.raw').read_bytes())
    stream.seek(start)
    original = stream.read(response['bytes'])
    require(sha256(original).hexdigest() == response['sha256'], 'Sapling snapshot frame differs')
    field = b'"saplingValueBalance":'
    old = field + str(live['after']).encode()
    require(original.count(old) == 1, 'Sapling monetary field not unique in final snapshot')
    trailer = stream.read()

    @contextmanager
    def changed(role):
        with connect(role) as actor:
            if role == 'worker':
                actor.replies = stream
            yield actor

    checks = []
    for fault, amount in (('omit-debit', live['before']),
                          ('reverse-debit', live['before'] + fork['installation']['blockNet']),
                          ('one-zatoshi', live['after'] + 1), ('missing-amount', None)):
        if amount is None:
            altered = original.replace(old + b',', b'') if old + b',' in original else original.replace(b',' + old, b'')
            reason = 'missing or untyped saplingValueBalance'
        else:
            altered = original.replace(old, field + str(amount).encode())
            reason = 'Sapling installed delta: JSON value differs'
        digest = sha256(altered).hexdigest()
        require(digest != response['sha256'], fault + ': unchanged monetary challenge')
        stream.seek(start)
        stream.write(altered)
        stream.write(trailer)
        stream.truncate()
        stream.seek(0)
        try:
            evaluate(changed)
        except QualificationError as exc:
            require(str(exc) == 'Sapling V5 live: ' + reason,
                    fault + ': incidental refusal: ' + str(exc))
            checks.append({'id': 'installed-' + fault, 'class': 'semantic-observer-refusal',
                           'observed': amount, 'responseSha256': digest, 'reason': str(exc)})
        else:
            raise QualificationError(fault + ': accepted incorrect Sapling installation')
    return checks


def recover(root, runtime, directory, observation, row, command, programs, artifacts, source, contract, *, legacy_linux=False):
    """Build expected reports from process output and the sealed primary session, not its summaries."""
    original = option(command, '--output')
    old_stage = option(row['command'], '--output')
    old_root = option(row['command'], '--root')
    old_corpus = option(row['command'], '--corpus')
    require(option(command, '--root') == old_root and option(command, '--inputs') / 'corpora/nu63' == old_corpus,
            'Sapling selected different roots')
    items = roles(artifacts, original, legacy_linux=legacy_linux)
    for role, item in items.items():
        path = runtime / role
        require(path.resolve(strict=True) == path, 'Sapling evidence role redirected: ' + role)
        _strict_equal(item, identified(path, original / role), 'Sapling ' + role)
    for name, digest in components.SOURCES.items():
        require(items['loader/' + name]['sha256'] == digest, 'Sapling constructor changed: ' + name)
    _strict_equal(mixed._load(runtime / SEAL, SEAL), {'source': source, 'contract': contract,
                  'authority': identified(observation, option(command, '--nu63-observation'))}, 'Sapling authority')
    stage, native = _historical(root, directory, row)
    def binary(path, *, executable=True):
        return _one((e for e in row['executables'] if e['path'] == str(path)), str(path))

    def program(flag, name):
        path = option(command, flag)
        require(path.name == name, 'Sapling wrong program: ' + flag)
        return _one((p for p in programs if p['path'] == str(path)), flag)

    def logical(item):
        path = Path(item['path'])
        for local, recorded in ((stage.runtime, old_stage), (runtime, original), (root, old_root)):
            if path.is_relative_to(local):
                return {**item, 'path': str(recorded / path.relative_to(local))}
        return item

    def script(name):
        return logical(identity(root / name))

    profile_path = root / 'profiles' / (LANE + '.json')
    inputs, authority = components.sealed(stage, profile_path, executable=binary)
    inputs = [logical(item) for item in inputs]
    for i in range(3, 6):
        inputs[i] = {**inputs[i], 'path': str(old_corpus / Path(inputs[i]['path']).name)}
        require(inputs[i] in row['inputs'], 'Sapling retained index not sealed as original')
    for holder, field in ((authority, 'profile'), (authority, 'sdkLock'), (authority['loader'], 'zebra'),
                          (authority['protocol'], 'artifact')):
        holder[field] = logical(holder[field])
    providers = [program('--mixed-probe', 'mixed_block_commitments_probe'), program('--sha-backend', 'sha256-batch'),
                 program('--blake-backend', 'blake2b256-batch'), program('--note-tree-backend', 'historical-canopy-reference')]
    generator = program('--action-context-generator', 'historical-nu5-fixture')
    component = program('--sapling-boundary', 'sapling_boundary')
    _strict_equal(authority['executables']['canopy'], providers[-1], 'Sapling native selection')
    _strict_equal(binary(stage.transitions[428][5]['historyStage']['backend']), providers[2], 'Sapling history backend')
    profile = profile_path.read_bytes()
    checked = runtime / 'checked'
    here = original / 'checked'
    history, forks = (mixed._load(runtime / name, name) for name in (HISTORY, FORKS))

    def process(label, argv, group='checked'):
        return {'command': argv, 'label': label, 'exitCode': 0,
                **{side: items[f'{group}/{label}.{side}.log'] for side in ('stdout', 'stderr')}}

    def unittest(group, label, expected, family, report, identifier):
        test = script('tests/' + label + '.py')
        case = process(label, [command[0], '-B', test['path'], '-v'], group)
        require(case['stdout']['bytes'] == 0, label + ': unexpected stdout')
        text = (runtime / group / (label + '.stderr.log')).read_text(encoding='utf-8')
        counts = test_counts(text, expected, label)
        if legacy_linux:
            # This producer recorded the exact test transcript, not a discovery subprocess.
            return {**case, **counts, 'script': test}
        path = Path(test['path'])
        scan = process(label + '.discovery', discovery_command(command[0], path, ()), group)
        inventory = ''.join((runtime / group / f'{label}.discovery.{side}.log').read_text(encoding='utf-8')
                            for side in ('stdout', 'stderr'))
        passed = unittest_identities(text, label, counts['testsRun'], label)
        require(passed == discovery_identities(path, inventory), label + ': execution differs from discovery')
        # Duration is recorded telemetry, not evidence that any test ran.
        elapsed = _one((r for r in report['cases'] if r['id'] == identifier), label)['wallSeconds']
        require(type(elapsed) is float and math.isfinite(elapsed) and elapsed >= 0, label + ': invalid duration')
        return {**case, **counts, 'script': test, 'passedTestIds': passed, 'discovery': scan,
                'wallSeconds': elapsed, **unittest_assessment(path, family)}

    accepted = retained.evaluate(stage, profile)
    for case in accepted:
        case['raw'] = logical(case['raw'])
    test = unittest('retained', 'test_sapling_evidence', retained._REQUIRED_TESTS,
                    'sapling-independent-controls', history, retained._TEST)
    original_inputs = [*inputs, script('tools/sapling_evidence.py'), script('tools/sapling_reference.py'),
                       script('tools/sapling_relation_reference.py'), *(r['raw'] for r in accepted), test['script']]
    accepted.append({**test, 'id': retained._TEST, 'receiptLevel': 'standalone-reference'})
    expected_history = {'cases': accepted, 'authorities': {**authority, 'inputs': original_inputs},
        'families': {'sapling-source-inventory': len(retained._SOURCES),
                     'sapling-native-authorization': len(retained._SOURCES) - 1,
                     'sapling-negative-continuation': 1, 'sapling-independent-controls': test['executions']},
        'scope': 'independent source comparison and batch observations; not proof soundness or per-proof verdicts'}
    raw, manifest, raw_id = context._generated(checked / 'generated')
    require(raw_id['sha256'] != stage.index[429]['rawSha256'], 'Sapling fork aliases original')
    prefix = 'inputs/corpus/prefix.index.jsonl'
    launches, histories = [], []

    @contextmanager
    def connect(role):
        label = 'sapling-context-' + role
        paths = {side: items[f'checked/{label}.{side}.raw'] for side in ('stdin', 'stdout', 'stderr')}
        with (checked / (label + '.stdin.raw')).open('rb') as requests, (checked / (label + '.stdout.raw')).open('rb') as replies:
            session = _Playback(label, requests, replies)
            yield session
            closed, _ = session.call({'schemaVersion': 2, 'command': 'close'})
            _strict_equal(closed, {'schemaVersion': 2, 'outcome': 'closed'}, label + ' close')
            require(not requests.read(1) and not replies.read(1), label + ': trailing session bytes')
        argv = ([authority['executables']['worker']['path']] if role == 'worker' else
                [providers[-1]['path'], '--primitives', '--profile', authority['profile']['path'],
                 '--prefix-index', str(old_stage / prefix)])
        pid = _one((l['pid'] for l in forks['launches'] if l['label'] == label), label)
        require(type(pid) is int and pid > 0, label + ': missing process identity')
        launches.append({'label': label, 'command': argv, 'pid': pid, 'calls': dict(session.calls),
                         'replies': dict(session.calls), 'jobsSubmitted': session.jobs_submitted,
                         'receiptsObserved': session.receipts_observed, **paths})

    def history_rows(attempts, label, inventories):
        init, stdin = label + '-initialize.jsonl', label + '-attempts.jsonl'
        require((checked / init).read_bytes() == stage.transitions[0][0], label + ': initialization differs')
        with (checked / stdin).open('rb') as stream:
            for i, (_, _, frame) in enumerate(attempts):
                require(stream.readline() == json.dumps(frame, sort_keys=True, separators=(',', ':')).encode() + b'\n',
                        f'{label}: attempt {i} differs')
            require(not stream.read(1), label + ': extra attempt')
        argv = [*(p['path'] for p in providers[:3]), '--sapling-history', str(here / init), '--note-tree', providers[3]['path']]
        histories.append({**process(label, argv), 'stdin': items['checked/' + stdin], 'timeoutSeconds': 600, 'timedOut': False})
        return context.check_history(stage, attempts, label, checked / (label + '.stdout.log'), inventories)

    counts, native_cases = components.native_cases(stage, native)
    captures = components.fixture_openings(native_cases)
    stage_hash = identity(observation)['sha256']

    def evaluate(open_actor):
        return context.evaluate(stage, profile, raw, logical(raw_id), authority, open_actor,
                                history_rows, stage_hash, captures)

    cases = evaluate(connect)
    fork = _one((case for case in cases if case['id'] == context._ACCEPT), 'Sapling V5 installation')
    checks = _challenge_publication(checked, fork, evaluate, connect)
    test = unittest('checked', 'test_sapling_context', context.REQUIRED_TESTS,
                    'sapling-context-controls', forks, context._CONTROLS)
    cases.append({**test, 'id': context._CONTROLS, 'families': ['sapling-context-controls']})
    families = Counter(f for c in cases for f in c['families'] for _ in range(c['executions']))
    block_ids = [{**identity(stage.corpus / stage.index[h]['path']), 'path': str(old_corpus / stage.index[h]['path'])}
                 for h in range(430)]
    generated = process('generate-sapling-context', [generator['path'], '--sapling-context', authority['profile']['path'],
                                                     str(old_corpus), str(here / 'generated')])
    expected_forks = {'cases': cases, 'families': dict(families), 'authorities': authority, 'launches': launches,
                      'histories': histories, 'manifest': logical(manifest), 'checkedProviders': providers,
                      'generator': {**generated, 'timedOut': False, 'timeoutSeconds': 600},
                      'inputs': [*inputs, generator, providers[2], logical(identity(stage.runtime / prefix)),
                                 script('tools/sapling_context.py'), script('tools/sapling_reference.py'),
                                 script('tools/sapling_balance_reference.py'), *block_ids, test['script']],
                      'scope': 'fresh generated V5 verifier and checked actors; batch rejection is not an individual proof verdict'}
    return (history, forks), (expected_history, expected_forks), stage, native, component, counts, native_cases, checks
