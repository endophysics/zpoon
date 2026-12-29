"""Capture/reconsume one genuine V7 Ironwood SpendAuth comparison, not block publication."""
import argparse
from copy import deepcopy
from dataclasses import dataclass
from functools import cache
from itertools import islice
import json
import os
from pathlib import Path
import platform
import re
import subprocess
from time import monotonic_ns

import nu8_parallel_batch as batch
from redpallas.nu8_route_compare import bundle_calls, header
from redpallas.primitive import verify
from review_transport import digest, load, require, unique

ROOT = batch.ROOT
ARCHIVE = 'e2e8d2a89e53b13e3fd8bba03792b7a58cce01981e8d38a1d1f65a765240fc12'
ORIGINALS = {
    # Path and one-based line in the authenticated prior archive's cases directory.
    'original.request': ('worker-production/requests.jsonl', 6,
                         'c5c367775b668a6b14d3df490aed9ed5160f4a45126dbff89f364e0cb0d7127f'),
    'original.reply': ('worker-production/stdout.jsonl', 7,
                       '4425f4520fb0a4e683cae073b9efe94099fef7be412b7c9500df42482f2ce0c8'),
    'original.launch': ('worker-production/launch.json', None,
                        '81b7665a604ebf01fe9c4871b7d2ea60c87add1572849b52b831d54424d73086'),
    'h601.raw': ('h601.raw', None, 'f6f2124ecd4e811599414650685cef2cdce518b0bf8ad5f24034bfba4eba19cc'),
}
SCOPE = 'isolated original Action inputs and primitive controls; no block installation or individual evidence from aggregate success'
TEST_ARGV = ['--ignored', '--exact', 'tests::focused_entropy_replay']
EXECUTABLE_ARGS = {'production': [], 'test': TEST_ARGV}
BUILD_IDENTITIES = 'build-executables.json'
TEST_FILES = ('requests', 'replies', 'fills', 'stdout', 'stderr')
exact = batch.exact


def _original(out):
    for name, (_, _, seal) in ORIGINALS.items():
        exact(digest(out / name), seal, 'retained origin: ' + name)
    outer = load(out / 'original.request')
    raw = (out / 'h601.raw').read_bytes()
    result = load(out / 'original.reply')
    [attempt] = result['attempts']
    owner = attempt['scope']
    exact([outer['op'], outer['block'], outer['owner'][:2]],
          ['check', {'sourceHex': raw.hex(), 'receivedAt': attempt['receivedAt']},
           [owner['session'], owner['generation']]], 'retained check request and owner')
    exact([result['status'], attempt['height'], attempt['status'], attempt['generation'],
           owner['fingerprint'], owner['block']],
          ['checked', 601, 'ok', owner['generation'], ORIGINALS['h601.raw'][2], header(raw)],
          'checked attempt and exact source; not an installation')
    [job] = attempt['shielded']
    q, reply = job['request'], job['response']
    scope = q['scope']
    start, stop = map(int, scope['source'])
    exact([q['pool'], q['revision'], scope['cut']['height'], scope['owner']['version'],
           scope['owner']['transaction'], scope['owner']['original']],
          ['ironwood', 'PostNu6_3', '601', 7, int(scope['ordinal']), raw[start:stop].hex()],
          'original V7 Ironwood transaction')
    exact({k: scope['owner'][k] for k in owner}, owner, 'original native job owner')
    proof, signatures = bundle_calls(q, reply, raw, owner['generation'], 0)
    exact([proof, *((s['role'], s['index'], s['accepted']) for s in signatures)],
          [True, ('actionSignature', 0, True), ('actionSignature', 1, True), ('binding', None, True)],
          'original native role and verdict inventory')
    effect_start, effect_stop = map(int, scope['effect'][1])
    require(start <= effect_start < effect_stop <= stop and all(
        bytes.fromhex(s['key']) in raw[effect_start:effect_stop] for s in signatures[:2]),
        'original Action keys in effecting bytes')
    require(all(len({s[k] for s in signatures[:2]}) == 2 for k in ('key', 'message')), 'distinct keys and messages')
    return batch.Trial('h601', q, dict(owner=owner, receipt=reply), None)


@dataclass(frozen=True)
class Case:
    label: str
    request: dict
    truth: tuple[bool, bool]
    status: str
    encodings: tuple[bool, bool] = (True, True)
    intended: dict | None = None
    test_draw_stop: tuple[int, int] | None = None  # chunk start, observed randomBytes
    test_fills: tuple[tuple[int, int | None], ...] = ()  # requested bytes, supplied byte (or provider error)


def _cases(original):
    production = [Case('valid-' + mode, original.issue(mode, 2, 0 if mode == 'conditional' else 2),
                       (True, True), 'accepted') for mode in batch.MODES]
    for pos in (0, 1):
        for mode in batch.MODES:
            q = original.issue(mode, 2, 2)
            q['members'][pos]['message'] = q['members'][1-pos]['message']
            production.append(Case(f'wrong-message-{pos}-{mode}', q, (pos != 0, pos != 1), 'rejected'))
    malformed = original.issue('audit', 2, 2)
    malformed['members'][1]['signature'] = malformed['members'][1]['signature'][:64] + 'ff' * 32
    production.append(Case('malformed-after-valid-prefix', malformed, (True, False), 'rejected', (True, False)))
    quota = original.issue('conditional', 1, 1)
    first, second = quota['members']
    first['message'], second['message'] = second['message'], first['message']
    production.append(Case('later-chunk-quota-exhaustion', quota, (False, False), 'operational'))
    production.append(Case('audit-quota-before-first-chunk', original.issue('audit', 1, 1),
                           (True, True), 'operational'))
    issued = original.issue('conditional', 2, 0)
    stale = deepcopy(issued)
    stale['group']['generation'] -= 1
    foreign = deepcopy(issued)
    foreign['group']['session'] = str(int(issued['group']['session']) + 1)
    production.extend(Case(label, q, (True, True), 'accepted', intended=issued)
                      for label, q in [('stale-generation', stale), ('foreign-session', foreign)])
    test = [
        Case('duplicate-across-chunks', original.issue('conditional', 1, 0), (True, True),
             'operational', test_draw_stop=(1, 16), test_fills=((16, 1), (16, 1))),
        Case('zero-draw', original.issue('audit', 1, 2), (True, True), 'operational',
             test_draw_stop=(0, 16), test_fills=((16, 0),)),
        Case('provider-failure', original.issue('audit', 2, 2), (True, True), 'operational',
             test_draw_stop=(0, 0), test_fills=((32, None),)),
    ]
    return {'production': production, 'test': test}


def _rows(cases):
    return [(c.label, c.request) for c in cases]


def _test_run(out, cases, argv):
    (out / 'test.requests').write_bytes(b''.join(batch.wire(c.request) for c in cases))
    started = monotonic_ns()
    with (out / 'test.stdout').open('xb') as stdout, (out / 'test.stderr').open('xb') as stderr:
        result = subprocess.run(argv, cwd=ROOT, timeout=15, stdout=stdout, stderr=stderr,
                                env=dict(os.environ, NU8_SPEND_BATCH_TEST_EVIDENCE=str(out)), check=True)
    return dict(exit=result.returncode, elapsedNs=monotonic_ns() - started,
                files={k: batch.info(out / ('test.' + k)) for k in TEST_FILES})


def _test_read(out, cases, process):
    exact(process['files'], {k: batch.info(out / ('test.' + k)) for k in TEST_FILES}, 'test replay file seals')
    exact([process['exit'], (out / 'test.stderr').read_bytes()], [0, b''], 'test replay process result')
    require(type(process['elapsedNs']) is int and process['elapsedNs'] >= 0, 'test run duration')
    stdout = (out / 'test.stdout').read_text()
    require('running 1 test' in stdout and 'tests::focused_entropy_replay ... ok' in stdout,
            'test-only native evaluator did not execute')
    exact((out / 'test.requests').read_bytes(), b''.join(batch.wire(q) for _, q in _rows(cases)), 'test input')
    with (out / 'test.replies').open('rb') as replies, (out / 'test.fills').open('rb') as fills:
        for c in cases:
            reply, fill = replies.readline(), fills.readline()
            require(reply.endswith(b'\n') and fill.endswith(b'\n'), 'missing test frame')
            exact(json.loads(fill, object_pairs_hook=unique), [
                dict(requestedBytes=n, provided=None if b is None else bytes([b]).hex() * n)
                for n, b in c.test_fills], 'test-only provider transcript: ' + c.label)
            yield c.label, c.request, json.loads(reply, object_pairs_hook=unique), {}
        require(not replies.read() and not fills.read(), 'extra test frames')


def _sources():
    return {**batch._sources(), **{name: batch.info(ROOT / name) for name in (
        'tools/nu8_parallel_batch.py', 'tools/nu8_parallel_batch_focus.py',
        'tools/orchard_action_reference.py', 'tools/redpallas/primitive.py', 'tools/redpallas/nu8_route_compare.py')}}


def _executables(build):
    require(isinstance(build, dict) and build.keys() == EXECUTABLE_ARGS.keys(),
            'focused build executable inventory')
    result = {}
    for lane, args in EXECUTABLE_ARGS.items():
        record = build[lane]
        require(isinstance(record, dict) and record.keys() == {'path', 'bytes', 'sha256'} and
                isinstance(record['path'], str) and Path(record['path']).is_absolute() and
                type(record['bytes']) is int and record['bytes'] > 0 and
                isinstance(record['sha256'], str) and re.fullmatch('[0-9a-f]{64}', record['sha256']),
                'focused build executable identity: ' + lane)
        result[lane] = dict(argv=[record['path'], *args], bytes=record['bytes'], sha256=record['sha256'])
    return result


def check(out):
    run = load(out / 'run.json')
    build = out / BUILD_IDENTITIES
    # Paths identify historical selections; replay neither opens nor runs them.
    exact(run.get('buildIdentities'), batch.info(build), 'focused build identity seal')
    exact(run.get('executables'), _executables(load(build)), 'focused executable inventory or build identity')
    original = _original(out)
    cases = _cases(original)
    exact([run['algorithm'], run['archiveSha256'], run['sources']], [batch.ALGORITHM, ARCHIVE, _sources()],
          'focused execution identity or sources')
    exact(set(run['processes']), set(cases), 'process inventory')

    @cache
    def individual(key, message, signature):
        return verify('spendAuth', *map(bytes.fromhex, (key, message, signature)))

    samples = []
    for lane, lane_cases in cases.items():
        process = run['processes'][lane]
        observed = (batch._read(out, lane, _rows(lane_cases), process) if lane == 'production' else
                    _test_read(out, lane_cases, process))
        for c, (label, q, reply, clock) in zip(lane_cases, observed, strict=True):
            exact(tuple(individual(m['key'], m['message'], m['signature']) for m in q['members']), c.truth,
                  'independent affine verifier: ' + label)
            outcome = batch.consume(q, reply, list(c.truth), encodings=c.encodings, test_draw_stop=c.test_draw_stop)
            exact([outcome['status'], outcome['discrepancies']], [c.status, 0], label + ' batch verdict')
            refused = c.intended is not None
            if refused:
                # A well-formed alternate owner can get a worker result. It cannot satisfy the issued job.
                try:
                    batch._require_echo(c.intended, reply)
                except ValueError as error:
                    exact(str(error), 'certificate ownership and membership', label)
                else:
                    raise ValueError(label + ': misassociated certificate accepted')
            samples.append(dict(clock, case=label, lane=lane, mode=q['mode'], width=q['width'], quota=q['quota'],
                                callerRefused=refused, **outcome))
    report = dict(scope=SCOPE, samples=samples, archiveSha256=ARCHIVE, originalBlock=ORIGINALS['h601.raw'][2])
    if (out / 'comparison.json').is_file():
        exact(load(out / 'comparison.json'), report, 'focused report drift')
    return report


def run(out, retained, binary, test_binary, build_identities):
    build = build_identities.read_bytes()
    executables = _executables(json.loads(build, object_pairs_hook=unique))

    def verify_selected_binaries():
        for lane, path in [('production', binary), ('test', test_binary)]:
            actual = dict(argv=[str(path), *EXECUTABLE_ARGS[lane]], **batch.info(path))
            exact(actual, executables[lane], 'batch executable versus independent build: ' + lane)

    verify_selected_binaries()
    out.mkdir(parents=True, exist_ok=False)
    (out / BUILD_IDENTITIES).write_bytes(build)
    for name, (path, line, _) in ORIGINALS.items():
        with (retained / path).open('rb') as stream:
            original = stream.read() if line is None else next(islice(stream, line - 1, line))
        (out / name).write_bytes(original)
    cases = _cases(_original(out))
    sources = _sources()
    processes = {'production': batch._execute(out, 'production', _rows(cases['production']), binary),
                 'test': _test_run(out, cases['test'], executables['test']['argv'])}
    verify_selected_binaries()
    host = dict(system=platform.platform(), machine=platform.machine(), python=platform.python_version())
    batch.dump(out / 'run.json', dict(algorithm=batch.ALGORITHM, archiveSha256=ARCHIVE, host=host,
                                      sources=sources, executables=executables, processes=processes,
                                      buildIdentities=batch.info(out / BUILD_IDENTITIES)))
    result = check(out)
    batch.dump(out / 'comparison.json', result)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='operation', required=True)
    for name in ('run', 'check'):
        op = commands.add_parser(name)
        op.add_argument('--out', required=True, type=Path)
    for name in ('retained', 'binary', 'test-binary', 'build-identities'):
        commands.choices['run'].add_argument('--' + name, required=True, type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    result = (run(out, args.retained, args.binary.resolve(), args.test_binary.resolve(), args.build_identities)
              if args.operation == 'run' else check(out))
    print(json.dumps({lane: sum(s['lane'] == lane for s in result['samples']) for lane in ('production', 'test')}))


if __name__ == '__main__':
    main()
