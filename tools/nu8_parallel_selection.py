#!/usr/bin/env python3
"""Run or review real serial/parallel selection on the curated funded H599 cut."""

import argparse
from hashlib import sha256
from pathlib import Path
from shutil import copyfile
from time import monotonic_ns

from bonsai_session import Session
from nu8_acceptance_exact import exact
from nu8_acceptance_identity import info
import nu8_acceptance_trees as trees
from nu8_generated_selection import ROLES
import nu8_selection_campaign as producer
from nu8_selection_capsule import load
import nu8_selection_observations as observations
import nu8_selection_scenarios as cases

ROOT = Path(__file__).resolve().parents[1]
PROFILE = ROOT / 'fixtures/nu8-acceptance/configured-regtest-nu8-history.json'
NAME = 'funded'
CUT = cases.ROOTS[NAME]
FORMAT = 'nu8-parallel-selection-v2'
MODES = ('serial', 'parallel')
CAMPAIGN = {
    cases.X: 'funded-competitor-00-live-competing-h600',
    cases.Y: 'funded-competitor-01-live-competing-h601',
    cases.L0: 'funded-cold-00-live-h600',
    cases.L1: 'funded-cold-01-live-h601',
    cases.FALSE: 'funded-04-live-h602-bad-binding',
    cases.L2: 'funded-cold-02-live-h602',
}
ORIGINALS = {
    **{f'LivePrefix/{name}': f'LivePrefix/{name}' for name in producer.LEGACY_PINS},
    'LivePrefix/suffix.json': 'LiveFixtures/suffix.json',
    'ShieldedFixtures/live-h602-ironwood.json': 'ShieldedFixtures/live-h602-ironwood.json',
    **{f'MixedFixtures/{name}.raw': f'MixedFixtures/{name}.raw' for name in CAMPAIGN},
}
INSTALL = 'funded-rival'
ABORT = 'funded-abort'
REPLACE = 'funded-shielded'
STALE = ('aborted-ticket-stale', 'pre-replacement-ticket-stale')


def _script(blocks):
    script = cases.Script(blocks)
    settled = cases.raw(blocks[cases.X])[4:36][::-1].hex()
    script.policy('funded-cut', anchor={'height': CUT, 'block': settled}, retained=CUT, undo=2)
    script.admit(cases.X)
    script.inspect(cases.X)
    script.receive(cases.Y, cases.X)
    script.admit(cases.L0)
    script.inspect(cases.L0)
    script.admit(cases.L1, cases.L0)
    script.inspect(cases.L1)
    script.check(cases.Y)
    script.inspect(cases.Y)
    script.plan('funded-tie')
    script.publish(INSTALL, cases.Y, 2)
    script.receive(cases.FALSE, cases.L1)
    script.check(cases.FALSE, 'rejected', reason='shielded authorization')
    script.admit(cases.L2, cases.L1)
    script.inspect(cases.L2)
    script.plan('funded-rerank')
    # The H602 validator's attempt-budget gate refuses before its collector.
    # H600 and H601 have already been privately rebuilt on the competing path.
    script.publish(ABORT, cases.L2, 2, budget=2, status='blocked')
    script.plan('funded-retry')
    script.publish(STALE[0], cases.L2, 0, status='stale', ticket='funded-rerank')
    script.publish(REPLACE, cases.L2, 3)
    script.plan('after-replacement')
    script.publish(STALE[1], cases.L2, 0, status='stale', ticket='funded-retry')
    script.publish('current-ticket-live', cases.L2, 0)
    return script


def _originals(inputs):
    paths = {name: inputs / source for name, source in ORIGINALS.items()}
    paths['LivePrefix/profile.json'] = PROFILE
    return paths


def _qualified(inputs, retained):
    """Use exactly the chosen raw frames, tied to the old acceptance observations."""
    producer.check_inputs(ROOT, retained, NAME)
    manifest = cases.data(retained / 'LivePrefix/suffix.json')['cases']
    index = (inputs / 'Campaign/files.json').read_bytes()
    published = load(index)
    references = {'files.json': sha256(index).hexdigest()}
    blocks, evidence = {}, {}
    for name, stem in CAMPAIGN.items():
        raw = (retained / 'MixedFixtures' / (name + '.raw')).read_bytes()
        entry = manifest[name]
        exact([sha256(raw).hexdigest(), cases.header_hash(raw)],
              [entry['sha256'], entry['headerHash']], name + ' original raw')
        frame = blocks[name] = cases.block_frame(raw, entry['receivedAt'])
        path = inputs / 'Campaign' / (stem + '.json')
        content = path.read_bytes()
        references[path.name] = sha256(content).hexdigest()
        exact(references[path.name], published[path.name], name + ' reference result identity')
        request_path = path.with_suffix('.request.json')
        request = request_path.read_bytes()
        references[request_path.name] = sha256(request).hexdigest()
        exact(load(request)['blocks'], [frame], name + ' reference selected frame')
        result = evidence[name] = load(content)
        status = 'rejected' if name == cases.FALSE else 'ok'
        exact([result['status'], result['progress'], result['height']],
              [status, int(status == 'ok'), entry['height'] - int(status != 'ok')], name + ' reference outcome')
        [attempt] = result['attempts']
        exact([attempt['status'], attempt['height'], attempt['receivedAt'], attempt['parent'], attempt['scope']['fingerprint']],
              [status, entry['height'], frame['receivedAt'], entry['parent'], entry['sha256']], name + ' reference attempt')
    return _script(blocks), evidence, references


def _command(out, ids, lock, workers):
    profile, initialize, advance = cases.genesis(out / 'originals', NAME)
    return ([ids['selection']['path']] + (['--parallel', str(workers)] if workers else []) +
            [str(profile), str(initialize), str(advance)] +
            [ids[k]['path'] for k in ('sha', 'blake', 'native', 'pq')] +
            [ids['pq']['sha256'], lock, ids['shielded']['path'], str(CUT)])


def _programs(programs):
    exact(set(programs), set(ROLES), 'selection program roles')
    paths = {key: Path(programs[key]).resolve(strict=True) for key in ROLES}
    return {key: {'path': str(path), **info(path)} for key, path in paths.items()}


def _run_mode(folder, script, command):
    folder.mkdir()
    qpath, rpath, epath = (folder / name for name in ('requests.jsonl', 'replies.jsonl', 'stderr.log'))
    started = monotonic_ns()
    with qpath.open('xb') as requests, Session(command, cwd=ROOT, step_timeout=900,
                                              stdout_path=rpath, stderr_path=epath) as worker:
        spawned = monotonic_ns()
        reply = worker.receive()
        timing = {'spawnNs': spawned-started, 'replayAndReadNs': monotonic_ns()-spawned, 'steps': []}
        tickets = {}
        for step in script.steps:
            begin = monotonic_ns()
            request = producer.request(step, reply['owner'], (reply['ticket'] or {}).get('owner'), tickets)
            encode = monotonic_ns()-begin
            requests.write(request)
            requests.flush()
            send = monotonic_ns()
            worker.send(request)
            sent = monotonic_ns()
            reply = worker.receive()
            timing['steps'].append([step.label, encode, sent-send, monotonic_ns()-sent])
            if step.request['op'] == 'plan' and reply['ticket'] is not None:
                tickets[step.label] = reply['ticket']['owner']
        worker.finish()
    labels = ['genesis-replay', *(step.label for step in script.steps)]
    with qpath.open('rb') as qs, rpath.open('rb') as rs:
        rows = []
        for i, label in enumerate(labels):
            q, reply = qs.readline() if i else b'', rs.readline()
            cases.require(reply.endswith(b'\n') and (not i or q.endswith(b'\n')), label + ' missing frame')
            rows.append([label, sha256(q).hexdigest(), sha256(reply).hexdigest()])
        cases.require(not qs.read() and not rs.read(), 'extra selection frames')
    (folder / 'receipt.json').write_bytes(cases.wire({'command': command, 'exit': 0, 'rows': rows,
                                                     'timing': timing, 'stderr': info(epath)}))


def run(inputs: Path, programs: dict[str, Path], out: Path, workers: int):
    """Execute both strategies; retain exact input files and duplex bytes before review."""
    cases.require(type(workers) is int and 2 <= workers <= 8, 'selection worker count must be 2..8')
    inputs, out = inputs.resolve(strict=True), out.resolve()
    ids = _programs(programs)
    lock = info(ROOT / producer.LOCK)['sha256']
    out.mkdir(parents=True, exist_ok=True)
    cases.require(not any(out.iterdir()), 'selection output must be empty')
    retained = out / 'originals'
    originals = {}
    for name, source in _originals(inputs).items():
        target = retained / name
        target.parent.mkdir(parents=True, exist_ok=True)
        originals[name] = info(source)
        copyfile(source, target)
    script, _, references = _qualified(inputs, retained)
    for mode in MODES:
        _run_mode(out / mode, script, _command(out, ids, lock, workers if mode == 'parallel' else 0))
    exact(_programs(programs), ids, 'selection program identities changed during execution')
    (out / 'run.json').write_bytes(cases.wire({
        'format': FORMAT, 'scenario': NAME, 'cut': CUT, 'workers': workers, 'programs': ids,
        'workingDirectory': str(ROOT), 'outputDirectory': str(out), 'originals': originals,
        'bonsaiLockSha256': lock, 'references': references,
    }))
    return check(inputs, out)


def _owner(owner):
    return ['SESSION', *owner[1:]]


def _normalize_attempt(attempt):
    if 'scope' not in attempt:
        return attempt
    scope = attempt['scope']
    resolution = attempt['resolution']
    normalized_id = f"SESSION:{scope['generation']}"
    rows = [dict(row, signing=dict(row['signing'], id=normalized_id)) if row['signing'] is not None else row
            for row in resolution['rows']]
    return dict(attempt, scope=dict(scope, session='SESSION'),
                resolution=dict(resolution, id=normalized_id, rows=rows))


def _normalize_reply(reply):
    # These are the already checked owner positions. Never normalize state,
    # arbitrary strings or candidate data that resemble an owner.
    ticket = reply['ticket']
    issued = reply['issued']
    return dict(reply, owner=_owner(reply['owner']),
                ticket=None if ticket is None else dict(ticket, owner=_owner(ticket['owner'])),
                issued=None if issued is None else [[rank, 'SESSION', generation, received]
                                                     for rank, _, generation, received in issued],
                attempts=[_normalize_attempt(a) for a in reply['attempts']])


def _normalize_request(q):
    request = load(q)
    request['owner'] = _owner(request['owner'])
    if 'ticket' in request:
        request['ticket'] = _owner(request['ticket'])
    return request


def _line(qs, rs, receipt, i, label):
    q, raw = qs.readline() if i else b'', rs.readline()
    cases.require(not i or q.endswith(b'\n'), label + ' omitted command')
    observations.association(receipt['rows'][i], label, q, raw)
    return q, load(raw)


def _check_stderr(path, identity, observed, ids, lock):
    exact(info(path), identity, 'selection diagnostics identity')
    diagnostics = []
    with path.open('rb') as stream:
        for line in stream:
            cases.require(line.endswith(b'\n'), 'unterminated selection diagnostic')
            answer = load(line)
            binding = answer['request']['binding']
            exact([answer['accepted'], binding['kind'], binding['binarySha256'], binding['lockSha256']],
                  [True, 'pq', ids['pq']['sha256'], lock], 'selection PQ identity')
            diagnostics.append([binding['id'], binding['job']])
    exact(diagnostics, observed.pq, 'selection PQ execution owners')


def _check_mode(out, script, reference, records, manifest, mode):
    from nu8_parallel_schedule import check_schedule

    folder = out / mode
    workers = manifest['workers'] if mode == 'parallel' else 0
    ids, lock = manifest['programs'], manifest['bonsaiLockSha256']
    receipt = load((folder / 'receipt.json').read_bytes())
    exact(set(receipt), {'command', 'exit', 'rows', 'stderr', 'timing'}, mode + ' receipt fields')
    timing = receipt['timing']
    exact(set(timing), {'spawnNs', 'replayAndReadNs', 'steps'}, mode + ' timing fields')
    exact([r[0] for r in timing['steps']], [s.label for s in script.steps], mode + ' timed command inventory')
    cases.require(all(len(r) == 4 for r in timing['steps']) and all(type(t) is int and t >= 0 for t in
                  [timing['spawnNs'], timing['replayAndReadNs'], *(n for r in timing['steps'] for n in r[1:])]),
                  mode + ' invalid sample')
    exact(receipt['command'], _command(Path(manifest['outputDirectory']), ids, lock, workers), mode + ' command')
    exact(receipt['exit'], 0, mode + ' worker exit')
    exact(len(receipt['rows']), len(script.steps) + 1, mode + ' required observations')
    by_source = {sha256(cases.raw(frame)).hexdigest(): name for name, frame in script.blocks.items()}
    telemetry = []
    with (folder / 'requests.jsonl').open('rb') as qs, (folder / 'replies.jsonl').open('rb') as rs:
        _, first = _line(qs, rs, receipt, 0, 'genesis-replay')
        observed = observations.Observation(ROOT, out / 'originals', NAME, first, records,
                                            blocks=script.blocks, script=script)
        yield None, _normalize_reply(first), None
        for i, step in enumerate(script.steps, 1):
            label = step.label
            q, raw_reply = _line(qs, rs, receipt, i, label)
            expected = producer.request(step, observed.owner(), (observed.saved or {}).get('owner'), observed.tickets)
            exact(q, expected, label + ' command and owner')
            attempts = raw_reply['attempts']
            for attempt in attempts:
                exact('parallel' in attempt, bool(workers and 'scope' in attempt), label + ' parallel field placement')
            reply = dict(raw_reply, attempts=[{k: v for k, v in a.items() if k != 'parallel'} for a in attempts])
            # The old observer derives the attempted source frames, heights,
            # generations, charges, stage evidence, plans and public images.
            observed.step(step, reply)
            for ordinal, attempt in enumerate(attempts):
                name = by_source[attempt['scope']['fingerprint']]
                [expected_attempt] = reference[name]['attempts']
                for key in ('status', 'stages', 'charges', 'reason'):
                    exact(attempt.get(key), expected_attempt.get(key), label + ' reference ' + key)
                if 'parallel' in attempt:
                    telemetry.append({'step': label, 'attempt': ordinal, 'case': name,
                                      'schedule': check_schedule(attempt, workers)})
            if step.request['op'] == 'inspect':
                exact(reply['detail'], reference[step.name]['observed'], label + ' complete reference state')
            yield _normalize_request(q), _normalize_reply(reply), None
        cases.require(not qs.read() and not rs.read(), mode + ' extra selection frames')
    _check_stderr(folder / 'stderr.log', receipt['stderr'], observed, ids, lock)
    yield None, None, (timing, telemetry)


def check(inputs: Path, out: Path):
    """Compare a retained pair against each other, the old observer and original cases."""
    manifest = load((out / 'run.json').read_bytes())
    exact(set(manifest), {'format', 'scenario', 'cut', 'workers', 'programs', 'workingDirectory',
                          'outputDirectory', 'originals', 'bonsaiLockSha256', 'references'}, 'selection run fields')
    exact([manifest['format'], manifest['scenario'], manifest['cut']], [FORMAT, NAME, CUT], 'selection run classification')
    workers = manifest['workers']
    cases.require(type(workers) is int and 2 <= workers <= 8, 'selection worker count must be 2..8')
    ids = manifest['programs']
    exact(set(ids), set(ROLES), 'selection program roles')
    for name, identity in ids.items():
        exact(set(identity), {'path', 'sha256', 'bytes'}, name + ' program identity fields')
        cases.require(Path(identity['path']).is_absolute() and type(identity['bytes']) is int and
                      identity['bytes'] > 0 and len(bytes.fromhex(identity['sha256'])) == 32, name + ' program identity')
    exact(manifest['bonsaiLockSha256'], info(ROOT / producer.LOCK)['sha256'], 'selection lock identity')
    for field in ('workingDirectory', 'outputDirectory'):
        cases.require(Path(manifest[field]).is_absolute(), 'selection ' + field)
    originals = {name: info(path) for name, path in _originals(inputs).items()}
    exact(manifest['originals'], originals, 'selection requested original identities')
    exact({name: info(out / 'originals' / name) for name in originals}, originals, 'selection retained original identities')
    script, reference, references = _qualified(inputs, out / 'originals')
    exact(manifest['references'], references, 'selection campaign references')
    records = trees.transcript(inputs)
    streams = [_check_mode(out, script, reference, records, manifest, mode) for mode in MODES]
    states, charges, retired = {}, {}, {}
    telemetry = None
    # The final sentinel is emitted only after each stream is exhausted and its
    # process/provider receipts have been checked.
    try:
        labels = ['genesis-replay', *(s.label for s in script.steps), 'diagnostics']
        for label, (a, b) in zip(labels, zip(*streams, strict=True), strict=True):
            qa, reply, baseline = a
            qb, other, schedule = b
            exact(qa, qb, label + ' paired command')
            exact(reply, other, label + ' paired semantic reply')
            if label == 'diagnostics':
                timing = {'serial': baseline[0], 'parallel': schedule[0]}
                telemetry = schedule[1]
            elif label in (INSTALL, ABORT, REPLACE, *STALE):
                states[label] = observations.digest(reply['state'])
                charges[label] = [t['charges'] for t in reply['attempts']]
                if label in STALE:
                    retired[label] = {'ticket': qa['ticket'], 'active': reply['owner']}
    finally:
        for stream in streams:
            stream.close()
    # In particular the incumbent is the same fully checked branch during the
    # entire private refusal/retry; a healthy replacement installs another one.
    exact([states[ABORT], states[STALE[0]]], [states[INSTALL]] * 2, 'incumbent survives private refusal')
    exact(states[STALE[1]], states[REPLACE], 'replacement survives old ticket')
    cases.require(states[INSTALL] != states[REPLACE], 'replacement must install a different branch')
    return {'equal': True, 'cut': CUT, 'origin': 'configured-funding-from-genesis', 'steps': len(script.steps),
            'privateRefusal': {'checkedHeights': [CUT + 1, CUT + 2], 'blockedHeight': CUT + 3,
                               'reason': 'attempt budget before collector', 'published': False},
            'states': states, 'charges': charges, 'retiredTickets': retired,
            'telemetry': {'workers': workers, 'attempts': telemetry, 'timing': timing,
                          'units': ['command', 'requestEncodeNs', 'sendNs', 'waitAndDecodeNs']}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    for mode in ('run', 'check'):
        sub = commands.add_parser(mode)
        sub.add_argument('--inputs', type=Path, required=True, help='transition-queries worker directory')
        sub.add_argument('--out', type=Path, required=True, help='retained paired run directory')
        if mode == 'run':
            sub.add_argument('--workers', type=int, required=True)
            for name in ROLES:
                sub.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    if args.command == 'run':
        result = run(args.inputs, {name: getattr(args, name) for name in ROLES}, args.out, args.workers)
    else:
        result = check(args.inputs, args.out)
    print(cases.wire(result).decode(), end='')


if __name__ == '__main__':
    main()
