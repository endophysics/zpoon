"""Original Script fork → audited native/local and ordinary local actors, each retaining its own state."""
from collections import Counter
from copy import deepcopy
from hashlib import blake2b
import json

from concrete_blake_reference import check_frame
from historical_capture import records
from historical_mixed_block_commitments import _resource_request
from historical_v5_bytes import _strict_equal as equal
from mixed_block_reference import evaluate
from observations import canonical_hash, sha256
from qualification import require
from sapling_tree_genuine import SCRIPT_MANIFEST, _poison

HEIGHTS = (300, 412, 413, 414, 420, 425, 426, 478, 479)
FORK = ('fork-bad-v5-vm', 'fork-bad-v6-vm', 'fork-valid-accepted')
REPLAYS = tuple('replay-' + kind for kind in ('digest', 'personalization', 'job', 'role', 'site',
                                              'missing', 'surplus', 'stale', 'drop', 'extra'))
LIMITS = {'malformed': ('source', 'truncated'), 'over-budget': ('resource', 'raw-limit')}
MODES = {'native': '--script-history', 'local': '--concrete-blake-history'}
POISON = 'changed-sapling-frontier'


def lines(path):
    with path.open('rb') as stream:
        for line in stream:
            row, = records(line)
            yield row


def originals(output):
    manifest = output / 'script-capsule.raw'
    require(sha256(manifest) == SCRIPT_MANIFEST, 'unrecognized Script authority')
    roles = json.loads(manifest.read_bytes())['roles']
    for name in ('initialize.jsonl', 'script-fork.input.jsonl'):
        path = output / name
        equal(dict(bytes=path.stat().st_size, sha256=sha256(path)), roles['output/history/' + name],
              'original Script authority: ' + name)
    frames = [r for r in lines(output / 'script-fork.input.jsonl')
              if r['request']['id'].startswith('original-') or r['request']['id'] in FORK]
    equal([r['request']['id'] for r in frames], [*(f'original-{n}' for n in range(1, 478)), *FORK],
          'original checked fork inventory')
    return frames


def attempts(frames, mode):
    selected = []

    def add(frame, name, **changes):
        request = dict(frame['request'], id=name, job=len(selected) + 1)
        selected.append(dict(frame, request=request, **changes))

    for frame in frames:
        name = frame['request']['id']
        if name == 'original-412':
            add(frame, POISON, finalize=_poison(frame['finalize']))
        if mode == 'local' and name == 'original-425':
            for challenge in REPLAYS:
                add(frame, challenge, challenge=challenge)
        add(frame, name)
    # Exercise exact parsing and a well-framed late V6, one byte over the real
    # preflight ceiling. These frames intentionally never reach receipt checks.
    v6 = frames[424]
    add(v6, 'malformed')
    selected[-1]['request'].update(sourceHex='00', limit=1)
    request = v6['request']
    large = _resource_request(dict(request=request, headerSpan=evaluate(request)['headerSpan']))
    add(dict(v6, request=large), 'over-budget')
    return selected


def _events(transcripts, job):
    for receipt in transcripts:
        original = receipt['job']
        source = dict(rawSha256=original['rawSha256'], parent=original['parentHash'],
                      profile=original['profileSha256'], height=original['height'])
        for current in receipt['inputs']:
            for index, event in enumerate(current['events']):
                if event['kind'] == 'attempt':
                    continue
                context = dict(source=source, job=job, transaction=original['txIndex'], version=receipt['version'],
                               branch=receipt['branch'], input=current['inputIndex'], ordinal=index)
                trial = event['kind'] == 'verify'
                pending = dict(event, result=False) if trial else dict(event, output='')
                yield dict(kind='event', context=context, event=pending), event['result' if trial else 'output']


def _external(batch):
    requests = []
    for reply in batch:
        r = reply['request']
        identity = {key: r[key] for key in ('job', 'occurrence', 'stage', 'index')}
        identity.update(signingRequest=r.get('request'), version=r.get('version'))
        requests.append(dict(kind='blake', identity=identity, personalization=r['personalization'], input=r['input']))
    return requests, [r['digest'] for r in batch]


def _wire(row, mode, stream, counts):
    """Consume actual native frames, including every pending ECDSA message/result.

    Preparation precedes capture. General finishing work follows capture, then
    history. The external Script provider must receive no local signing batch.
    """
    job = row['request']['job']
    check = row['scriptCheck']

    def consume(channel, requests=None, results=None):
        expected = dict(channel=channel)
        if requests is not None:
            expected['requests'] = requests
            expected['replies'] = (results if channel == 'history' else
                                   [dict(request=r, result=v) for r, v in zip(requests, results, strict=True)])
        actual = next(stream, None)
        equal(actual, expected, f'{mode} wire {job} {channel}')
        kind = requests[0]['kind'] if channel == 'script' else channel
        counts[kind] += 1

    external = mode == 'native'
    general = [b for b in row['trace'] if b['requests'] and 'personalization' in b['requests'][0]]
    if external:
        for batch in general:
            if batch['requests'][0]['stage'] != 'blockCommitment':
                consume('batch')
    if check:
        batches = iter(check['batches'])
        for pending, result in _events(check['checked'], job):
            if pending['event']['kind'] == 'verify':
                counts['ecdsa'] += 1
                if external:
                    while True:
                        batch = next(batches, None)
                        require(batch, 'missing signing batch before ECDSA')
                        consume('script', *_external(batch))
                        if batch[-1]['request']['stage'] in ('v5Signature', 'v6Signature'):
                            equal(batch[-1]['digest'], pending['event']['digest'], 'external ECDSA input')
                            break
            consume('script', [pending], [result])
        if external:
            require(next(batches, None) is None, 'surplus external Script batch')
    if external:
        for batch in general:
            if batch['requests'][0]['stage'] == 'blockCommitment':
                consume('batch')
        for _ in row['saplingTrace']:
            consume('batch')
        for step in row['historyTrace']:
            consume('history', [step['request']], step['replies'])


def _replay_control(row, healthy):
    name = row['request']['id']
    data = row['scriptCheck']
    source = healthy['scriptCheck']
    equal(data['challenge'], name, 'replay challenge')
    equal(data['checked'], source['checked'], 'unchanged ECDSA trial')
    equal(data['captured'], source['checked'], 'actual capture')
    expected = deepcopy(source['batches'])
    for batch in expected:
        for reply in batch:
            reply['request']['job'] = row['request']['job']
    first = expected[0][0]
    request = first['request']
    consumed = 1
    if name == 'replay-digest':
        raw = bytes.fromhex(first['digest'])
        first['digest'] = (bytes([raw[0] ^ 1]) + raw[1:]).hex()
    elif name == 'replay-personalization':
        personal = bytes.fromhex(request['personalization'])
        wrong = bytes([personal[0] ^ 1]) + personal[1:]
        first['digest'] = blake2b(bytes.fromhex(request['input']), person=wrong, digest_size=32).hexdigest()
    elif name == 'replay-job':
        request['job'] += 1
    elif name == 'replay-site':
        request['index'] += 1
    elif name == 'replay-role':
        request['stage'] = 'primitive'
    elif name == 'replay-missing':
        expected[0].pop(0)
    elif name == 'replay-surplus':
        expected[0].append(first)
    elif name == 'replay-stale':
        expected[1] = expected[0]
        consumed = 2
    elif name == 'replay-drop':
        consumed = len(expected)
        expected.pop()
    elif name == 'replay-extra':
        consumed = len(expected)
        expected.append(expected[0])
    else:
        raise ValueError('unknown replay challenge')
    equal(data['batches'], expected, name + ' exact substituted replies')
    equal(data['consumed'], consumed, name + ' consumption')
    require(data['pure'] == 'ok' and (data['staged'] == 'ok' if name == 'replay-extra' else
            'wrongCardinality' in data['staged']), name + ' not detected at replay')
    verdict = ('provider', 'script-surplus') if name == 'replay-extra' else ('association', 'script-local-replay')
    equal((row['kind'], row['code']), verdict, name + ' failure')
    if name == 'replay-extra':
        # The surplus check must veto a *completed* finish, before publication.
        history = deepcopy(healthy['historyTrace'])
        for step in history:
            for r in [step['request'], *step['replies']]:
                r['job'] = row['request']['job']
        equal(row['historyTrace'], history, 'surplus after checked parent/next')
    else:
        require(not row['historyTrace'] and not row['noteTreeTrace'], name + ' reached post-Script work')


def _snapshot(row, field):
    full = row['full' + field.capitalize()]
    first, *pages, end = full['snapshot']
    meta = first['state']
    counts = Counter()
    for page in pages:
        counts[page['component']] += len(page['entries'])
    equal(dict(+counts), dict(+Counter(end['counts'])), 'full state page inventory')
    state = row[field]
    require(first['outcome'] == 'snapshot_begin' and end['outcome'] == 'snapshot_end' and
            first['storedNsmValueBalance'] == full['nsmRaw'] and
            meta['height'] == state['height'] and meta['tip'] == state['tip'] and
            meta['profileSha256'] == state['profileSha256'] and full['modern']['tip'] == state['tip'] and
            full['saplingActive'] is state['saplingTree']['active'] and
            meta['saplingFrontier'] == state['saplingTree']['frontier'] and type(full['nsmRaw']) is int,
            'missing full installed-state witness')
    if field == 'installed':
        equal(full['modern'], row['modern'], 'installed modern state')
    return canonical_hash(full)


def _selection(row, mode):
    equal(row['blakeMode'], mode, 'actor backend')
    equal(row['auditHeights'], list(HEIGHTS), 'selected audit heights')


def session(output, mode, frames, profile):
    planned = attempts(frames, mode)
    init, = lines(output / 'initialize.jsonl')
    equal(init['profileSha256'], sha256(profile), 'pinned NU7 profile')
    actor = lines(output / f'{mode}.stdout.log')
    wire = lines(output / f'{mode}.wire.jsonl')
    genesis = next(actor, None)
    require(genesis is not None, 'missing initialization')
    _selection(genesis, mode)
    state = genesis['installed']
    require(state['height'] == 0 and state['tip'] == init['block']['hash'] and
            state['profileSha256'] == init['profileSha256'] and genesis['initialization']['outcome'] == 'initialized',
            'wrong checked genesis')
    previous_modern = genesis['modern']
    snapshots, pending, selected = {}, [], {}
    counts, totals, elapsed = Counter(), Counter(), 0
    accepted = 0
    last_full = None
    for expected, frame, row in zip(planned, lines(output / f'{mode}.input.jsonl'), actor, strict=True):
        name = expected['request']['id']
        equal(frame, expected, mode + ' original raw/receipt binding: ' + name)
        _selection(row, mode)
        equal(row['request'], expected['request'], name + ' cursor and job')
        equal(row['receivedAt'], expected['receivedAt'], name + ' timestamp')
        equal(row['before'], state, name + ' retained parent')
        require(type(row['stepNanos']) is int and row['stepNanos'] > 0 and row['provider'] == 'lean-staged',
                name + ' missing live step')
        height = state['height'] + 1
        ok = row['status'] == 'ok'
        if height in HEIGHTS:
            before, after = _snapshot(row, 'before'), _snapshot(row, 'installed')
            if last_full is not None:
                equal(before, last_full, name + ' did not consume full publication')
            if not ok:
                equal(after, before, name + ' partially installed state')
            last_full = after
            snapshots[name] = dict(before=before, after=after)
            if mode == 'local':
                pure = dict(status='ok', completionEqual=True, headerEqual=True, stateEqual=True) if ok else dict(status='staged-refused')
                equal(row['pureFinish'], pure, name + ' pure exact-byte replay')
        else:
            last_full = None
        if not ok:
            require(row['status'] == 'refused' and row['retained'] is True, name + ' refusal not retained')
            equal(row['installed'], state, name + ' failed publication')
            equal(row['modern'], previous_modern, name + ' failed modern publication')
        if name in LIMITS:
            equal((row['kind'], row['code']), LIMITS[name], name + ' failure stage')
            require(row['preparedJobs'] is None and row['scriptCheck'] is None and
                    all(row[key] == [] for key in ('trace', 'historyTrace', 'saplingTrace', 'saplingTreeTrace', 'noteTreeTrace')),
                    name + ' reached primitive work')
        elif name == POISON:
            equal((row['kind'], row['code']), ('sapling-tree', 'receipt-disagreement'), 'late failure')
            tree = check_frame(frame, row, height, prefix_only=True)
            append, = [r for r in frame['finalize']['receipts'] if r['job']['kind'] == 7]
            require(tree['frontier'] != append['saplingFrontier'] and tree['root'] == append['saplingRoot'] and
                    row['noteTreeTrace'] and not row['historyTrace'], 'wrong Sapling comparison prefix')
        elif name in REPLAYS:
            require(not ok and mode == 'local', name + ' installed replay substitution')
            check_frame(frame, row, height, prefix_only=True)
            pending.append(row)
        else:
            stats = check_frame(frame, row, height)
            if name == 'original-425' and mode == 'local':
                equal([r['request']['id'] for r in pending], list(REPLAYS), 'replay inventory')
                for altered in pending:
                    _replay_control(altered, row)
                pending.clear()
            if ok:
                accepted += 1
                require(row['block']['parentHash'] == state['tip'] and row['installed']['tip'] == row['block']['hash'] and
                        row['installed']['profileSha256'] == init['profileSha256'], name + ' wrong installed tip')
                if height == 420:
                    require(row['historyReset'] is True and state['historyLeaves'] > 0 and
                            state['saplingTree']['leafCount'] > 0 and row['installed']['historyLeaves'] == 1,
                            'nonempty epoch reset absent')
            for channel, values in stats.items():
                totals.update({channel + '.' + key: value for key, value in values.items()})
            elapsed += row['stepNanos']
            if height in HEIGHTS:
                selected[name] = dict(stats=stats, status=row['status'], tip=row['installed']['tip'],
                                      root=row['installed']['historyRoot'], bytes=frame['request']['limit'],
                                      combined=row.get('combined'), nanos=row['stepNanos'])
        _wire(row, mode, wire, counts)
        state, previous_modern = row['installed'], row['modern']
    require(next(wire, None) is None and not pending, 'surplus wire events or unconsumed controls')
    require(accepted == 478 and state['height'] == 478 and counts['ecdsa'] > 0, 'incomplete checked fork')
    require(all((counts[k] > 0) == (mode == 'native') for k in ('batch', 'history', 'blake')),
            mode + ' external operation selection')
    return dict(accepted=accepted, attempts=len(planned), snapshots=snapshots, targets=selected,
                workload=dict(totals), wire=dict(counts), originalAndForkNanos=elapsed)


def ordinary_steps(output):
    """Same checked inputs as native; read published state without enabling Script diagnostics."""
    rows = lines(output / 'native.stdout.log')
    initial = next(rows)
    initial.update(blakeMode='local', auditHeights=[])
    yield None, initial
    snapshot = {'command': 'snapshot'}
    just_read = False
    for frame, row in zip(lines(output / 'native.input.jsonl'), rows, strict=True):
        before, after = row.pop('fullBefore', None), row.pop('fullInstalled', None)
        if before is not None and not just_read:
            yield snapshot, before
        for key in ('stepNanos', 'scriptCheck', 'scriptTrace', 'ordinal', 'detail'):
            row.pop(key, None)
        row.update(blakeMode='local', auditHeights=[])
        yield frame, row
        just_read = after is not None
        if just_read:
            yield snapshot, after


def ordinary(output):
    inputs = lines(output / 'ordinary.input.jsonl')
    rows = lines(output / 'ordinary.stdout.log')
    attempts = accepted = snapshots = 0
    for (frame, expected), row in zip(ordinary_steps(output), rows, strict=True):
        if frame is not None:
            equal(next(inputs, None), frame, 'ordinary exact input')
            if 'request' in frame:
                attempts += 1
                accepted += row['status'] == 'ok'
            else:
                snapshots += 1
        equal(row, expected, f'ordinary publication after job {attempts}')
    require(next(inputs, None) is None and snapshots > 0 and accepted == 478, 'incomplete ordinary session')
    # Non-BLAKE Script operations, including the actual ECDSA messages and
    # responses, must be the entire ordinary wire in precisely the same order.
    expected_wire = (r for r in lines(output / 'native.wire.jsonl')
                     if r['channel'] == 'script' and r['requests'][0]['kind'] == 'event')
    events = 0
    for call, expected in zip(lines(output / 'ordinary.wire.jsonl'), expected_wire, strict=True):
        equal(call, expected, 'ordinary Script wire')
        events += 1
    return dict(attempts=attempts, accepted=accepted, fullSnapshots=snapshots, scriptEvents=events)


def compare(sessions):
    native, local = sessions['native'], sessions['local']
    equal(native['workload'], local['workload'], 'covered operation inventory')
    equal(native['snapshots'], {k: v for k, v in local['snapshots'].items() if k not in REPLAYS},
          'full original parent and installed state')
    def stable(mode):
        return {name: {k: v for k, v in row.items() if k != 'nanos'} for name, row in mode['targets'].items()}
    equal(stable(native), stable(local), 'native and local checked witnesses')
