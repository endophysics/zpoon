"""Checked Orchard H108/H109 fork with pinned, re-mined original transactions.

Only mined headers are fixtures. The pinned Script inputs supply the bodies;
the native provider issues new receipts for the reconstructed source and jobs.
"""
from __future__ import annotations

import json
from pathlib import Path
import subprocess

import branch_native as native
import branch_reference as reference
from branch_replay import _command, _row
from utxo_provenance_reference import read_original
from historical_v5_bytes import _strict_equal
from sapling_recovery_transport import expected_recovery

HEADERS = 'fixtures/branch-orchard-headers.json'
RETAINED = '3a7f88890c3f7b95f0accd6288febd68df13683dcb4bcbcd7d6feee829f3bbbf'
REUSED = '0ceddcbf48541a717f9c78b45165c00046d5ee093b05d2bf8117e27a416f756e'
TIPS = {109: '0290e32ca34872a7b6c3a7cd832e6023a7e49ebf90ee7881a54a045b3089bb78',
        110: '0ee820d7171dff3af54cbb56973b1e8290f7d04c99304898603ea0273905bd7b'}


def require(value, message):
    if not value:
        raise ValueError(message)


def _execute(base, out, height, raw, jobs, issue):
    """Issue (or reconsume) native jobs against the exact replacement bytes."""
    requests = [{'schemaVersion': 2, 'command': 'hello'},
                {'schemaVersion': 2, 'command': 'project', 'rawBlock': raw.hex()},
                {'schemaVersion': 2, 'command': 'execute', 'jobs': jobs},
                {'schemaVersion': 2, 'command': 'close'}]
    wire = b''.join((json.dumps(x, sort_keys=True, separators=(',', ':')) + '\n').encode() for x in requests)
    inputs, outputs = out / f'h{height}-input.jsonl', out / f'h{height}-output.jsonl'
    if issue:
        inputs.write_bytes(wire)
        command = [str(base / 'historical-canopy-reference'), '--primitives', '--profile', str(base / 'profile.json'),
                   '--prefix-index', str(base / 'corpus/prefix.index.jsonl')]
        with outputs.open('xb') as sink, (out / f'h{height}-stderr.log').open('xb') as errors:
            process = subprocess.run(command, input=wire, stdout=sink, stderr=errors, timeout=240, check=False)
        require(process.returncode == 0, 'native primitive provider failed')
    require(inputs.read_bytes() == wire, 'native primitive requests changed')
    hello, projected, executed, closed = native.lines(outputs)
    require(hello.get('outcome') == 'ok' and hello.get('profileSha256') == native.MANIFEST_SHA_PROFILE
            and hello.get('sourcePin') == native.SOURCE_PIN
            and closed == {'schemaVersion': 2, 'outcome': 'closed'}, 'primitive provider identity')
    require(projected.get('outcome') == 'ok' and projected['block']['rawSha256'] == native.digest(raw)
            and projected['block']['hash'] == TIPS[height], 'native projection differs')
    require(executed.get('schemaVersion') == 2 and executed.get('outcome') == 'ok'
            and [r['job'] for r in executed['receipts']] == jobs, 'native receipt binding differs')
    head = read_original(raw).transactions[0]
    for receipt in executed['receipts']:
        if receipt['job']['kind'] == 10 and head.version in (5, 6):
            require(receipt['job']['txIndex'] == 0 and receipt['ok'] is True and receipt['code'] == 'ok',
                    'foreign or unsuccessful Sapling recovery')
            traces, records = expected_recovery(raw)
            _strict_equal(receipt['recoveredOutputs'], records, 'fresh Sapling recovery projection')
            _strict_equal(receipt['saplingRecovery'], traces, 'fresh Sapling recovery trace')
        else:
            require('saplingRecovery' not in receipt, 'Sapling recovery attached to foreign job')
    return executed['receipts']


def _frames(base, out, original, headers, issue):
    result = {}
    for height in (109, 110):
        old = original[height - 1]
        previous = native.frame_raw(old)
        header = bytes.fromhex(headers[str(height)])
        raw = header + previous[read_original(previous).header_stop:]
        block = read_original(raw)
        require(block.header_stop == len(header) and block.block_hash == TIPS[height] and raw != previous,
                f'H{height} is not the selected distinct header')
        # Both siblings have identical transaction contexts. Rebind the
        # header coordinates, taking H110's history from the NEW parent.
        jobs = []
        for receipt in old['finalize']['receipts']:
            job = dict(receipt['job'], blockHash=block.block_hash, parentHash=block.parent_hash,
                       rawSha256=block.raw_sha256)
            if height == 110 and job['history'] is not None:
                job['history'] = history
            jobs.append(job)
        receipts = _execute(base, out, height, raw, jobs, issue)
        for new, prior in zip(receipts, old['finalize']['receipts'], strict=True):
            if new['job']['kind'] in (6, 11):
                require(new == dict(prior, job=new['job']), 'shielded evidence changed beyond job binding')
        if height == 109:
            history, = [r['history'] for r in receipts if r['job']['kind'] == 9]
        result[height] = dict(old, request=dict(old['request'], sourceHex=raw.hex(), limit=len(raw),
                                               id=f'shielded-sibling-{height}', job=height-108),
                              finalize=dict(old['finalize'], receipts=receipts))
    return result


def _native_capture(base, out, rows, originals, fork):
    corpus, binary, profile = base / 'corpus', base / 'historical-canopy-reference', base / 'profile.json'
    for branch in ('original', 'alternative'):
        actor = native.CapturedNative(binary, corpus, profile, out / ('native-' + branch), rows)
        try:
            for height in range(106, 109):
                response = actor.validate((corpus / rows[height]['path']).read_bytes().hex())
                require(response.get('outcome') == 'accepted' and response.get('blockHash') == rows[height]['blockHash'],
                        f'native prefix H{height} refused')
            actor.snapshot_full()
            for height in (109, 110):
                frame = originals[height - 1] if branch == 'original' else fork[height]
                response = actor.validate(native.frame_raw(frame).hex())
                tip = rows[height]['blockHash'] if branch == 'original' else TIPS[height]
                require(response.get('outcome') == 'accepted' and response.get('blockHash') == tip,
                        f'native {branch} H{height} refused')
                actor.snapshot_full()
        finally:
            actor.close()


def _native_replay(base, out, rows, originals, fork, issue):
    snapshots = {}
    for branch in ('original', 'alternative'):
        events = iter(native.lines(out / ('native-' + branch + '.jsonl')))
        def event(direction):
            item = next(events, None)
            require(item is not None and item['direction'] == direction, 'incomplete native capture')
            return item['frame']
        def exchange(command, **fields):
            require(event('request') == {'schemaVersion': 2, 'command': command, **fields}, 'native request mismatch')
            reply = event('response')
            require(reply.get('schemaVersion') == 2, 'native reply schema')
            return reply
        hello = exchange('hello')
        require(hello.get('outcome') == 'ok' and hello.get('profileSha256') == native.MANIFEST_SHA_PROFILE
                and hello.get('sourcePin') == native.SOURCE_PIN
                and hello.get('parent') == {'height': 105, 'hash': rows[105]['blockHash']}, 'wrong native anchor')
        def validate(height, raw, tip):
            reply = exchange('validate', rawBlock=raw.hex(), commit=True)
            require(reply == {'schemaVersion': 2, 'outcome': 'accepted', 'stage': 'commit', 'reasonCode': 'ok',
                              'height': height, 'blockHash': tip}, f'native H{height} differs')
        def snapshot(height, tip):
            require(event('request') == {'schemaVersion': 2, 'command': 'snapshot'}, 'missing native snapshot')
            frames = [event('response')]
            while frames[-1].get('outcome') != 'snapshot_end':
                frames.append(event('response'))
            result = native.decode_snapshot(frames)
            state = result['begin']['state']
            require(state['height'] == height and state['tip'] == tip, 'native snapshot tip')
            path = out / f'{branch}-h{height}.json'
            if issue:
                native.put(path, result)
            require(json.loads(path.read_bytes()) == result, 'native snapshot changed')
            snapshots[f'{branch}_h{height}'] = str(path)
        for height in range(106, 109):
            validate(height, (base / 'corpus' / rows[height]['path']).read_bytes(), rows[height]['blockHash'])
        snapshot(108, rows[108]['blockHash'])
        for height in (109, 110):
            frame = originals[height - 1] if branch == 'original' else fork[height]
            tip = rows[height]['blockHash'] if branch == 'original' else TIPS[height]
            validate(height, native.frame_raw(frame), tip)
            snapshot(height, tip)
        require(exchange('close').get('outcome') == 'closed' and next(events, None) is None,
                'incomplete native close')
    require(Path(snapshots['original_h108']).read_bytes() == Path(snapshots['alternative_h108']).read_bytes(),
            'native common cuts differ')
    return snapshots


def _observed(row, frame, issued, label):
    occurrence = row.get('occurrence')
    require(isinstance(occurrence, dict) and set(occurrence) == {'sourceHex', 'receivedAt', 'issued'}
            and bytes.fromhex(occurrence['sourceHex']) == native.frame_raw(frame)
            and occurrence['receivedAt'] == frame['receivedAt'] and occurrence['issued'] == issued,
            label + ': wrong active original-byte occurrence')
    return reference.normalized(row['state'])


def _forward(session, name, init, frames, tips):
    commands = [_command('advance', h - 1, [frame], observe=h >= 108)
                for h, frame in enumerate(frames, 1)]
    rows = session(name, 'local', init, commands)
    require(len(rows) == len(commands) + 1 and rows[0].get('occurrence') is None, name + ': initialization')
    states = {}
    for h, row in enumerate(rows[1:], 1):
        _row(row, label=f'{name}/H{h}', status='ok', generation=h, height=h, tip=tips[h],
             progress=1, code='ok', head=h, observe=h >= 108)
        if h >= 108:
            states[h] = _observed(row, frames[h-1], h, name)
    return states


def exercise(data, session, output, headers, *, issue):
    base, out = Path(data['initialize']).parent, Path(output) / 'shielded'
    init, = native.lines(base / 'initialize.jsonl')
    originals = json.loads(Path(data['original_frames']).read_bytes())
    rows = native.lines(base / 'corpus/prefix.index.jsonl')
    if issue:
        out.mkdir(parents=True, exist_ok=False)
    fork = _frames(base, out, originals, headers, issue)
    require(read_original(native.frame_raw(fork[109])).parent_hash == rows[108]['blockHash'] and
            read_original(native.frame_raw(fork[110])).parent_hash == TIPS[109], 'wrong sibling ancestry')
    def action(frame, tx_index, expected):
        matches = [r for r in frame['finalize']['receipts']
                   if r['job']['kind'] == 11 and r['job']['txIndex'] == tx_index]
        require(len(matches) == 1, 'missing exact Orchard authorization certificate')
        actions = matches[0]['actionAuthorization']['actions']
        require(len(actions) == 1 and bytes.fromhex(actions[0]['nullifier'])[::-1].hex() == expected,
                'authorization does not name expected Orchard nullifier')
        return native.digest(json.dumps(matches[0]['actionAuthorization'], sort_keys=True,
                                        separators=(',', ':')).encode())
    retained_certificate = action(originals[107], 0, RETAINED)
    original_certificate = action(originals[108], 1, REUSED)
    alternative_certificate = action(fork[109], 1, REUSED)
    require(original_certificate == alternative_certificate, 'reused authorization certificate changed')
    if issue:
        _native_capture(base, out, rows, originals, fork)
    frames = {'original-h109': originals[108], 'alternative-h109': fork[109], 'alternative-h110': fork[110]}
    for name, frame in frames.items():
        path = out / (name + '-frame.json')
        if issue:
            native.put(path, frame)
        require(json.loads(path.read_bytes()) == frame, 'frame custody changed')
    snapshots = _native_replay(base, out, rows, originals, fork, issue)
    tips = {h: rows[h]['blockHash'] for h in range(111)}
    original_states = _forward(session, 'shielded-original-forward', init, originals[:110], tips)
    alternative_states = _forward(session, 'shielded-alternative-forward', init,
                                  originals[:108] + [fork[109], fork[110]], tips | TIPS)
    require(original_states[108] == alternative_states[108], 'independent common cuts differ')
    commands = [_command('advance', h-1, [originals[h-1]], observe=h >= 108) for h in range(1, 110)]
    commands += [_command('detach', 109, [], undo=[109]),
                 _command('switch', 110, [fork[109]], undo=[]),
                 _command('advance', 111, [fork[110]])]
    actual = session('shielded-detach-reuse', 'local', init, commands)
    require(len(actual) == len(commands)+1 and actual[0].get('occurrence') is None, 'incomplete shielded actor')
    for h in range(1, 110):
        _row(actual[h], label=f'shielded-prefix/H{h}', status='ok', generation=h, height=h,
             tip=tips[h], progress=1, code='ok', head=h, observe=h >= 108)
    require(_observed(actual[108], originals[107], 108, 'cut') == original_states[108] and
            _observed(actual[109], originals[108], 109, 'discarded') == original_states[109],
            'branch prefix differs from forward')
    stages = [(110, 108, tips[108], 0, 108, originals[107], original_states[108]),
              (111, 109, TIPS[109], 1, 111, fork[109], alternative_states[109]),
              (112, 110, TIPS[110], 1, 112, fork[110], alternative_states[110])]
    for index, (generation, height, tip, progress, head, frame, expected) in enumerate(stages, 110):
        row = actual[index]
        _row(row, label=f'shielded-stage-{generation}', status='ok', generation=generation,
             height=height, tip=tip, progress=progress, code='ok', head=head, observe=True)
        require(_observed(row, frame, head, 'active') == expected, 'detached/reapplied complete state differs')
    def inventory(state):
        return dict(state['maps']['orchardNullifiers'])
    cut, old, sibling, onward = map(inventory, (original_states[108], original_states[109],
                                                 alternative_states[109], alternative_states[110]))
    require(RETAINED in cut and REUSED not in cut and REUSED in old and REUSED in sibling
            and RETAINED in old and RETAINED in sibling and RETAINED in onward and REUSED in onward
            and set(old) - set(cut) == {REUSED} and set(sibling) - set(cut) == {REUSED},
            'fork-local Orchard nullifier transition differs')
    states = {f'{branch}_h{h}': state for branch, values in
              (('original', original_states), ('alternative', alternative_states)) for h, state in values.items()}
    comparison = native.compare({'initialize': data['initialize'], 'snapshots': snapshots}, states, names=tuple(states))
    return {'cases': ['shielded-original-byte-detach-reuse', 'shielded-native-fresh-forward',
                      'shielded-healthy-continuation'],
            'pool': 'orchard', 'cutHeight': 108, 'siblingHeight': 109, 'continuationHeight': 110,
            'retainedNullifier': RETAINED, 'detachedAndReusedNullifier': REUSED,
            'originalTip': tips[109], 'alternativeTip': TIPS[109], 'continuationTip': TIPS[110],
            'cutTip': tips[108], 'originalSourceSha256': native.digest(native.frame_raw(originals[108])),
            'frames': {name: 'shielded/' + name + '-frame.json' for name in frames},
            'inventory': dict(cut=cut, discarded=old, detached=cut, alternative=sibling, continuation=onward),
            'nativeSnapshots': {name: 'shielded/' + Path(path).name for name, path in snapshots.items()},
            'primitiveCeremony': [f'shielded/h{h}-{role}.jsonl' for h in (109, 110) for role in ('input', 'output')],
            'certificates': {'kind': 11, 'retained': {'height': 108, 'transactionIndex': 0,
                                                       'actionIndex': 0, 'authorizationSha256': retained_certificate},
                             'detachedAndReused': {'height': 109, 'transactionIndex': 1,
                                                   'actionIndex': 0, 'authorizationSha256': original_certificate}},
            'alternativeSourceSha256': native.digest(native.frame_raw(fork[109])),
            'continuationSourceSha256': native.digest(native.frame_raw(fork[110])),
            'receivedAt': fork[109]['receivedAt'], 'occurrences': {'original': 109, 'alternative': 111, 'continuation': 112},
            'nativeComparison': comparison}
