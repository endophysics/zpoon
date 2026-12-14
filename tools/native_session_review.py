"""Reconsume ordered native protocol frames without executing archived code."""
import json
from pathlib import Path

import nu8_native_controls as native
from qualification import require
from review_transport import load, unique


def check_pair(directory, profile, corpus, rows, binary, issued_profile, issued_corpus, issued_directory):
    result = load(directory / 'native-controls.json')
    require(result['schemaVersion'] == 2 and result['binarySha256'] == binary['sha256'],
            'native raw sessions required')
    paths = []
    for name, scheduled in (('scheduled', True), ('null-positive', False)):
        path = directory / name / 'session.jsonl'
        verify(path, binary=binary, corpus_origin=issued_corpus,
               profile_origin=issued_profile if scheduled else issued_directory / 'configured-nu8-null.json',
               directory_origin=issued_directory / name,
               profile=profile if scheduled else directory / 'configured-nu8-null.json',
               rows=rows, corpus=corpus, summary=result, scheduled=scheduled)
        paths.append(path)
    return paths


def verify(path, *, binary, corpus_origin, profile_origin, directory_origin, profile, rows, corpus, summary, scheduled):
    with path.open('rb') as events:
        _consume(events, binary, corpus_origin, profile_origin, directory_origin, profile, rows, corpus, summary, scheduled)


def _consume(events, binary, corpus_origin, profile_origin, directory_origin, profile, rows, corpus, summary, scheduled):
    def take(event):
        line = events.readline()
        require(line.endswith(b'\n'), 'native session chronology differs')
        value = json.loads(line, object_pairs_hook=unique)
        require(value.get('event') == event, 'native session chronology differs')
        return value
    start = take('start')
    directory = Path(directory_origin)
    corpus_path = Path(corpus_origin)
    argv = [binary['path'], '--profile', str(profile_origin), '--prefix-index', str(corpus_path / 'prefix.index.jsonl'),
            '--corpus-root', str(corpus_path), '--lookahead-root', str(corpus_path),
            '--state-dir', str(directory / 'state'), '--evidence-dir', str(directory / 'evidence'), '--parent-height', '105']
    require(start == {'event': 'start', 'argv': argv, 'binarySha256': binary['sha256']}, 'native session invocation differs')
    def request(command, **fields):
        event = take('request')
        require(set(event) == {'event', 'frame'} and event['frame'].encode() ==
                native.canonical({'schemaVersion': 2, 'command': command, **fields}), 'native session request differs')
    def response():
        event = take('response')
        require(set(event) == {'event', 'frame'}, 'native session response differs')
        frame = json.loads(event['frame'], object_pairs_hook=unique)
        require(frame.get('schemaVersion') == 2, 'native session response schema differs')
        return frame
    request('hello')
    hello = response()
    require(hello.get('outcome') == 'ok' and hello.get('stage') == 'initialize'
            and hello.get('reasonCode') == 'ok' and hello.get('sourcePin') == native.SOURCE_PIN
            and hello.get('profileSha256') == native.file_digest(profile)
            and hello.get('profileId') == json.loads(Path(profile).read_bytes())['profileId']
            and hello.get('parent') == {'height': 105, 'hash': rows[105]['blockHash']}
            and hello.get('genesis') == {'hash': rows[0]['blockHash'], 'rawSha256': rows[0]['rawSha256']},
            'native session hello differs')
    if scheduled:
        require(hello == summary['scheduled']['hello'], 'native session hello differs')
    def accept(row):
        request('validate', rawBlock=native.block(corpus, row).hex(), commit=True)
        expected = {'schemaVersion': 2, 'outcome': 'accepted', 'stage': 'commit', 'reasonCode': 'ok',
                    'height': row['height'], 'blockHash': row['blockHash']}
        require(response() == expected, 'native session acceptance differs')
    def snapshot():
        request('snapshot')
        begin = response()
        endpoint = rows[-1] if scheduled else rows[106]
        state = begin['state']
        require(begin.get('outcome') == 'snapshot_begin' and state['height'] == endpoint['height']
                and state['tip'] == endpoint['blockHash'] and state['profileId'] == hello['profileId']
                and state['profileSha256'] == hello['profileSha256'], 'native snapshot begin differs')
        pages, ordinals, counts = [], {}, {}
        while True:
            frame = response()
            if frame.get('outcome') == 'snapshot_end':
                require(set(counts) <= set(frame['counts']) and
                        all(counts.get(k, 0) == v for k, v in frame['counts'].items()),
                        'native snapshot counts differ')
                return {'begin': begin, 'pagesSha256': native.digest(native.canonical(pages)),
                        'pageIdentities': [{'component': p['component'], 'ordinal': p['ordinal'],
                                            'count': len(p['entries']), 'sha256': native.digest(native.canonical(p))}
                                           for p in pages], 'end': frame}
            require(frame.get('outcome') == 'snapshot_page', 'native snapshot page differs')
            component, ordinal, entries = frame['component'], frame['ordinal'], frame['entries']
            require(isinstance(entries, list) and ordinal == ordinals.get(component, 0), 'native snapshot pagination differs')
            ordinals[component] = ordinal + 1
            counts[component] = counts.get(component, 0) + len(entries)
            pages.append(frame)
    for row in rows[106:482] if scheduled else rows[106:107]:
        accept(row)
    before = snapshot()
    expected = summary['scheduled']['snapshot'] if scheduled else summary['nullSnapshot']
    require(before == expected, 'native snapshot summary differs')
    if scheduled:
        for raw in (native.block(corpus, rows[481]).hex(), 'zz', '00', native.block(corpus, rows[481]).hex()):
            request('validate', rawBlock=raw, commit=True)
            require(response() == {'schemaVersion': 2, 'outcome': 'unsupported', 'stage': 'capability',
                                   'reasonCode': 'nu8', 'height': 482}, 'native refusal differs')
            require(snapshot() == before, 'native snapshot changed')
    request('close')
    require(response() == {'schemaVersion': 2, 'outcome': 'closed', 'stage': 'close', 'reasonCode': 'ok'}
            and take('exit') == {'event': 'exit', 'code': 0}
            and not events.read(1), 'native session completion differs')
