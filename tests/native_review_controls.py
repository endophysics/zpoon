"""Resealed native evidence corruptions exercised by the detached archive reader."""
import json


class NativeReviewControls:
    def test_native_summary_contradictions(self):
        if 'zip219' not in self.selection:
            self.skipTest('ZIP 219 not selected')
        name = 'evidence/native/native-controls.json'
        original = json.loads((self.root / name).read_bytes())
        for kind in ('first', 'null', 'hello'):
            with self.subTest(kind=kind):
                report = json.loads(json.dumps(original))
                if kind == 'first':
                    report['scheduled']['firstAccepted']['outcome'] = 'rejected'
                    reason = 'native positive endpoint differs'
                elif kind == 'null':
                    report['nullPositive']['blockHash'] = '0' * 64
                    reason = 'native positive endpoint differs'
                else:
                    report['scheduled']['hello']['sourcePin'] = '0' * 40
                    reason = 'native hello identity differs'
                self.check_resealed(name, json.dumps(report).encode(), reason)

    def test_native_sessions_are_complete_and_associated(self):
        if 'zip219' not in self.selection:
            self.skipTest('ZIP 219 not selected')
        name = 'evidence/native/scheduled/session.jsonl'
        events = [json.loads(line) for line in (self.root / name).read_bytes().splitlines()]
        responses = [i for i, e in enumerate(events) if e['event'] == 'response' and
                     json.loads(e['frame']).get('outcome') == 'accepted']
        requests = [i for i, e in enumerate(events) if e['event'] == 'request' and
                    json.loads(e['frame']).get('command') == 'validate']
        pages = [i for i, e in enumerate(events) if e['event'] == 'response' and
                 json.loads(e['frame']).get('outcome') == 'snapshot_page']
        refusal = next(i for i in requests if json.loads(events[i + 1]['frame'])['outcome'] == 'unsupported')
        for kind in ('missing', 'replacement', 'reorder', 'wrong-block', 'refusal', 'omit-refusal', 'page', 'binary', 'session'):
            with self.subTest(kind=kind):
                changed = json.loads(json.dumps(events))
                if kind == 'missing':
                    changed.pop(responses[10])
                    reason = 'native session chronology differs'
                elif kind == 'replacement':
                    changed[responses[10]] = changed[responses[11]]
                    reason = 'native session acceptance differs'
                elif kind == 'reorder':
                    a, b = responses[10:12]
                    changed[a], changed[b] = changed[b], changed[a]
                    reason = 'native session acceptance differs'
                elif kind == 'wrong-block':
                    changed[requests[10]]['frame'] = changed[requests[11]]['frame']
                    reason = 'native session request differs'
                elif kind == 'refusal':
                    changed[refusal]['frame'] = changed[requests[requests.index(refusal) + 1]]['frame']
                    reason = 'native session request differs'
                elif kind == 'omit-refusal':
                    changed.pop(refusal)
                    reason = 'native session chronology differs'
                elif kind == 'session':
                    changed[0]['argv'] = json.loads((self.root / 'evidence/native/null-positive/session.jsonl')
                                                    .read_bytes().splitlines()[0])['argv']
                    reason = 'native session invocation differs'
                elif kind == 'page':
                    frame = json.loads(changed[pages[0]]['frame'])
                    frame['entries'].append({'corrupted': True})
                    changed[pages[0]]['frame'] = json.dumps(frame)
                    reason = 'native snapshot counts differ'
                else:
                    changed[0]['binarySha256'] = '0' * 64
                    reason = 'native session invocation differs'
                data = b''.join(json.dumps(event).encode() + b'\n' for event in changed)
                self.check_resealed(name, data, reason)

    def test_native_same_count_snapshot_substitution(self):
        for session in ('scheduled', 'null-positive'):
            name = 'evidence/native/' + session + '/session.jsonl'
            events = [json.loads(line) for line in (self.root / name).read_bytes().splitlines()]
            page = next(e for e in events if e['event'] == 'response'
                        and json.loads(e['frame']).get('component') == 'headers')
            frame = json.loads(page['frame'])
            self.assertNotEqual(frame['entries'][0], frame['entries'][1])
            frame['entries'][0] = frame['entries'][1]
            page['frame'] = json.dumps(frame)
            with self.subTest(session=session):
                self.check_resealed(name, b''.join(json.dumps(e).encode() + b'\n' for e in events),
                                    'native snapshot summary differs')

    def test_native_missing_null_positive(self):
        if 'zip219' not in self.selection:
            self.skipTest('ZIP 219 not selected')
        name = 'evidence/native/null-positive/session.jsonl'
        events = [json.loads(line) for line in (self.root / name).read_bytes().splitlines()]
        index = next(i for i, e in enumerate(events) if e['event'] == 'response' and
                     json.loads(e['frame']).get('outcome') == 'accepted')
        events.pop(index)
        self.check_resealed(name, b''.join(json.dumps(e).encode() + b'\n' for e in events),
                            'native session chronology differs')
