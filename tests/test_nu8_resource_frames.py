from pathlib import Path
import json
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import nu8_resource_frames as frames
from nu8_acceptance_stages import projection


def wire(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False) + '\n').encode()


class TransportWidths(unittest.TestCase):
    def test_exact_unicode_escapes_hex_and_numeric_widths(self):
        # Lean prints tab as a six-byte Unicode escape, unlike json.dumps.
        value = {'a': '\t\n"\\é', 'binary': '00f1', 'n': -120, 'vector': [True, None, 2]}
        raw = b'{"a":"\\u0009\\n\\\"\\\\\xc3\xa9","binary":"00f1","n":-120,"vector":[true,null,2]}\n'
        result = frames.measure(value, actual=raw)
        self.assertEqual(result['bytes'], len(raw))
        self.assertGreaterEqual(result['bound'], len(raw))
        with self.assertRaisesRegex(ValueError, 'frame width'):
            frames.measure(value, actual=raw[:-1] + b' \n')
        with self.assertRaisesRegex(ValueError, 'frame value'):
            frames.measure(value, actual=raw.replace(b'-120', b'-121'))
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            frames.measure({'x': 1234567}, actual=b'{"x":1,"x":1}\n')

    def test_lowered_boundaries_and_last_item(self):
        items = [{'x': 1}, {'x': '123456'}]
        one, two = [frames.measure(x)['bytes'] for x in items]
        for capacity, accepted, complete in [(one + two - 1, 1, False),
                                              (one + two, 2, True),
                                              (one + two + 1, 2, True)]:
            result = frames.aggregate(items, capacity)
            self.assertEqual((result['accepted'], result['completed']), (accepted, complete))
            self.assertEqual(result['constructed'], one + two)
            if not complete:
                self.assertEqual(result['retained'], one)
                self.assertEqual(result['rejectedBytes'], two)
        # Retention is non-JSONL and a refused item is rendered after useful work.
        sizes = [frames.measure(x, lf=False)['bytes'] for x in items]
        refusal = frames.aggregate(items, sum(sizes)-1, lf=False)
        self.assertEqual((refusal['retained'], refusal['constructed'], refusal['accepted']),
                         (sizes[0], sum(sizes), 1))
        larger = frames.aggregate(items, sum(sizes), lf=False)
        self.assertTrue(larger['completed'])
        self.assertEqual(larger['sizes'], sizes)

    def test_repeated_full_backing_and_site_association(self):
        raw = bytes.fromhex('00112233445566778899')
        script = raw[2:6].hex()
        coin = {'kind': 'pq', 'value': '7'}
        rows = [{'spent': [coin], 'signing': {'start': '0', 'limit': str(len(raw))}}]
        p = dict(occurrence=0, index=0, start=2, stop=6, script=script, body='11',
                 lockTime=0, sequence=0, message='ab'*32, events=[
                     dict(operation='verify', key='cd', signature='ef', accepted=False,
                          pc=1, opcode=2, ordinal=0),
                     dict(operation='sha256', input='00', output='11'*32,
                          pc=2, opcode=3, ordinal=1)])
        attempt = {'generation': 3, 'resolution': {'id': '4:3', 'parent': {'context': {'cut': 1}}},
                   'transparent': {'pq': [p], 'legacy': []}}
        requests, replies = frames.pq_exchanges(raw, attempt, rows, binary='aa'*32, lock='bb'*32)
        self.assertEqual(len(requests), 2)
        self.assertTrue(all(x['binding']['source']['bytes'] == raw.hex() for x in requests))
        self.assertEqual([x['operation'] for x in requests], ['verify', 'sha256'])
        local_requests, local_replies = frames.pq_exchanges(
            raw, attempt, rows, binary='aa'*32, lock='bb'*32, mode='local')
        self.assertEqual([x['operation'] for x in local_requests], ['sha256'])
        self.assertEqual(local_replies, [replies[1]])
        frames.check_actual_sequence(replies, list(map(wire, replies)))
        bad = [wire(replies[0]), wire({**replies[1], 'output': '22'*32})]
        with self.assertRaisesRegex(ValueError, 'frame value'):
            frames.check_actual_sequence(replies, bad)
        with self.assertRaisesRegex(ValueError, 'cardinality'):
            frames.check_actual_sequence(replies, bad[:1])
        p['script'] = 'ffff'
        with self.assertRaisesRegex(ValueError, 'PQ original script'):
            frames.pq_exchanges(raw, attempt, rows, binary='aa'*32, lock='bb'*32)

    def test_attempt_retention_and_source_item_guard(self):
        event = {'kind': 'attempt', 'ordinal': 0}
        old = [{'events': [event]}, {'events': [event, event]}]
        attempt = {'generation': 1, 'transparent': {'legacy': [], 'pq': []},
                   'shielded': [], 'recovery': [], 'action': [], 'sapling': []}
        width = frames.measure(old[0]['events'], lf=False)['bytes']
        result = frames.attempt_frames(b'', attempt, old, [], mode='local',
                                       limits={'old_retained': width})
        self.assertFalse(result['oldRetention']['completed'])
        self.assertEqual(result['oldRetention']['accepted'], 1)
        attempt['shielded'] = [{'request': {'bundle': {'actions': [{}, {}]}}, 'response': {}}]
        with self.assertRaisesRegex(ValueError, 'item count limit'):
            frames.attempt_frames(b'', attempt, [], [], mode='local',
                                  limits={'mixed_items_exclusive': 2})

    def test_staged_old_messages_bind_each_trial(self):
        node = {'input': 'ab' * 8, 'stage': 3, 'personalization': '00' * 16}
        job = {'transaction': 3, 'input': 2, 'version': 6, 'layers': [[node, node]],
               'events': [{'kind': 'hash'}, {'kind': 'verify'}, {'kind': 'verify'}]}
        def batches(size, total):
            limits = dict(frames.LIMITS, blake_input=size, blake_batch_input=total)
            return list(frames.signing_frames(4, [job], limits))
        first, second = batches(8, 16)
        self.assertEqual([x[0]['identity']['signingRequest'] for x in (first, second)], [15, 22])
        self.assertEqual(first[0]['identity']['job'], 4)
        self.assertEqual(frames.measure(first, actual=wire(first))['bytes'], len(wire(first)))
        for size, total in ((7, 16), (8, 15)):
            with self.assertRaisesRegex(ValueError, 'old signing input capacity'):
                batches(size, total)
        self.assertEqual(batches(9, 17), [first, second])

    def test_commands_exclude_lf_and_publication_is_separate(self):
        req, rsp = {'op': 'read'}, {'state': ['a', 'b']}
        size = frames.measure(req)['bytes']
        result = frames.command_frames(req, rsp, request_actual=wire(req), response_actual=wire(rsp),
                                       command_body_limit=size-1, response_limit=1)
        self.assertTrue(result['requestFits'])
        self.assertFalse(result['responseFits'])
        self.assertFalse(frames.command_frames(req, rsp, command_body_limit=size-2)['requestFits'])


if __name__ == '__main__':
    unittest.main()
