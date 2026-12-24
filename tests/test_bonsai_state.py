import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))

from bonsai_state import compare, diagnostics, events, frames, same, seconds
from bonsai_acceptance_qualification import initial_check
from bonsai_selection_qualification import initial_check as selection_initial
from v7_digest_json import loads


class StateControls(unittest.TestCase):
    def test_strict_json(self):
        for wire, error in ((b'{"nested":{"accepted":false,"accepted":true}}', 'duplicate'),
                            (b'{"seconds":NaN}', 'non-finite'),
                            (b'{"seconds":1e999}', 'non-finite')):
            with self.subTest(wire=wire), self.assertRaisesRegex(ValueError, error):
                loads(wire)

    def test_typed_observation_and_unknown_fields(self):
        expected = {'state': {'height': 1, 'accepted': True}, 'attempts': [{'accepted': False}]}
        same(expected, {'state': {'height': 1, 'accepted': True}, 'attempts': [{'accepted': False}]}, 'state mismatch')
        for altered in ({'state': {'height': True, 'accepted': True}, 'attempts': [{'accepted': False}]},
                        {'state': {'height': 1, 'accepted': 1}, 'attempts': [{'accepted': False}]},
                        {'state': {'height': 2, 'accepted': True}, 'attempts': [{'accepted': False}]},
                        {'state': {'height': 1, 'accepted': True, 'extra': 0}, 'attempts': [{'accepted': False}]},
                        {'state': [], 'attempts': [{'accepted': False}]}):
            with self.subTest(altered=altered), self.assertRaisesRegex(ValueError, 'state mismatch'):
                same(altered, expected, 'state mismatch')

    def test_receipt_nonce_and_all_fields(self):
        left = {'session': 7, 'attempts': [{'scope': {'session': 7}, 'resolution': {'id': '7:3', 'value': 2}}]}
        right = {'session': 9, 'attempts': [{'scope': {'session': 9}, 'resolution': {'id': '9:3', 'value': 2}}]}
        compare(left, right, 7, 9)
        right['attempts'][0]['resolution']['id'] = '8:3'
        with self.assertRaisesRegex(ValueError, 'receipt id mismatch'):
            compare(left, right, 7, 9)
        right['attempts'][0]['resolution']['id'] = '9:3'
        right['attempts'][0]['resolution']['value'] = 3
        with self.assertRaisesRegex(ValueError, 'value mismatch'):
            compare(left, right, 7, 9)
        right['attempts'][0]['resolution']['value'] = True
        with self.assertRaisesRegex(ValueError, 'type mismatch'):
            compare(left, right, 7, 9)

    def test_native_diagnostic_contract(self):
        diagnostics('', 'local', 8, 'unused')
        for mode, text, reason in (
                ('local', 'provider invoked\n', 'unexpected local'),
                ('native', '', 'diagnostic frames'),
                ('native', 'x\n{}\n{}\n', 'diagnostic frames'),
                ('native', '{"request":{"binding":{}}, "accepted":0}\n{}\n', 'diagnostic verdict'),
                ('native', '{"request":{"binding":{}}, "accepted":false}\n{}\n', 'diagnostic id'),
                ('native', '{"a":1,"a":2}\n{}\n', 'duplicate')):
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, reason):
                diagnostics(text, mode, 8, 'expected')

    def test_event_boolean(self):
        self.assertEqual([x['accepted'] for x in events([{'operation': 'verify', 'accepted': True},
                                                        {'operation': 'verify', 'accepted': False}])], [True, False])
        for value in (1, 0, 'true', None):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, 'accepted must be boolean'):
                list(events({'operation': 'verify', 'accepted': value}))

    def test_framing(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'raw'
            path.write_bytes(b'{"ok":true}\n')
            self.assertEqual(frames(path, 1), [{'ok': True}])
            for raw, message in ((b'{"ok":true}', 'unterminated'), (b'{}\n{}\n', 'surplus'),
                                 (b'', 'missing retained')):
                path.write_bytes(raw)
                with self.subTest(raw=raw), self.assertRaisesRegex(ValueError, message):
                    frames(path, 1)

    def test_elapsed_domain(self):
        for value in (0, 0.1, 1800):
            seconds(value)
        for value in (True, -1, 1801, float('nan'), '1'):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, 'invalid elapsed'):
                seconds(value)

    def test_initial_schema(self):
        a = {'announced': None, 'attempts': [], 'basis': 'historical', 'generation': 0,
             'height': 599, 'issued': [], 'observed': {}, 'phase': 'historical', 'progress': 0,
             'reason': '', 'session': 3, 'status': 'initialized'}
        initial_check(a)
        a['generation'] = False
        with self.assertRaisesRegex(ValueError, 'initial generation'):
            initial_check(a)
        a.pop('session')
        with self.assertRaisesRegex(ValueError, 'initial fields'):
            initial_check(a)
        tip = dict(cut=599, height=599, phase='historical', rank=0, status='missingAnchor', tip='x', work='0')
        s = {'attempts': [], 'checked': [tip], 'detail': None, 'height': 599, 'issued': [],
             'notices': 0, 'owner': [3, 599, 0], 'phase': 'historical', 'progress': 0,
             'rank': 0, 'state': {}, 'status': 'checked', 'ticket': None, 'tip': 'x', 'work': '0'}
        selection_initial(s)
        with self.assertRaisesRegex(ValueError, 'selection initial tips'):
            selection_initial(dict(s, checked=[dict(tip, status='checked')]))
        s['owner'][1] = True
        with self.assertRaisesRegex(ValueError, 'selection owner'):
            selection_initial(s)


if __name__ == '__main__':
    unittest.main()
