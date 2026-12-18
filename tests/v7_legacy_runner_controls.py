#!/usr/bin/env python3
"""Exercise exact legacy result and native exchange association."""
import copy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import v7_legacy_qualification as gate


class RunnerControls(unittest.TestCase):
    def setUp(self):
        self.rows = [('first', 'test', {'id': 'first', 'job': '7'}),
                     ('second', 'test', {'id': 'second', 'job': '8'})]
        event = {'kind': 'hash', 'phase': 'lock', 'program': 'a8', 'pc': 0, 'opcode': 168,
                 'ordinal': 0, 'algorithm': 'sha256', 'input': '',
                 'output': 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'}
        record = {'occurrence': 4, 'index': 0, 'unlock': '', 'lock': 'a8', 'lockTime': 0,
                  'sequence': 0, 'message': '01' * 32, 'events': [event], 'outcome': 'ok'}
        self.expected = [{'id': 'first', 'parent': 'p', 'scope': 'conditional-legacy',
                          'proposal': {}, 'coverage': [record]},
                         {'id': 'second', 'parent': 'p', 'error': 'epoch'}]

    def test_exact_response_inventory(self):
        gate.compare(self.rows, self.expected, self.expected)
        for altered in (self.expected[:-1], [self.expected[0], self.expected[0]],
                        [dict(self.expected[1], id='first'), self.expected[1]]):
            with self.assertRaises(ValueError):
                gate.compare(self.rows, self.expected, altered)
        self.assertEqual(len(gate.challenge(self.rows, self.expected, self.expected)), 6)

    def test_primitive_context_and_result(self):
        frames = gate.primitive_records(self.rows, self.expected)
        requests = [r for r, _ in frames]
        replies = [r for _, r in frames]
        gate.check_primitives(self.rows, self.expected, requests, replies)
        for field in ('id', 'job', 'occurrence', 'index', 'event', 'message'):
            changed = copy.deepcopy(requests)
            changed[0][0]['context'][field] = None
            with self.assertRaises(ValueError):
                gate.check_primitives(self.rows, self.expected, changed, replies)
        changed = copy.deepcopy(replies)
        changed[0][0]['result'] = '00' * 32
        with self.assertRaises(ValueError):
            gate.check_primitives(self.rows, self.expected, requests, changed)
        with self.assertRaises(ValueError):
            gate.check_primitives(self.rows, self.expected, requests * 2, replies * 2)


if __name__ == '__main__':
    unittest.main()
