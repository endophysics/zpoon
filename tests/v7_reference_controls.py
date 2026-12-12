"""Literal and adversarial controls for the independent V7 evidence path."""
import sys
import unittest
from unittest.mock import patch
from pathlib import Path
from copy import deepcopy

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import v7_cases as cases
import v7_reference as ref


class V7ReferenceControls(unittest.TestCase):
    def test_inventory_and_comparator_poisons(self):
        self.assertTrue(all(cases.run_controls().values()))

    def test_literal_empty_and_missing_final_count(self):
        result = ref.observe(cases.request('0700008020a387875b16a53700000000000000'))
        self.assertEqual(result['value'], {'header': ['2147483655','2273813280','933566043','0'], 'deltas': [], 'effects': [], 'auths': []})
        self.assertEqual(result['headerSpans'], [['0','4'],['4','8'],['8','12'],['12','16']])
        self.assertEqual((result['stop'], result['effectEnd']), ('19','18'))
        self.assertEqual(ref.observe(cases.request('0700008020a387875b16a537000000000000'))['error'], 'truncated')

    def test_independent_bytes_writer_and_full_width(self):
        v = cases.value([('1','2','-9223372036854775808')], [('18446744073709551615','253','aabb')])
        expected = '0700008020a387875b16a53700000000010102000000000000008001ffffffffffffffffff fdfd0002aabb00'.replace(' ', '')
        self.assertEqual(ref.encode(v).hex(), expected)
        obs = ref.observe(cases.request(expected))
        self.assertEqual(obs['value'], v)
        self.assertEqual(obs['reconstructed'], expected)

    def test_weakened_reference_is_rejected(self):
        rows = cases.cases()
        original = ref.canonical
        try:
            ref.canonical = lambda value: True
            with self.assertRaises(ValueError): cases.validate_inventory(rows)
        finally:
            ref.canonical = original

    def test_stale_reference_pin_is_rejected(self):
        rows = cases.cases(); original = ref.SOURCE
        try:
            ref.SOURCE = '0' * 40
            with self.assertRaises(ValueError): cases.validate_inventory(rows)
        finally:
            ref.SOURCE = original

    def test_substituted_observation_is_rejected(self):
        row = next(r for r in cases.cases() if r['id'] == 'sparse')
        expected = ref.observe(row['request']); actual = deepcopy(expected)
        actual['value']['effects'][1] = deepcopy(actual['value']['effects'][0])
        self.assertFalse(ref.compare(expected, actual))
        self.assertFalse(ref.compare({'x': True}, {'x': 1}))

    def test_request_substitution_is_rejected(self):
        rows = cases.cases()
        sparse = next(row for row in rows if row['id'] == 'sparse')
        opaque = next(row for row in rows if row['id'] == 'opaque')
        self.assertEqual(len(ref.observe(sparse['request'])['maps'][1]['records']), 2)
        self.assertEqual(len(ref.observe(opaque['request'])['maps'][1]['records']), 2)
        sparse['request'] = deepcopy(opaque['request'])
        with self.assertRaisesRegex(ValueError, 'request identity mismatch'):
            cases.validate_inventory(rows)

    def test_producer_cannot_erase_required_witnesses(self):
        healthy = cases.cases()
        cases.validate_inventory(healthy)
        requests = {row['id']: row['request'] for row in healthy}
        replacements = {
            'raw-high-expiry': requests['empty'],
            'delta-only': requests['empty'],
            'effect-only': requests['empty'],
            'nonzero-start': requests['empty'],
            'bounded': requests['nonzero-start'],
            'opaque': requests['known-empty-transparent'],
            'budget-fit': requests['budget-roomy'],
            'checked-expiry-edge': dict(requests['checked-expiry-edge'], op='exact'),
            'identifier-not-index': dict(requests['identifier-not-index'], queries=[]),
            'write-prefix': dict(requests['write-prefix'], leading=''),
            'write-valid': dict(requests['write-valid'], value=cases.value()),
        }
        for ident, replacement in replacements.items():
            with self.subTest(case=ident):
                self.assertNotIn('error', ref.observe(replacement))
                # The producer itself now emits this positive for every call,
                # including any attempt to "freeze" a second invocation.
                drifted = [dict(row, request=replacement) if row['id'] == ident else row for row in healthy]
                with patch.object(cases, 'cases', return_value=drifted):
                    with self.assertRaisesRegex(ValueError, 'request identity mismatch: ' + ident):
                        cases.validate_inventory(cases.cases())

    def test_nested_payload_and_altered_prefix_boundaries(self):
        rows = {row['id']: row['request'] for row in cases.cases()}
        first = ref.observe(rows['nested-first-exact'])
        second = ref.observe(rows['nested-second-exact'])
        prefix = ref.observe(rows['nested-first-prefix'])
        self.assertEqual((prefix['stop'], prefix['reconstructed']), (first['stop'], first['reconstructed']))
        self.assertEqual(prefix['stop'], '41')
        self.assertEqual(first['stop'], rows['nested-second-exact']['start'])
        self.assertEqual(first['value']['effects'][0][2], cases.EMPTY)
        self.assertEqual(second['value']['deltas'], [['3', '4', '-7']])
        altered = ref.observe(rows['altered-length-valid'])
        self.assertEqual(altered['value']['effects'], [['1', '0', '']])
        self.assertEqual(int(altered['stop']) + 1, int(rows['altered-length-valid']['limit']))

    def test_literal_positions_and_budget_edges(self):
        rows = {row['id']: row['request'] for row in cases.cases()}
        for ident, position in [('aggregate-maps', '27'), ('count-64-huge', '16'),
                                ('length-32-huge', '25'), ('length-64-short', '20')]:
            with self.subTest(ident=ident):
                self.assertEqual(ref.observe(rows[ident])['position'], position)
        self.assertIn('encoded', ref.observe(rows['write-cap-exact']))
        self.assertEqual(ref.observe(rows['write-cap-one-under'])['error'], 'resourceRefused')

if __name__ == '__main__':
    unittest.main()
