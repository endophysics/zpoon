"""Pure selection controls; the native campaign independently challenges its real transcript."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import historical_difficulty_vectors as difficulty
import modern_conformance as modern
from modern_controls import challenge
import script_vm_reference as vm


class ReviewedComponents(unittest.TestCase):
    def test_reached_demand_is_terminal(self):
        # Reuse the existing isolated, supplied VM schedule. Never construct a
        # transaction or treat a locally failed signature as a terminal error.
        cases = {row['id']: row for row in vm.cases()}
        for name, result in [('sighash-04', 'hashType'), ('sighash-single-missing', 'single'),
                             ('sighash-bad-key-before-tag', 'ok'), ('sighash-01', 'ok')]:
            with self.subTest(case=name):
                observed = vm.expected(cases[name])
                self.assertEqual(observed['status'], result)
                if result != 'ok':
                    self.assertEqual(observed['events'][-1]['kind'], 'attempt')

    def test_frozen_component_boundary(self):
        rows = modern.checked_corpus(ROOT)
        named = {request['id']: answer for request, answer in rows}
        row = next(v for v in difficulty.VECTORS if v.id == 'short-window-h102-discrepancy')
        self.assertNotEqual(difficulty.source_bits(row), named['difficulty/' + row.id]['bits'])
        self.assertEqual(named['transaction/v5-adjacent-branch']['stage'], 'context_branch')
        self.assertEqual(named['transaction/v6-before-activation']['stage'], 'context_version')
        self.assertEqual(named['transaction/v6-continuation']['status'], 'ok')
        # Isolated comparison-logic test, not a native observation.
        killed = challenge(rows, list(modern.replies(rows)))
        self.assertIn('source-and-reporter-coupled', killed)
        if 'shielded' in modern.OPERATIONS:
            self.assertIn('unused-reconstructed-message', killed)
            self.assertIn('ignored-fdldf', killed)
            self.assertTrue(named['transparent/pq_signed']['verified'])
            self.assertFalse(named['transparent/pq_changed_context']['verified'])


if __name__ == '__main__':
    unittest.main()
