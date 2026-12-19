"""Consumer-visible controls for block mutation challenge construction."""
from copy import deepcopy
import hashlib
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import mixed_block_reference as old
import v7_block_mutations as mutations
import v7_block_reference as ref


class BlockMutationControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = mutations._requests()

    def observation(self, name):
        _, _, _, challenge, positive = mutations.FAULTS[name]
        q = self.rows[challenge]
        p = self.rows[positive]
        baseline, preserved = ref.expected(q), ref.expected(p)
        self.assertEqual(baseline['status'], 'ok')
        self.assertEqual(preserved['status'], 'ok')
        mutant = mutations._mutant_expected(name, q, baseline)
        self.assertNotEqual(mutant, baseline, name)
        self.assertEqual(mutations._mutant_expected(name, p, preserved), preserved, name)
        return q, baseline, mutant

    def test_inventory_and_all_positive_controls(self):
        self.assertEqual(set(mutations.FAULTS), {'drop-v7-leaf', 'v7-as-legacy',
            'truncate-paired-list', 'wrong-padding', 'omit-terminator',
            'different-interval', 'early-parent-reset', 'bypass-manifest-coverage',
            'omit-cut-equality', 'substitute-occurrence', 'scan-capability-first', 'shielded-prefix-coverage'})
        for name in mutations.FAULTS:
            with self.subTest(name=name):
                self.observation(name)

    def test_leaf_and_pair_mutants_do_not_erase_reported_occurrences(self):
        for name in ('drop-v7-leaf', 'truncate-paired-list'):
            _, baseline, mutant = self.observation(name)
            self.assertEqual(mutant['occurrences'], baseline['occurrences'])
            self.assertEqual(mutant['count'], baseline['count'])
            self.assertEqual(mutant['referenceLayers'], baseline['referenceLayers'])
            self.assertNotEqual(mutant['transactionRoot'], baseline['transactionRoot'])
        _, baseline, mutant = self.observation('v7-as-legacy')
        self.assertEqual(mutant['occurrences'][0]['authorizationLeaf'], 'ff' * 32)
        self.assertEqual(mutant['transactionRoot'], baseline['transactionRoot'])
        self.assertEqual(mutant['authorizationRoot'], 'ff' * 32)

    def test_padding_and_combined_input_are_distinct(self):
        _, baseline, mutant = self.observation('wrong-padding')
        self.assertEqual(mutant['referenceLayers'], baseline['referenceLayers'])
        self.assertEqual(mutant['transactionRoot'], baseline['transactionRoot'])
        self.assertNotEqual(mutant['authorizationRoot'], baseline['authorizationRoot'])
        q, baseline, mutant = self.observation('omit-terminator')
        layer = baseline['referenceLayers']['combinedCommitment']
        message = bytes.fromhex(layer['input'])
        self.assertEqual(len(message), 96)
        self.assertEqual(message[-32:], bytes(32))
        self.assertEqual(mutant['combinedCommitment'], old._display(old._blake(old.COMMITMENT_PERSONALIZATION, message[:-32])))
        self.assertEqual(mutant['referenceLayers']['combinedCommitment']['input'], layer['input'])
        self.assertEqual(mutant['contextCheck'], 'combined')

    def test_interval_and_history_are_source_specific(self):
        q, baseline, mutant = self.observation('different-interval')
        source = bytes.fromhex(q['sourceHex'])
        self.assertNotEqual(q['start'], 0)
        self.assertEqual(mutant['header']['rawSha256'], hashlib.sha256(source).hexdigest())
        self.assertEqual(mutant['transactionRoot'], baseline['transactionRoot'])
        q, baseline, mutant = self.observation('early-parent-reset')
        auth = bytes.fromhex(baseline['authorizationRoot'])[::-1]
        digest = old._blake(old.COMMITMENT_PERSONALIZATION, bytes(32) + auth + bytes(32))
        self.assertEqual(mutant['combinedCommitment'], old._display(digest))
        self.assertEqual(mutant['contextCheck'], 'combined')
        self.assertEqual(mutant['referenceLayers']['combinedCommitment']['parentHistoryRoot'], q['context']['history'])

    def test_manifest_bypass_preserves_block_but_changes_real_consumer(self):
        _, baseline, mutant = self.observation('bypass-manifest-coverage')
        self.assertNotEqual(mutant['resolver'], baseline['resolver'])
        expected = deepcopy(baseline)
        expected['resolver'] = mutant['resolver']
        self.assertEqual(mutant, expected)

    def test_resolver_mutations_are_after_header_success(self):
        _, baseline, mutant = self.observation('omit-cut-equality')
        self.assertEqual(baseline['contextCheck'], 'ok')
        self.assertEqual(baseline['resolver']['error'], 'Zcash.Experimental.NU8.Block.Resolver.Error.context')
        self.assertIn('rows', mutant['resolver'])
        self.assertEqual(mutant['resolver']['parent'], baseline['resolver']['parent'])
        _, baseline, mutant = self.observation('substitute-occurrence')
        self.assertEqual(mutant['contextCheck'], 'ok')
        self.assertEqual(mutant['occurrences'], baseline['occurrences'])
        self.assertEqual(mutant['resolver']['error'], 'duplicate')

    def test_capability_scan_selects_later_failure_only(self):
        _, baseline, mutant = self.observation('scan-capability-first')
        self.assertEqual(baseline['contextCheck'], 'ok')
        self.assertEqual(baseline['resolver']['error'], 'Zcash.Experimental.NU8.Block.Resolver.Error.frame 1 "budget"')
        baseline['resolver']['error'] = 'unsupported:2'
        self.assertEqual(mutant, baseline)

    def test_coupled_coverage_relaxes_only_missing_answer(self):
        _, baseline, mutant = self.observation('shielded-prefix-coverage')
        missing = next(a for a in baseline['resolver']['shielded']['attempts'] if a['name'] == 'missing')
        self.assertEqual(missing['outcome'], 'association')
        missing['outcome'] = 'covered'
        self.assertEqual(baseline, mutant)

    def test_mutation_anchors_reject_ambiguity(self):
        with self.assertRaises(ValueError):
            mutations._replace('same same', 'same', 'other')
        with self.assertRaises(ValueError):
            mutations._replace('absent', 'same', 'other')

    def test_proof_failure_is_at_fixed_witness_not_dependency(self):
        source = 'theorem witness : 1 = 96 := by\n  decide\n'
        good = {'module': 'x', 'code': 1,
                'stdout': 'Exec.lean:2:2: error: Tactic `decide` proved 1 = 96 is false\n', 'stderr': ''}
        self.assertTrue(mutations._proof_failure(good, source))
        dependency = dict(good, stdout='Exec.lean:1:0: error: unknown constant 96\n')
        self.assertFalse(mutations._proof_failure(dependency, source))
        extra_error = dict(good, stdout=good['stdout'] + 'Other.lean:1:0: error: missing import\n')
        self.assertFalse(mutations._proof_failure(extra_error, source))
        self.assertFalse(mutations._valid_logs([dict(good, code=False)], ['x'], [0]))


if __name__ == '__main__':
    unittest.main()
