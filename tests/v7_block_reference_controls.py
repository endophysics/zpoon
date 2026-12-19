"""Controls for source-derived block expectations and strict manifest comparison."""
from copy import deepcopy
import hashlib
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import v7_block_cases as corpus
import v7_block_reference as ref


class BlockReferenceControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = corpus.cases()
        cls.requests = {ident: request for ident, _, request in cls.rows}

    def result(self, ident):
        return ref.expected(self.requests[ident])

    def test_inventory_and_expected_outcomes(self):
        self.assertEqual(len(self.rows), len(self.requests))
        families = {family for _, family, _ in self.rows}
        self.assertTrue({'grammar','mixture','multiple-v7','tree-duplicate','tree-padding',
                         'empty','bounds','malformed','selector','opaque','resource',
                         'auth-only','typed','context','resolver-dependencies'} <= families)
        for ident in ('all-grammars','three-distinct-v7','pq-and-shielded',
                      'opaque-framed','prefix-suffix','resolver-two-level-chain'):
            self.assertEqual(self.result(ident)['status'], 'ok', ident)
        for ident in ('opaque-unsupported','opaque-late','exact-suffix','wrong-group',
                      'unknown-flagged-version','zero-count-computed','header-truncated',
                      'count-truncated','map-truncated','transaction-truncated'):
            self.assertEqual(self.result(ident)['status'], 'error', ident)

    def test_every_source_occurrence_is_bound(self):
        q = self.requests['all-grammars']; result = ref.expected(q)
        raw = bytes.fromhex(q['sourceHex'])
        at = result['countSpan'][1]
        for ordinal, item in enumerate(result['occurrences']):
            a, b = item['span']
            self.assertEqual((item['ordinal'], a), (ordinal, at))
            self.assertEqual(item['rawHex'], raw[a:b].hex())
            at = b
        self.assertEqual(at, result['span'][1])

    def test_manifest_controls(self):
        expected = self.result('three-distinct-v7')
        variants = []
        dropped = deepcopy(expected); dropped['occurrences'].pop(); variants.append(dropped)
        extra = deepcopy(expected); extra['occurrences'].append(deepcopy(extra['occurrences'][0])); variants.append(extra)
        swapped = deepcopy(expected); swapped['occurrences'].reverse(); variants.append(swapped)
        shifted = deepcopy(expected)
        a, b = shifted['occurrences'][:2]
        a['rawHex'], b['rawHex'] = b['rawHex'], a['rawHex']
        variants.append(shifted)
        self.assertTrue(ref.compare(expected, deepcopy(expected)))
        for actual in variants: self.assertFalse(ref.compare(expected, actual))
        self.assertFalse(ref.compare({'value':1}, {'value':True}))

    def test_trees_and_authorization_noninterference(self):
        x = self.result('auth-length-original'); y = self.result('auth-length-changed')
        self.assertEqual(x['transactionRoot'], y['transactionRoot'])
        self.assertNotEqual(x['authorizationRoot'], y['authorizationRoot'])
        self.assertNotEqual(x['occurrences'][1]['span'], y['occurrences'][1]['span'])
        p = self.result('legacy-placeholder-padding')['referenceLayers']['authorizationTree']
        self.assertEqual(p['leaves'][0], 'ff'*32)
        self.assertEqual(p['paddedLeaves'][-1], '00'*32)
        self.assertTrue(self.result('duplicate-final-pair')['legacyTailMutated'])
        self.assertTrue(self.result('duplicate-nontail')['duplicateTxids'])
        self.assertFalse(self.result('duplicate-nontail')['legacyTailMutated'])

    def test_context_and_resolver(self):
        self.assertEqual(self.result('context-match')['contextCheck'], 'ok')
        self.assertEqual(self.result('context-header-mismatch')['contextCheck'], 'combined')
        self.assertEqual(self.result('context-reset-history')['contextCheck'], 'combined')
        self.assertEqual(self.result('context-branch-mismatch')['contextCheck'], 'branch')
        self.assertIsNone(self.result('context-other-mode')['combinedCommitment'])
        layers = self.result('context-match')['referenceLayers']['combinedCommitment']
        self.assertEqual(len(bytes.fromhex(layers['input'])), 96)
        self.assertTrue(layers['input'].endswith('00'*32))
        chain = self.result('resolver-two-level-chain')['resolver']
        forward = self.result('resolver-forward-reference')['resolver']
        self.assertEqual(chain['rows'][2]['spent'], chain['rows'][1]['created'])
        self.assertEqual(forward['error'], 'missing')
        self.assertEqual(self.result('resolver-other-epoch')['resolver']['error'], 'epoch')
        self.assertEqual(self.result('resolver-old-alias')['resolver']['error'], 'unsupported:1')
        mixed = self.result('resolver-mixed-v5-v7-v6')['resolver']['rows']
        self.assertEqual([row['version'] for row in mixed], ['7', '5', '7', '6'])
        for creator, consumer in zip(mixed[1:3], mixed[2:], strict=True):
            self.assertEqual(consumer['spent'], creator['created'])

    def test_sha_interpretation_is_exact(self):
        q = self.requests['all-grammars']
        rows = ref.sha_rows(q)
        self.assertTrue(rows)
        self.assertEqual(len(rows), len({r['input'] for r in rows}))
        for row in rows:
            self.assertEqual(hashlib.sha256(bytes.fromhex(row['input'])).hexdigest(), row['digest'])
        self.assertEqual(ref.sha_rows(self.requests['opaque-unsupported']), [])


if __name__ == '__main__':
    unittest.main()
