import os
from pathlib import Path
import unittest

import nu8_generated_blocks as blocks
import nu8_generated_mixed as mixed
from review_transport import load
import v7_legacy_reference as legacy
import v7_pq_bonsai as bonsai

INPUTS = Path(os.environ.get('NU8_TRANSITION_INPUTS', 'missing-transition-inputs'))
PRODUCTS = Path(os.environ.get('NU8_MIXED_PRODUCTS', 'missing-mixed-products'))


class MixedLimitTests(unittest.TestCase):
    def test_padding_crosses_combined_cap_but_not_legacy_preflight(self):
        for name, target in ((mixed.LIMIT, 20_000), (mixed.EXCESS, 20_001)):
            with self.subTest(case=name):
                script = mixed._pad(mixed.STATIC[name] - mixed.STATIC[mixed.CHAIN])
                static = mixed.sigops.count(script, False) + 3  # Three P2PKH creations.
                self.assertLess(static, 20_000)
                self.assertEqual(static + 2, target)  # Two authorized PQ sites.


@unittest.skipUnless((INPUTS / 'MixedFixtures/h602.raw').is_file(), 'retained transition inputs unavailable')
class MixedSourceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        originals, cls.parents, _ = mixed._source(INPUTS)
        origin = mixed.base.txs(originals['h601'])[1]
        spent = mixed.recipes._created(origin, mixed.BRANCH, 601, 1, 1)
        original = mixed.base.txs(originals['h602'])[1]
        site, = mixed._frame(original, 1)[-1]['pqInputs']
        script = bytes.fromhex(site['auth']['scriptSig'][2])
        _, body = mixed.pq.parse(script, bytes.fromhex(spent['commitment']))
        key = body[1:-1]
        cls.stem, cls.legacy_receipts, cls.merge, cls.spent, cls.body, _ = mixed._prepare(20261225, cls.parents, key)
        cls.merge = staticmethod(cls.merge)

    def test_old_sighash_all_covers_the_other_resolved_input(self):
        spent = ([mixed._created(self.stem[0], 603, 1, i) for i in range(2)],
                 [mixed._created(self.stem[1], 603, 2, 0), self.parents[1]])
        for tx, ref, coins, receipt in zip(self.stem[1:3], (mixed.v5, mixed.v6), spent,
                                         self.legacy_receipts, strict=True):
            with self.subTest(version=receipt['request']['version']):
                context = {'target': 'transparent', 'inputIndex': 0, 'hashType': 1,
                           'previousOutputs': [{'value': int(c['value']), 'scriptPubKey': c['script']} for c in coins]}
                key, signature = bytes.fromhex(receipt['key']), bytes.fromhex(receipt['signature'])
                message = bytes.fromhex(ref.signature_tree(ref.parse(tx), context)['digest'])
                self.assertTrue(legacy.verify(key, signature[:-1], message))
                context['previousOutputs'][1]['value'] += 1
                other = bytes.fromhex(ref.signature_tree(ref.parse(tx), context)['digest'])
                self.assertFalse(legacy.verify(key, signature[:-1], other))

    def test_two_pq_sites_bind_different_shared_indices(self):
        blank = mixed.push.push(b'') + mixed.push.push(self.body)
        raw = self.merge(b'', blank, blank)
        src = mixed._frame(raw, 5)[-1]
        self.assertEqual([int(x['prevoutIndex'][0]) for x in src['pqInputs']], [2, 3])
        self.assertEqual(src['pqInputs'][0]['hash'][2], src['pqInputs'][1]['hash'][2])
        sites = mixed._v7_messages(raw, 5, self.spent)
        self.assertNotEqual(sites['pq', 0], sites['pq', 1])
        foreign = [*self.spent[:2], self.spent[3], self.spent[2]]
        with self.assertRaises(ValueError):
            mixed._v7_messages(raw, 5, foreign)

    @unittest.skipUnless((PRODUCTS / 'mixed.json').is_file(), 'retained mixed signing receipts unavailable')
    def test_replay_preserves_pq_verify_failure_and_effects(self):
        retained = load(PRODUCTS / 'mixed.json')
        templates, observed = mixed._templates(INPUTS, retained['seed'], blocks.Signing(rows=retained['pqSigning']))
        good, bad = (observed['products'][name] for name in (mixed.CHAIN, mixed.BAD))
        self.assertEqual(good['inventory'], bad['inventory'])
        self.assertEqual(templates[mixed.CHAIN][36:68], templates[mixed.BAD][36:68])
        self.assertNotEqual(templates[mixed.CHAIN][68:100], templates[mixed.BAD][68:100])
        receipt = retained['pqSigning'][1]
        key, signature = bytes.fromhex(receipt['key']), bytes.fromhex(receipt['signature'])
        first, last = map(bytes.fromhex, bad['signing']['pqSiteMessages'])
        self.assertTrue(bonsai.verify(key, first, mixed.pq.CONTEXT, signature))
        self.assertFalse(bonsai.verify(key, last, mixed.pq.CONTEXT, signature))
