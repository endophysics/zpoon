"""Focused source-model checks; no mining, worker, or prover is invoked."""
import json
import os
from pathlib import Path
import unittest

from fees_reference import coinbase, declared
import nu8_generated_deployments as schedules
import nu8_suffix as suffix
import nu8_suffix_cases as recipes
from typed_coin_cases import _source
from v7_legacy_reference import verify


class DeploymentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        default = Path(__file__).resolve().parents[1] / 'artifacts/transition-queries/worker'
        cls.inputs = Path(os.environ.get('NU8_DEPLOYMENT_INPUTS', default))
        cls.early = schedules.derive_prefix(cls.inputs, 'a500')
        cls.late = schedules.derive_prefix(cls.inputs, 'a642')
        cls.seed = 20261225

    def test_source_cuts_match_retained_replay(self):
        for name, prefix in [('a500', self.early), ('a642', self.late)]:
            with self.subTest(name=name):
                path = self.inputs / 'Deployment' / name / 'parent.json'
                head, *pages = json.loads(path.read_bytes())['state']['snapshot']
                parent = head['state']
                peaks = [entry for page in pages if page.get('component') == 'historyPeaks' for entry in page['entries']]
                self.assertEqual(prefix.tip[::-1].hex(), parent['tip'])
                self.assertEqual(prefix.chainwork, int(parent['chainWork']))
                self.assertEqual(prefix.history, dict(parent['history'], peaks=peaks))
                self.assertEqual(prefix.reserve, parent['nsmValueBalance'])
                self.assertEqual(prefix.deferred, parent['deferredValueBalance'])
                self.assertEqual(tuple(x[::-1].hex() for x in prefix.roots),
                                 tuple(parent[k + 'Root'] for k in ('sapling', 'orchard', 'ironwood')))

    def test_mined_baseline_targets_match_original_windows(self):
        for height, prefix in [(500, self.early), (642, self.late)]:
            with self.subTest(height=height):
                directory = self.inputs / 'Deployment' / f'a{height}'
                positive = next(s for s in json.loads((directory / 'cases.json').read_bytes())['steps']
                                if s['kind'] in ('accept', 'eligible'))
                raw = bytes.fromhex((directory / (positive['sha256'] + '.hex')).read_text())
                tx, _, _ = schedules._coinbase(prefix, self.seed, height, prefix.reserve, 'fresh')
                _, header = schedules._template(prefix, self.seed, height, prefix.tip, prefix.history,
                                                prefix.window, [tx], 'fresh')
                self.assertEqual(header['expectedBits'], schedules._window_row(raw)[1])
                self.assertGreater(header['time'], header['medianPast'])

    def test_early_funding_redirects_both_kinds_and_ends_exclusively(self):
        reserve = self.early.reserve
        for height in range(500, 503):
            tx, plan, _ = schedules._coinbase(self.early, self.seed, height, reserve, 'fresh')
            fields = coinbase(declared(_source(tx))['effects'][1])
            self.assertEqual([k for k, amount in fields['deposits'] if amount > 0], [0, 1] if height < 502 else [])
            if height == 501:
                wrong, _, _ = schedules._coinbase(self.early, self.seed, height, reserve, 'wrong-deposit')
                deposits = coinbase(declared(_source(wrong))['effects'][1])['deposits']
                self.assertEqual(deposits, [(k, v + (1 if k == 0 else -1)) for k, v in fields['deposits']])
            elif height == 502:
                wrong, _, _ = schedules._coinbase(self.early, self.seed, height, reserve, 'late-deposit')
                deposits = coinbase(declared(_source(wrong))['effects'][1])['deposits']
                self.assertEqual(deposits, [(0, fields['subsidy'] * 12 // 100), (1, fields['subsidy'] * 8 // 100)])
            self.assertLess(plan['reserve'], reserve)
            reserve = plan['reserve']

    def test_late_subsidy_omission_and_context_bits_are_separate(self):
        prefix = self.late
        good, plan, _ = schedules._coinbase(prefix, self.seed, 642, prefix.reserve, 'fresh')
        wrong, _, _ = schedules._coinbase(prefix, self.seed, 642, prefix.reserve, 'wrong-subsidy')
        def fields(tx):
            return coinbase(declared(_source(tx))['effects'][1])
        self.assertEqual((fields(good)['deposits'], fields(wrong)['deposits']), ([], []))
        self.assertEqual(fields(good)['subsidy'] - fields(wrong)['subsidy'], plan['additional'])
        self.assertGreater(plan['additional'], 0)
        context = prefix, self.seed, 642, prefix.tip, prefix.history, prefix.window, [good]
        good_block, good_header = schedules._template(*context, 'fresh')
        wrong_block, wrong_header = schedules._template(*context, 'wrong-bits')
        self.assertEqual(good_block[:104] + good_block[108:], wrong_block[:104] + wrong_block[108:])
        self.assertLess(schedules.decode_compact(wrong_header['bits']), schedules.decode_compact(good_header['bits']))

    def test_original_donor_binds_distinct_mixed_spend_paths(self):
        cases = ((self.early, 502, (5, 6)), (self.late, 642, ()))
        messages = []
        for prefix, height, versions in cases:
            chain, signed, output = schedules._donor_chain(prefix, self.seed, height, versions)
            message = bytes.fromhex(signed['message'])
            messages.append(message)
            self.assertTrue(verify(bytes.fromhex(signed['key']), bytes.fromhex(signed['signature'])[:-1], message))
            earlier = prefix.reserve
            if height == 502:
                for prior_height in (500, 501):
                    _, prior, _ = schedules._coinbase(prefix, self.seed, prior_height, earlier, 'fresh')
                    earlier = prior['reserve']
            coinbase_tx, plan, _ = schedules._coinbase(prefix, self.seed, height, earlier, 'fresh')
            projection = suffix.transparent_projection([recipes._entry(prefix.donor)], [coinbase_tx, *chain],
                                                       schedules.BRANCH, height)
            rows = projection['rows']
            self.assertEqual([row['version'] for row in rows], [7, 7, *versions])
            self.assertEqual(rows[1]['spent'], [prefix.donor])
            for previous, child in zip(rows[1:], rows[2:]):
                self.assertEqual(child['spent'], [previous['created'][0]])
            self.assertIn(output, projection['inventory'])
            if not versions:
                successor, _, _ = schedules._coinbase(prefix, self.seed, height + 1, plan['reserve'], 'fresh')
                available = [recipes._entry(dict(coin, creator=None)) for coin in projection['inventory']]
                follow = suffix.transparent_projection(available,
                    [successor, schedules._spend_true(5, height + 1, output)], schedules.BRANCH, height + 1)
                self.assertEqual(follow['rows'][1]['spent'], [dict(output, creator=None)])
        self.assertNotEqual(*messages)


if __name__ == '__main__':
    unittest.main()
