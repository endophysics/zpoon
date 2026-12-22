import copy
import json
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / 'tools'))
import nu8_deployment_cases as cases
import nu8_deployment_reference as reference
import nu8_deployment_capabilities as capabilities


def consensus():
    return {'activations': {'blossom': 6, 'nu7': 480, 'nu8': 500},
            'nu7': {'nsmReissuanceHeight': 500},
            'subsidy': {'slowStartInterval': 0, 'maxSubsidy': 1_250_000_000,
                        'postBlossomHalvingInterval': 288,
                        'fundingStreams': [
                            {'id': 2, 'startHeight': 296, 'endHeight': 501, 'numerator': 8, 'denominator': 100},
                            {'id': 3, 'startHeight': 296, 'endHeight': 501, 'numerator': 12, 'denominator': 100}]}}


class DeploymentReference(unittest.TestCase):
    def test_wire_integer_domain(self):
        path = pathlib.Path(__file__).resolve().parents[1] / 'profiles/zcash-historical-mainnet-nu7.json'
        base = json.loads(path.read_text())['consensus']
        self.assertTrue(reference.wire_representable(base))
        paths = []
        paths += [('activations', k) for k in ('overwinter', 'sapling', 'blossom', 'heartwood',
                  'canopy', 'nu5', 'nu6', 'nu6_1', 'nu6_2', 'nu6_3', 'nu7', 'nu8')]
        paths += [('pow', k) for k in ('equihashN', 'equihashK', 'averagingWindow',
                  'maxAdjustUp', 'maxAdjustDown', 'preBlossomSpacing', 'postBlossomSpacing',
                  'minDifficultyAfterParentHeight')]
        paths += [('subsidy', k) for k in ('slowStartInterval', 'preBlossomHalvingInterval',
                  'postBlossomHalvingInterval', 'coinbaseMaturity', 'fundingPeriodLength')]
        paths += [('exceptions', k) for k in ('localFutureSeconds', 'mtpFutureFirstHeight', 'mtpFutureSeconds')]
        paths += [('orchardRestrictionStart',), ('nu8Stop',), ('nu7', 'nsmReissuanceHeight')]
        for path in paths:
            for value, expected in [(0, True), (2**32-1, True), (2**32, False), (-1, False), (True, False)]:
                with self.subTest(path=path, value=value):
                    c = copy.deepcopy(base)
                    target = c
                    for part in path[:-1]:
                        target = target[part]
                    target[path[-1]] = value
                    self.assertEqual(reference.wire_representable(c), expected)
        for group, field in [('exceptions', 'mtpFutureFirstHeight'),
                             ('pow', 'minDifficultyAfterParentHeight')]:
            for value in (None, 42, 2**32-1, 2**32):
                c = copy.deepcopy(base)
                c[group][field] = value
                self.assertEqual(reference.wire_representable(c), value != 2**32)
        for field in ('id', 'startHeight', 'endHeight', 'numerator', 'denominator'):
            c = copy.deepcopy(base)
            c['subsidy']['fundingStreams'][0][field] = 2**32
            self.assertFalse(reference.wire_representable(c))
        for value, expected in [(-(2**63), True), (2**63-1, True),
                                (-(2**63)-1, False), (2**63, False)]:
            for path in [('subsidy', 'maxMoney'), ('subsidy', 'maxSubsidy'),
                         ('nu7', 'initialNsmValueBalance')]:
                c = copy.deepcopy(base)
                c[path[0]][path[1]] = value
                self.assertEqual(reference.wire_representable(c), expected)
            c = copy.deepcopy(base)
            c['exceptions']['sproutBalanceCheckpoint'] = {'height': 2**32-1, 'value': value}
            self.assertEqual(reference.wire_representable(c), expected)
            c['subsidy']['lockboxDisbursements'] = [{'value': value}]
            c['exceptions']['sproutBalanceCheckpoint'] = None
            self.assertEqual(reference.wire_representable(c), expected)
        c = copy.deepcopy(base)
        c['exceptions']['sproutBalanceCheckpoint'] = {'height': 2**32, 'value': 0}
        self.assertFalse(reference.wire_representable(c))

    def test_capability_matrix_thresholds_match_wire_model(self):
        path = pathlib.Path(__file__).resolve().parents[1] / 'profiles/zcash-historical-mainnet-nu7.json'
        profile = json.loads(path.read_text())
        profile['consensus']['activations']['nu8'] = 3_543_500
        rows = [row for row in capabilities.matrix(profile)
                if row[0].startswith(('mtpFutureFirstHeight-', 'minDifficultyAfterParentHeight-', 'checkpoint-'))]
        self.assertEqual(len(rows), 18)
        for name, variant, _, expected in rows:
            with self.subTest(name=name):
                self.assertEqual(reference.wire_representable(variant['consensus']),
                                 expected['status'] != 'malformed')

    def test_exclusive_funding_and_reissuance(self):
        c = consensus()
        before = reference.rewards(c, 500, 20_001)
        self.assertEqual(before['scheduled'], 104_166_666)
        self.assertEqual(before['additional'], 17)
        self.assertEqual(dict(before['deposits']), {0: 12_500_001, 1: 8_333_334})
        self.assertEqual(before['reserve'], 19_984)
        after = reference.rewards(c, 501, before['reserve'])
        self.assertEqual(after['deposits'], [])
        c['nu7']['nsmReissuanceHeight'] = 501
        self.assertEqual(reference.rewards(c, 500, 20_001)['additional'], 0)

    def test_zero_and_late_subsidy(self):
        c = consensus()
        self.assertEqual(reference.rewards(c, 500, 0)['additional'], 0)
        c['activations']['nu8'] = 100_000
        self.assertEqual(reference.rewards(c, 100_000, 0)['subsidy'], 0)
        self.assertEqual(reference.rewards(c, 100_000, 1)['additional'], 1)

    def test_profile_variants_only_change_future_rules(self):
        base = {'profileId': 'base', 'network': {'name': 'base', 'zebraCompatible': True},
                'consensus': consensus()}
        base['consensus']['nu7']['nsmReissuanceHeight'] = 501
        baseline = copy.deepcopy(base)
        variants = dict(cases.profiles(base, 500, 485))
        self.assertEqual(base, baseline)
        for name, end, reissue in [('funding-before', 499, 501), ('funding-at', 500, 500), ('funding-after', 502, 499)]:
            c = variants[name]['consensus']
            self.assertEqual(c['nu7']['nsmReissuanceHeight'], reissue)
            self.assertEqual([x['endHeight'] for x in c['subsidy']['fundingStreams']], [end, end])
            self.assertEqual(reference.rewards(c, 500, 20_001)['deposits'] != [], name == 'funding-after')
        with self.assertRaises(ValueError):
            list(cases.profiles(base, 500, 500))
        with self.assertRaises(ValueError):
            list(cases.profiles(base, 500, 501))


if __name__ == '__main__':
    unittest.main()
