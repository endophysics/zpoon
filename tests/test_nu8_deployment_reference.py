import copy
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / 'tools'))
import nu8_deployment_cases as cases
import nu8_deployment_reference as reference


def consensus():
    return {'activations': {'blossom': 6, 'nu7': 480, 'nu8': 500},
            'nu7': {'nsmReissuanceHeight': 500},
            'subsidy': {'slowStartInterval': 0, 'maxSubsidy': 1_250_000_000,
                        'postBlossomHalvingInterval': 288,
                        'fundingStreams': [
                            {'id': 2, 'startHeight': 296, 'endHeight': 501, 'numerator': 8, 'denominator': 100},
                            {'id': 3, 'startHeight': 296, 'endHeight': 501, 'numerator': 12, 'denominator': 100}]}}


class DeploymentReference(unittest.TestCase):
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
