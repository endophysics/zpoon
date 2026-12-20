"""Small integer and association regressions; real sessions are gate-owned."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import seed_histories as histories
import seed_reference as reference


def _sample(seed=2):
    init = {'profileId': 'research', 'profileSha256': 'ab' * 32, 'block': {'hash': 'genesis'},
            'consensus': {'nu7': {'initialNsmValueBalance': seed},
                          'activations': {'blossom': 1, 'nu7': 4},
                          'subsidy': {'slowStartInterval': 0, 'maxSubsidy': 60,
                                      'preBlossomHalvingInterval': 100,
                                      'postBlossomHalvingInterval': 100}}}
    entries = [dict(height=h, issued=h, parent='genesis' if h == 1 else str(h-1), tip=str(h),
                    receivedAt=1, sourceHex=f'{h:02x}', totalSubsidy=30 if h < 4 else 10,
                    fees=0, minerFees=0, claim=28 if h == 2 else 30 if h < 4 else 10, deferred=0,
                    loss=2 if h == 2 else 0) for h in range(1, 5)]
    return init, entries


class SeedHistoryTests(unittest.TestCase):
    def test_inclusive_genesis_is_not_literal_configured_issuance(self):
        path = Path(__file__).resolve().parents[1] / 'profiles/configured-regtest-nu7.json'
        consensus = json.loads(path.read_bytes())['consensus']
        sums = reference.genesis_sums(consensus, 279)
        self.assertEqual(sums['atZero'], 1_250_000_000)
        self.assertEqual(sums['positive'], 177_500_000_000)
        self.assertEqual(sums['normalized'], sums['positive'])
        self.assertEqual(sums['literal'], 178_750_000_000)
        self.assertEqual(reference.genesis_sums(consensus, 0)['normalized'], 0)
        consensus['subsidy']['slowStartInterval'] = 4
        positive = reference.genesis_sums(consensus, 5)
        self.assertEqual(positive['literal'], positive['normalized'])
        self.assertEqual(positive['atZero'], 0)

    def test_independent_fee_losses(self):
        self.assertEqual(reference.step_loss(100, 7, 100, 0), 7)
        self.assertEqual(reference.step_loss(100, 7, 107, 0), 0)
        self.assertEqual(reference.step_loss(100, 7, 87, 20), 0)
        self.assertEqual(reference.step_loss(100, 7, 112, -5), 0)
        claim = reference.claim_value({'outputs': [{'value': 100, 'scriptPubKey': '6a'}],
                                       'saplingBalance': 0, 'orchard': None})
        self.assertEqual(reference.step_loss(100, 0, claim, 0), 0)

    def test_checkpoint_boundaries(self):
        init, entries = _sample()
        before = reference.expected(init, entries, 3, 1)
        self.assertTrue(before['storedBound'] and not before['backed'] and before['logicalBound'])
        at = reference.expected(init, entries, 4, 2)
        self.assertTrue(at['backed'] and at['exact'] and at['credit'] == at['stored'] == 2)
        short = reference.expected(_sample(3)[0], entries, 3, 2)
        self.assertTrue(not short['backed'] and short['storedBound'] and not short['logicalBound'])
        self.assertFalse(reference.expected(init, entries, 4, 4)['backed'])

    def test_occurrence_association_refusals(self):
        init, entries = _sample()
        expected = reference.expected(init, entries, 4, 2)
        for mutate in (lambda x: x['entries'].pop(0),
                       lambda x: x['entries'].append(x['entries'][0]),
                       lambda x: x['entries'].reverse(),
                       lambda x: x['entries'][1].__setitem__('fees', 1),
                       lambda x: x['entries'][1].__setitem__('claim', 1),
                       lambda x: x['entries'][0].__setitem__('height', True),
                       lambda x: x.__setitem__('checkpointTip', 'foreign')):
            changed = deepcopy(expected)
            mutate(changed)
            with self.assertRaises(ValueError):
                reference.compare(changed, expected)
        reference.compare(deepcopy(expected), expected)

    def test_research_profile_identity(self):
        init, _ = _sample()
        init['receipt'] = {'job': {'profileSha256': init['profileSha256']}}
        frames = [{'job': {'profileSha256': init['profileSha256']}}]
        other, rebound = histories.research(init, frames, 3)
        self.assertNotEqual(other['profileId'], init['profileId'])
        self.assertNotEqual(other['profileSha256'], init['profileSha256'])
        self.assertEqual(other['receipt']['job']['profileSha256'], other['profileSha256'])
        self.assertEqual(rebound[0]['job']['profileSha256'], other['profileSha256'])
        self.assertEqual(init['consensus']['nu7']['initialNsmValueBalance'], 2)


if __name__ == '__main__':
    unittest.main()
