import json
from pathlib import Path
import unittest

import nu8_generated_shielded as shielded
import typed_coin_cases as coin
import v7_reference as wire


FIXTURE = Path(__file__).resolve().parents[1] / 'fixtures/nu8-acceptance/alt-spends.json'


class ShieldedRepairTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Use the repository's genuine original; no native tools, proving or mining.
        retained = json.loads(FIXTURE.read_bytes())['cases']['h603-v7']
        cls.original = bytes.fromhex(retained['rawHex'])
        cls.occurrence = shielded.observe(cls.original)['occurrences'][1]
        cls.tx = bytes.fromhex(cls.occurrence['rawHex'])
        cls.plans = shielded._plans(cls.tx)

    def test_binding_substitution_preserves_every_other_authorization_site_and_txid(self):
        donor = self.plans['orchard']['bundle']['actions'][0]['auth']['signature']
        mutant = shielded._swap_binding(self.tx, bytes.fromhex(donor))
        start, stop = self.occurrence['span']
        occurrence = shielded.observe(self.original[:start] + mutant + self.original[stop:])['occurrences'][1]
        self.assertEqual(occurrence['txid'], self.occurrence['txid'])
        self.assertNotEqual(occurrence['authorizationLeaf'], self.occurrence['authorizationLeaf'])
        expected = json.loads(json.dumps(self.plans))
        expected['orchard']['bundle']['binding']['signature'] = donor
        expected['orchard']['calls'][-1]['args']['signature'] = donor
        self.assertEqual(shielded._plans(mutant), expected)
        with self.assertRaisesRegex(ValueError, 'no-op'):
            shielded._swap_binding(self.tx, bytes.fromhex(shielded._binding(self.plans)))

    def test_simplifying_payment_requires_all_site_signatures_but_no_new_proof(self):
        budget = dict.fromkeys(('perMap','entries','payload','totalPayload','items'), '2000000')
        envelope = wire.observe({**coin._source(self.tx), 'budget':budget, 'op':'exact', 'queries':[]})['value']
        parts = {}
        for pool, typ in [('sapling','2'),('orchard','3')]:
            effect, = [payload for t,i,payload in envelope['effects'] if (t,i) == (typ,'0')]
            auth, = [payload for t,i,payload in envelope['auths'] if (t,i) == (typ,'0')]
            parts[pool] = {'effect':effect, 'auth':auth, 'balance':self.plans[pool]['bundle']['balance']}
        # Compare original-byte plans; neither payment is advertised as signed.
        total = sum(v['balance'] for v in parts.values()) - 11
        expanded = shielded.suffix.v7_transaction(
            shielded.legacy.EPOCH,
            legacy_outputs=[shielded.transparent.legacy(v,b'\x51') for v in (total - 1,1)], fee=11,
            effects=[(t,'0',p['effect']) for t,p in zip(('2','3'),parts.values())],
            auths=[(t,'0',p['auth']) for t,p in zip(('2','3'),parts.values())],
            deltas=[(t,'0',str(p['balance'])) for t,p in zip(('2','3'),parts.values())])
        new = shielded._plans(expanded)
        self.assertEqual(shielded._proofs(new), shielded._proofs(self.plans))
        before, after = shielded._sites(self.plans), shielded._sites(new)
        for pool in before:
            for old, fresh in zip(before[pool],after[pool],strict=True):
                self.assertEqual((old['role'],old['index'],old['args']['key']),
                                 (fresh['role'],fresh['index'],fresh['args']['key']))
                self.assertNotEqual(old['args']['message'], fresh['args']['message'])


if __name__ == '__main__':
    unittest.main()
