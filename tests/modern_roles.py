"""Pure matrix controls; cryptographic observations come only from the opt-in process."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import modern_conformance as mc
from modern_mutations import assess
import modern_shielded as shielded


class RequiredSites(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = [(dict(op='shielded', id='shielded/' + name, input=request), answer)
                    for name, request, answer in shielded.cases(ROOT)]
        cls.ids = {r['id'].removeprefix('shielded/'): i for i, (r, _) in enumerate(cls.rows)}
        shielded.validate(cls.rows)

    def test_missing_and_replaced_sites(self):
        for name in ['sapling-spendProof-1', 'sapling-outputProof-1', 'orchard-aggregate-1',
                     'ironwood-aggregate-1', 'sapling-binding', 'orchard-binding', 'ironwood-binding']:
            with self.subTest(name=name):
                i = self.ids[name]
                with self.assertRaisesRegex(ValueError, 'missing, replaced'):
                    shielded.validate(self.rows[:i] + self.rows[i+1:])
                replaced = self.rows.copy()
                replaced[i] = replaced[i-1]
                with self.assertRaisesRegex(ValueError, 'missing, replaced'):
                    shielded.validate(replaced)

    def test_reached_verification(self):
        rows = self.rows.copy()
        index = self.ids['ironwood-aggregate-1']
        rows[index] = rows[index][0], dict(status='refused', stage='codec')
        with self.assertRaisesRegex(ValueError, 'did not reach'):
            shielded.validate(rows)
        with self.assertRaisesRegex(ValueError, 'positive or recovery'):
            shielded.validate([(r, dict(status='unsupported', stage='revision')) for r, _ in rows])
        for roles in [('spendProof', 'outputProof', 'aggregateProof'), ('binding',)]:
            rows = deepcopy(self.rows)
            for _, response in rows:
                for call in response.get('calls', []):
                    if call['role'] in roles:
                        call['accepted'] = True
            with self.assertRaisesRegex(ValueError, 'isolated failing role'):
                shielded.validate(rows)

    def test_mutation_isolation(self):
        # Exercise the adjudicator only. A proof fault must not hide a second
        # fault in the Sapling binding check, even on the same input bundle.
        altered = deepcopy(list(mc.replies(self.rows)))
        for row in altered:
            for call in row['result'].get('calls', []):
                if call['role'].endswith('Proof'):
                    call['accepted'] = True
        effect = assess('proof', self.rows, altered)
        self.assertEqual({d[2] for d in effect['differences']}, {'spendProof', 'outputProof', 'aggregateProof'})
        altered[self.ids['sapling-binding']]['result']['calls'][-1]['accepted'] = True
        with self.assertRaisesRegex(ValueError, 'exact mutation delta at shielded/sapling-binding'):
            assess('proof', self.rows, altered)

    def test_continuation_and_later_site(self):
        rows = deepcopy(self.rows)
        rows[self.ids['orchard-continuation']][1]['calls'][-1]['accepted'] = False
        with self.assertRaisesRegex(ValueError, 'recovery'):
            shielded.validate(rows)
        for first, later in [('sapling-spendProof-0', 'sapling-spendProof-1'),
                             ('orchard-aggregate-0', 'orchard-aggregate-1'),
                             ('ironwood-changed-message', 'ironwood-later-message')]:
            # Keep name, pool and total number of false receipts; replay an earlier site.
            rows = self.rows.copy()
            request, result = rows[self.ids[first]]
            rows[self.ids[later]] = dict(request, id='shielded/' + later), result
            with self.assertRaisesRegex(ValueError, 'isolated failing role'):
                shielded.validate(rows)


if __name__ == '__main__':
    unittest.main()
