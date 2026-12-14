"""Challenge the acquired transparent observations, mutation witnesses and build association."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
from observations import identity
import v7_handoff as handoff
import v7_mutation_audit as proof
import v7_transparent_qualification as gate


class TransparentRunner(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(cls.path.read_bytes())
        cls.audit = json.loads((cls.prior / handoff.AUDIT).read_bytes())
        cls.stages = json.loads((cls.prior / 'v7-evidence.json').read_bytes())['handoff']
        cls.context = proof.Context(cls.path.parent, cls.stages['context']['toolchain']['command'], cls.audit)
        cls.rows = gate.corpus.cases()
        cls.responses = [json.loads(line) for line in (cls.path.parent / 'transparent-reference.stdout.log').read_text().splitlines()]
        cls.checked = gate.compare_rows(cls.rows, cls.responses)

    def bind(self, report):
        gate.binding(report, self.audit['binding'], self.stages['contractDigest'], identity(self.prior / 'receipt.json'),
                     identity(ROOT / handoff.TRANSPARENT, executable=True))

    def test_acquired_evidence(self):
        self.bind(self.report)
        self.assertTrue(gate.oracle.compare(self.checked, self.report['referenceCases']))
        self.assertEqual(self.report['guards'], gate.GUARDS)
        self.assertEqual(self.report['controls'], gate.controls(self.rows, self.checked))
        gate.verify_challenges(self.report, self.checked, self.context)

    def test_inventory_substitution(self):
        for i, row in enumerate(self.rows):
            with self.subTest(case=row['id']):
                replacement = self.rows.copy()
                replacement[i] = self.rows[i-1]
                with self.assertRaisesRegex(ValueError, 'inventory mismatch'):
                    gate.compare_rows(replacement, self.responses)
        for family in {r['family'] for r in self.rows}:
            with self.subTest(family=family), self.assertRaisesRegex(ValueError, 'inventory mismatch'):
                gate.compare_rows([r for r in self.rows if r['family'] != family], self.responses)

    def test_wrong_owner_or_status(self):
        indices = {r['id']: i for i, r in enumerate(self.rows)}
        for name, donor in [('opaque', 'absent'), ('mixed', 'mixed-other'), ('auth-distinct', 'auth-reordered'),
                            ('missing-auth', 'legacy-in'), ('four-list-items-short', 'four-list-items-exact')]:
            bad = self.responses.copy()
            bad[indices[name]] = self.responses[indices[donor]]
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, name + ': transparent observation mismatch'):
                gate.compare_rows(self.rows, bad)
        bad = deepcopy(self.responses)
        bad[indices['mixed']]['transparent']['pqInputs'][0]['auth']['scriptSig'][2] = '000000'
        with self.assertRaisesRegex(ValueError, 'mixed: transparent observation mismatch'):
            gate.compare_rows(self.rows, bad)

    def test_source_probe_or_receipt_substitution(self):
        for name, key, reason in [('probe', 'sha256', 'foreign transparent probe'),
                                  ('context', 'sourceSha256', 'foreign transparent handoff'),
                                  ('shieldedReceipt', 'sha256', 'foreign transparent handoff')]:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, reason):
                self.bind({**self.report, name: {**self.report[name], key: '0' * 64}})
        with self.assertRaisesRegex(ValueError, 'wrong transparent provenance'):
            self.bind(dict(self.report, zip273='0' * 64))

    def test_mutation_coverage_and_stage(self):
        rows = self.report['challenges']
        for i, row in enumerate(rows):
            with self.subTest(fault=row['fault']):
                changed = rows.copy()
                changed[i] = rows[i-1]
                with self.assertRaisesRegex(ValueError, 'mutation order'):
                    gate.verify_challenges(dict(self.report, challenges=changed), self.checked, self.context)
                changed[i] = dict(row, response={'stage': 'envelope', 'error': 'unsupported'})
                with self.assertRaisesRegex(ValueError, 'wrong-stage'):
                    gate.verify_challenges(dict(self.report, challenges=changed), self.checked, self.context)
        bad = deepcopy(rows)
        bad[0]['execution']['invocation']['timedOut'] = True
        with self.assertRaisesRegex(ValueError, 'failed or foreign compilation'):
            gate.verify_challenges(dict(self.report, challenges=bad), self.checked, self.context)

    def test_source_and_coupled_challenges(self):
        source = self.report['sourceChallenge']
        for field in ('baseline', 'mutant'):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'source predicate evidence inventory'):
                gate.verify_challenges(dict(self.report, sourceChallenge={field: source[field]}), self.checked, self.context)
        with self.assertRaisesRegex(ValueError, 'source witness mismatch'):
            gate.verify_challenges(dict(self.report, sourceChallenge=dict(source, mutant=source['baseline'])),
                                   self.checked, self.context)
        bad = deepcopy(self.report['challenges'])
        row = next(r for r in bad if r['fault'] == gate.mutations.COUPLED)
        row['execution']['audit'] = row['omission']['audit']
        with self.assertRaisesRegex(ValueError, 'substituted theorem audit'):
            gate.verify_challenges(dict(self.report, challenges=bad), self.checked, self.context)
        row['execution'] = row['omission']
        with self.assertRaisesRegex(ValueError, 'source identity mismatch'):
            gate.verify_challenges(dict(self.report, challenges=bad), self.checked, self.context)


if __name__ == '__main__':
    TransparentRunner.path = Path(sys.argv.pop(1))
    TransparentRunner.prior = Path(sys.argv.pop(1))
    unittest.main()
