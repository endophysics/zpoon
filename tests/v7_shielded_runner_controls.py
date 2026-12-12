"""Reconsume actual launches; reject count-preserving and wrong-stage substitutions."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
from observations import identity
import v7_handoff
import v7_mutation_audit as proof
import v7_mutations
import v7_shielded_cases as corpus
import v7_shielded_mutations as faults
import v7_shielded_qualification as gate


class ShieldedRunner(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.output = cls.path.parent
        cls.report = json.loads(cls.path.read_bytes())
        cls.audit = json.loads((cls.output / v7_handoff.AUDIT).read_bytes())
        cls.current = v7_handoff.context(ROOT)
        cls.context = proof.Context(cls.output, cls.current['toolchain']['command'], cls.audit)
        cls.handoff = cls.report['handoff']
        cls.envelope = json.loads((cls.output / 'v7-evidence.json').read_bytes())
        cls.rows = cls.report['referenceCases']
        cls.planned = cls.report['mutationInventory']['planned']
        cls.executed = cls.report['challenges']
        model = json.loads((ROOT / 'requirements/model.json').read_bytes())
        scenario, = [s for s in model['scenarios'] if s['id'] == 'scenario:experimental-v7-shielded']
        cls.required = scenario['v7_mutations']

    def verify(self, stages=None, audit=None):
        v7_handoff.verify(ROOT, self.output, stages or self.handoff, self.current,
                          self.audit if audit is None else audit, self.envelope['probe'])

    def test_original_evidence(self):
        self.verify()
        report = self.report
        self.assertEqual(report['envelopeEvidence'], identity(self.output / 'v7-evidence.json'))
        self.assertEqual(self.handoff, self.envelope['handoff'])
        self.assertEqual(report['probe'], self.handoff['stages'][0]['shieldedProbe'])
        self.assertEqual(report['dispatch']['command'], [report['probe']['path']])
        self.assertEqual(report['dispatch']['exitCode'], 0)
        request = self.output / 'shielded-requests.jsonl'
        self.assertEqual(report['dispatch']['stdin'], report['requests'])
        self.assertEqual(report['requests'], identity(request))
        rows = corpus.cases()
        with request.open() as stream:
            for row, line in zip(rows, stream, strict=True):
                self.assertEqual(row['request'], json.loads(line))
        response = self.output / 'shielded-reference.stdout.log'
        self.assertEqual(report['dispatch']['stdout'], identity(response))
        actual = [json.loads(line) for line in response.read_text().splitlines()]
        self.assertEqual(gate.compare_rows(rows, actual), self.rows)
        self.assertEqual(gate.inventory(self.rows), report['pools'])
        self.assertEqual(gate.controls(rows, self.rows), report['controls'])
        self.assertEqual(set(report['guards']), gate.GUARDS)
        self.assertEqual(report['mutationInventory'], faults.verify(
            self.required, self.planned, self.executed, self.rows, context=self.context))
        by_id = {row['id']: row['request'] for row in rows}
        for fault in self.executed:
            stem = 'shielded-' + fault['fault']
            sent = (self.output / (stem + '.jsonl')).read_text().splitlines()
            extras = ('ironwood-proof-27', 'ironwood-proof-28', 'orchard-proof-28-wrapped',
                      'ironwood-proof-28-wrapped') if fault['fault'] == faults.NARROW else ()
            self.assertEqual(list(map(json.loads, sent)),
                             [by_id[k] for k in (fault['preserved'], fault['witness'], *extras)])
            replies = (self.output / ('mutation-' + stem + '.stdout.log')).read_text().splitlines()
            self.assertEqual(list(map(json.loads, replies)), [fault['controlResponse'], fault['response'],
                                                              *(fault['companions'][k] for k in extras)])
        self.assertEqual(report['contextChallenge'], {'baseline': ['true', 'true', 'false'], 'wrap': ['true', 'false', 'true']})

    def test_missing_or_replaced_case(self):
        actual = [row['actual'] for row in self.rows]
        for rows in (self.rows[:-1], [self.rows[1], *self.rows[1:]],
                     [dict(self.rows[0], request=self.rows[1]['request']), *self.rows[1:]],
                     [r for r in self.rows if r['family'] != 'owner']):
            with self.assertRaisesRegex(ValueError, 'inventory mismatch'):
                gate.compare_rows(rows, actual)
        with self.assertRaisesRegex(ValueError, 'missing, or extra'):
            gate.compare_rows(self.rows, actual[:-1])
        with self.assertRaisesRegex(ValueError, 'observation mismatch'):
            gate.compare_rows(self.rows, [actual[1], *actual[1:]])

    def test_missing_or_replaced_mutation(self):
        for stage, items in [('planned', self.planned), ('executed', self.executed)]:
            for i, row in enumerate(items):
                for substitute in ([], [items[i-1]], [dict(row, kind='proof-failure')], [dict(row, witness='absent')]):
                    changed = items[:i] + substitute + items[i+1:]
                    with self.assertRaisesRegex(ValueError, stage + ' mutation inventory mismatch'):
                        faults.verify(self.required, changed if stage == 'planned' else self.planned,
                                      changed if stage == 'executed' else self.executed, self.rows, context=self.context)

    def test_stage_and_control_substitution(self):
        for fault, changes, reason in [
                ('foreign-count', {'response': {'error': 'trailingBytes', 'stage': 'effect', 'pool': '4'}}, 'wrong-stage'),
                ('ordinal', {'response': {'error': 'missingCounterpart', 'stage': 'pair', 'pool': '4'}}, 'wrong-stage'),
                ('foreign-auth', {'controlResponse': {}}, 'lost control'),
                (faults.COUPLED, {'decoderEquivalencesElaborated': False}, 'equivalence elaboration')]:
            altered = [{**r, **changes} if r['fault'] == fault else r for r in self.executed]
            with self.assertRaisesRegex(ValueError, reason):
                faults.verify(self.required, self.planned, altered, self.rows, context=self.context)

    def test_local_proof_omission(self):
        # Same planned/executed inventory, names, True flag and original replies.
        # Only the actual proof-less launch and its generated source are substituted.
        replaced = [dict(r, elaboration=r['omission']) if r['fault'] == faults.COUPLED else r
                    for r in self.executed]
        omitted = proof.Context(self.output / 'proof-omission', self.context.lake, self.audit)
        with self.assertRaisesRegex(ValueError, 'shielded-coupled-orchard-cross: missing or substituted local equivalences'):
            v7_mutations.verify_suite(self.required, self.planned, replaced, self.rows, omitted,
                                      faults.FAULTS, faults.sources(),
                                      lambda parts, fault: faults.assemble(parts, fault, prove=False),
                                      faults.intended, 'shielded-')

    def test_local_proof_binding(self):
        row = next(r for r in self.executed if r['fault'] == faults.COUPLED)
        record = row['elaboration']
        for altered, reason in [
                (None, 'missing compilation evidence'),
                (dict(record, unit=dict(record['unit'], sha256='0'*64)), 'source identity'),
                (dict(record, audit=identity(self.output / 'shielded-baseline.audit.json')), 'substituted theorem audit'),
                (dict(record, audit=identity(self.output / 'coupled-zero.audit.json')), 'substituted theorem audit'),
                (dict(record, audit=identity(self.output / 'shielded-coupled-proof-u16.audit.json')), 'substituted theorem audit'),
                (dict(record, invocation=dict(record['invocation'], command=['lean'])), 'failed or foreign compilation'),
                (dict(record, invocation=dict(record['invocation'], stdin=row['omission']['invocation']['stdin'])),
                 'changed stdin identity')]:
            bad = [dict(r, elaboration=altered) if r is row else r for r in self.executed]
            with self.assertRaisesRegex(ValueError, reason):
                faults.verify(self.required, self.planned, bad, self.rows, context=self.context)

        label = 'shielded-' + faults.COUPLED
        reports = json.loads((self.output / (label + '.audit.json')).read_bytes())['theorems']
        for i, theorem in enumerate(reports):
            with self.assertRaisesRegex(ValueError, 'missing or substituted local equivalences'):
                proof.check_declarations(label, reports[:i] + reports[i+1:], self.audit)
            for change, reason in [({'localKernelDependencies': []}, 'imported or missing'),
                                   ({'typeHash': '0'}, 'altered theorem statement'),
                                   ({'axioms': ['sorryAx']}, 'inadmissible theorem axioms')]:
                bad = [dict(r, **change) if r is theorem else r for r in reports]
                with self.assertRaisesRegex(ValueError, reason):
                    proof.check_declarations(label, bad, self.audit)

    def test_boundary_obligations(self):
        for i, row in enumerate(self.rows):
            if row['family'] not in {'action-count-boundary', 'output-count-boundary', 'proof-length-boundary',
                                     'proof-length-neighbor', 'proof-length-wrapped'}:
                continue
            with self.subTest(case=row['id']):
                # Preserve the ID, family and total; substitute another actual request.
                bad = dict(row, request=self.rows[i-1]['request'])
                with self.assertRaisesRegex(ValueError, 'inventory mismatch'):
                    corpus.validate_inventory([*self.rows[:i], bad, *self.rows[i+1:]])
                with self.assertRaisesRegex(ValueError, 'inventory mismatch'):
                    corpus.validate_inventory(self.rows[:i] + self.rows[i+1:])
        narrow = next(r for r in self.executed if r['fault'] == faults.NARROW)
        other = narrow['companions']
        for changed in ({}, dict(other, **{'ironwood-proof-28': narrow['response']}),
                        dict(other, **{'orchard-proof-28-wrapped': other['ironwood-proof-28-wrapped']})):
            bad = [dict(r, companions=changed) if r is narrow else r for r in self.executed]
            with self.assertRaisesRegex(ValueError, 'companion'):
                faults.verify(self.required, self.planned, bad, self.rows, context=self.context)

    def test_changed_probe_or_audit(self):
        for index, field, reason in [(0, 'shieldedProbe', 'shielded probe'), (1, 'shieldedExample', 'shielded example')]:
            stages = deepcopy(self.handoff)
            del stages['stages'][index][field]
            with self.assertRaisesRegex(ValueError, reason):
                self.verify(stages)
        with self.assertRaisesRegex(ValueError, 'missing or failed elaborated audit'):
            self.verify(audit=dict(self.audit, shieldedProbeKernel={}))

    def test_role_and_owner_repair(self):
        controls = {p['id'] for p in gate.controls(self.rows, self.rows)}
        for field in ('proof', 'anchor', 'signature', 'binding', 'scalar', 'ciphertext-tail'):
            self.assertTrue({'copy-' + field, 'swap-' + field} <= controls)
        self.assertTrue({'wrong-balance', 'wrong-proof', 'wrong-context', 'wrong-role', 'wrong-opaque',
                         'other-envelope-signer', 'wrong-endpoint', 'wrong-replay', 'substitute-request'} <= controls)
        self.assertTrue({'omit-' + r['family'] for r in self.rows} <= controls)


if __name__ == '__main__':
    ShieldedRunner.path = Path(sys.argv.pop(1)).resolve(strict=True)
    unittest.main()
