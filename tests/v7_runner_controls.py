"""Poison genuine V7 stage records and replies before the gate credits the run."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
from observations import identity, source_closure
import v7_cases
import v7_handoff
import v7_mutations
import v7_mutation_audit as proof
import v7_qualification


class V7RunnerControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        report = json.loads(cls.evidence.read_bytes())
        cls.output = cls.evidence.parent
        cls.handoff = report['handoff']
        cls.current = v7_handoff.context(ROOT)
        cls.audit = json.loads((cls.output / v7_handoff.AUDIT).read_bytes())
        cls.context = proof.Context(cls.output, cls.current['toolchain']['command'], cls.audit)
        cls.probe = report['probe']
        cls.requests = report['requests']
        cls.checked = report['referenceCases']
        cls.inventory = report['mutationInventory']
        cls.planned = cls.inventory['planned']
        cls.executed = report['challenges']
        model = json.loads((ROOT / 'requirements/model.json').read_bytes())
        scenario, = [s for s in model['scenarios'] if s['id'] == 'scenario:experimental-v7-envelope']
        cls.required = scenario['v7_mutations']

    def verify(self, **changes):
        args = dict(handoff=self.handoff, current=self.current, audit=self.audit, probe=self.probe)
        v7_handoff.verify(ROOT, self.output, **{**args, **changes})

    def test_intact_handoff(self):
        self.verify()
        identities = v7_cases.validate_inventory(self.checked)
        self.assertEqual(self.requests, identity(self.output / 'v7-requests.jsonl'))
        with (self.output / 'v7-requests.jsonl').open() as stream:
            for row, line in zip(self.checked, stream, strict=True):
                self.assertEqual(row['request'], json.loads(line))
        with (self.output / 'v7-reference.stdout.log').open() as stream:
            responses = [json.loads(line) for line in stream]
        observed = v7_qualification.compare_rows(self.checked, responses, identities)
        self.assertEqual(observed, self.checked)
        self.assertEqual(self.inventory, v7_mutations.verify_outcomes(
            self.required, self.planned, self.executed, self.checked, context=self.context))

    def reject_selection(self, stage, selection):
        planned = selection if stage == 'planned' else self.planned
        executed = selection if stage == 'executed' else self.executed
        with self.assertRaisesRegex(ValueError, stage + ' mutation inventory mismatch'):
            v7_mutations.verify_outcomes(self.required, planned, executed, self.checked, context=self.context)

    def test_every_omission_and_singleton(self):
        for stage, rows in [('planned', self.planned), ('executed', self.executed)]:
            for required in self.required:
                name = required['fault']
                with self.subTest(stage=stage, omitted=name):
                    self.reject_selection(stage, [r for r in rows if r['fault'] != name])
            self.reject_selection(stage, [r for r in rows if r['fault'] == 'nonstrict'])

    def test_duplicate_and_substituted_faults(self):
        for stage, rows in [('planned', self.planned), ('executed', self.executed)]:
            self.reject_selection(stage, rows + rows[:1])
            self.reject_selection(stage, [rows[1], *rows[1:]])
            self.reject_selection(stage, [dict(rows[0], fault='unreviewed'), *rows[1:]])

    def test_wrong_witness_control_or_classification(self):
        for stage, rows in [('planned', self.planned), ('executed', self.executed)]:
            for field, value in [('witness', 'empty'), ('preserved', 'empty'), ('kind', 'timeout'),
                                 ('kind', 'invalid-mutant'), ('kind', 'proof-failure')]:
                with self.subTest(stage=stage, field=field, value=value):
                    self.reject_selection(stage, [{**rows[0], field: value}, *rows[1:]])

    def test_wrong_stage_and_missing_equivalences(self):
        for name, changes, reason in [
            ('ordinal-match', {'response': {'error': 'unsupported', 'position': '0'}}, 'wrong-stage'),
            ('outer-limit', {'controlResponse': {'error': 'truncated'}}, 'lost control'),
            ('coupled-zero', {'decoderEquivalencesElaborated': False}, 'equivalence elaboration'),
        ]:
            bad = [{**r, **changes} if r['fault'] == name else r for r in self.executed]
            with self.assertRaisesRegex(ValueError, reason):
                v7_mutations.verify_outcomes(self.required, self.planned, bad, self.checked, context=self.context)

    def test_local_proof_omission(self):
        replaced = [dict(row, elaboration=row['omission']) if row['fault'] == 'coupled-zero' else row
                    for row in self.executed]
        omitted = proof.Context(self.output / 'proof-omission', self.context.lake, self.audit)
        with self.assertRaisesRegex(ValueError, 'coupled-zero: missing or substituted local equivalences'):
            v7_mutations.verify_suite(self.required, self.planned, replaced, self.checked, omitted,
                                      v7_mutations.FAULTS, v7_mutations.sources(),
                                      lambda parts, fault: v7_mutations.assemble(parts, fault, prove=False),
                                      v7_mutations.intended, '')

    def test_local_proof_binding(self):
        row = next(r for r in self.executed if r['fault'] == 'coupled-zero')
        record = row['elaboration']
        for altered, reason in [
                (None, 'missing compilation evidence'),
                (dict(record, unit=dict(record['unit'], sha256='0'*64)), 'source identity'),
                (dict(record, audit=identity(self.output / 'baseline.audit.json')), 'substituted theorem audit'),
                (dict(record, invocation=dict(record['invocation'], exitCode=1)), 'failed or foreign compilation'),
                (dict(record, invocation=dict(record['invocation'], stdout=row['omission']['invocation']['stdout'])),
                 'changed stdout identity')]:
            bad = [dict(r, elaboration=altered) if r is row else r for r in self.executed]
            with self.assertRaisesRegex(ValueError, reason):
                v7_mutations.verify_outcomes(self.required, self.planned, bad, self.checked, context=self.context)

    def test_missing_or_unrelated_audit(self):
        bad = dict(self.current, sourceSha256='0' * 64)
        for audit in ({}, dict(self.audit, binding=bad)):
            with self.assertRaisesRegex(ValueError, 'audit belongs to another'):
                self.verify(audit=audit)
        with self.assertRaisesRegex(ValueError, 'missing or failed elaborated audit'):
            self.verify(audit=dict(self.audit, declarations={}, principalTheorems=[]))

    def test_missing_build_or_downstream(self):
        stages = self.handoff['stages']
        for i, stage in enumerate(stages):
            with self.subTest(omitted=stage['label']):
                with self.assertRaisesRegex(ValueError, 'missing or unexpected qualification stage'):
                    self.verify(handoff=dict(self.handoff, stages=stages[:i] + stages[i+1:]))
                failed = [dict(s, exitCode=1) if s == stage else s for s in stages]
                with self.assertRaisesRegex(ValueError, 'wrong or failed invocation'):
                    self.verify(handoff=dict(self.handoff, stages=failed))
        wrong = [dict(s, command=s['command'][:-1]) if s['label'] == 'v7-downstream' else s for s in stages]
        with self.assertRaisesRegex(ValueError, 'v7-downstream: wrong or failed invocation'):
            self.verify(handoff=dict(self.handoff, stages=wrong))

    def test_changed_probe(self):
        with self.assertRaisesRegex(ValueError, 'probe does not match build record'):
            self.verify(probe=dict(self.probe, sha256='0' * 64))
        stages = self.handoff['stages']
        without_probe = {k: v for k, v in stages[0].items() if k != 'probe'}
        with self.assertRaisesRegex(ValueError, 'probe does not match build record'):
            self.verify(handoff=dict(self.handoff, stages=[without_probe, *stages[1:]]))

    def test_changed_shared_dependency_or_contract(self):
        # Exercise the same source closure on a small tree; only shared code changes.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'vendor/zebra').mkdir(parents=True)
            for file in ('Cargo.toml', 'Cargo.lock', 'toolchains.lock.toml', 'rust-toolchain.toml', '.cargo/config.toml'):
                (root / file).parent.mkdir(exist_ok=True)
                (root / file).symlink_to(ROOT / file)
            field = root / 'lean/Zcash/Encoding/Fields/Spec.lean'
            field.parent.mkdir(parents=True)
            field.write_bytes((ROOT / field.relative_to(root)).read_bytes())
            before = source_closure(root)
            with field.open('ab') as stream:
                stream.write(b'\n')
            after = source_closure(root)
            self.assertNotEqual(before, after)
        for key, value in [('sourceSha256', after), ('contract', dict(self.current['contract'], sha256='0' * 64))]:
            with self.assertRaisesRegex(ValueError, 'source closure or contract changed'):
                self.verify(current={**self.current, key: value})

    def test_inconsistent_tool_selections(self):
        tools = self.current['toolchain']
        for key in ('lake', 'lean'):
            drift = {**tools, key: dict(tools[key], sha256='0' * 64)}
            with self.assertRaisesRegex(ValueError, 'actual toolchain changed'):
                self.verify(current=dict(self.current, toolchain=drift))


if __name__ == '__main__':
    V7RunnerControls.evidence = Path(sys.argv.pop(1)).resolve(strict=True)
    unittest.main()
