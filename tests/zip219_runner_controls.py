"""Reconsume the actual ZIP 219 transcripts, including negative evidence."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import zip219_qualification as gate


class Zip219Runner(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.output = cls.path.parent
        cls.report = json.loads(cls.path.read_bytes())
        cls.binding = gate.context()
        cls.ctx = gate.verify_build(cls.output, cls.report, cls.binding)
        cls.rows = cls.report['referenceCases']
        cls.by_id = {r['id']: r for r in cls.rows}

    def test_complete_evidence(self):
        gate.verify_dispatch(self.output, self.report)
        gate.verify_mutations(self.output, self.report, self.ctx)
        gate.preservation.verify(ROOT, self.output, self.report['preservation'])
        self.assertEqual(self.by_id['repeat-after-failures']['actual'], self.by_id['sign-positive']['actual'])
        self.assertEqual(self.by_id['bounded-pair']['actual']['amount']['balances'], ['1', '0'])
        self.assertEqual(self.by_id['batch-offsetting']['actual']['amount'], None)
        self.assertEqual(self.by_id['coinbase-zero-output']['actual']['transactions'][0]['decision'], 'coinbaseOutputs')
        self.assertEqual(self.by_id['mixed-input']['actual']['transactions'][0]['decision'], 'allowed')

    def test_case_omissions_and_replacements(self):
        for ident in ('sign-positive', 'mixed-input', 'coinbase-zero-output', 'batch-offsetting',
                      'v7-no-sapling', 'v7-output-no-delta', 'v7-unknown-sapling', 'v7-large-type',
                      'v7-coinbase-effecting', 'v7-coinbase-delta-only', 'v7-coinbase-unknown-variant',
                      'v7-coinbase-nonzero-delta', 'amount-overdraw', 'pre-nu8-original-interval',
                      'batch-late-negative', 'batch-late-coinbase', 'batch-late-v7-coinbase',
                      'batch-middle-unsupported', 'batch-middle-malformed', 'batch-late-inactive'):
            index = next(i for i, r in enumerate(self.rows) if r['id'] == ident)
            for change in ([], [self.by_id['sign-zero']]):
                bad = self.rows[:index] + change + self.rows[index+1:]
                with self.subTest(case=ident, replace=bool(change)), self.assertRaisesRegex(ValueError, 'inventory'):
                    gate.compare_rows(bad, [r['actual'] for r in bad])
        with self.assertRaisesRegex(ValueError, 'missing, or extra'):
            gate.compare_rows(self.rows, [r['actual'] for r in self.rows[:-1]])

    def test_repaired_source_substitutions(self):
        positives = [r['actual'] for r in self.rows]
        for control in self.report['controls']:
            i = next(i for i, r in enumerate(self.rows) if r['id'] == control['case'])
            with self.subTest(case=control['control']), self.assertRaisesRegex(ValueError, 'mismatch'):
                gate.compare_rows(self.rows, positives[:i] + [control['poison']] + positives[i+1:])
        # A forged boolean disguised as a JSON integer must not compare equal.
        changed = deepcopy(positives)
        changed[0]['active'] = 0
        with self.assertRaisesRegex(ValueError, 'mismatch'):
            gate.compare_rows(self.rows, changed)

    def test_guard_omissions(self):
        guards = self.report['preservation']
        for key in ('rawCases', 'nativeCases', 'shieldedGuards', 'bypass', 'commands', 'deposit'):
            items = guards[key]
            for altered in (items[:-1], [items[1], *items[1:]]):
                with self.subTest(key=key), self.assertRaises(ValueError):
                    gate.preservation.verify(ROOT, self.output, {**guards, key: altered})

    def test_mandatory_mutations(self):
        items = self.report['challenges']
        for altered in (items[:-1], [items[1], *items[1:]]):
            with self.assertRaisesRegex(ValueError, 'inventory'):
                gate.verify_mutations(self.output, {**self.report, 'challenges': altered}, self.ctx)
        i = next(i for i, r in enumerate(items) if r['fault'] == 'amount-head-only')
        witness = self.by_id['batch-late-negative']['actual']
        self.assertIsNone(witness['amount'])
        self.assertEqual(items[i]['response'], dict(witness, amount={'balances': ['99', '100']}))
        for replacement in ([], [items[i-1]]):
            bad = items[:i] + replacement + items[i+1:]
            with self.assertRaisesRegex(ValueError, 'inventory'):
                gate.verify_mutations(self.output, dict(self.report, challenges=bad), self.ctx)
        for response in (witness, dict(witness, amount={'balances': ['99']})):
            bad = items[:i] + [dict(items[i], response=response)] + items[i+1:]
            with self.assertRaisesRegex(ValueError, 'wrong-stage'):
                gate.verify_mutations(self.output, dict(self.report, challenges=bad), self.ctx)
        for field in ('execution', 'omission', 'sourceCountermodel', 'baselineElaboration'):
            bad = deepcopy(items)
            row = next(r for r in bad if r['fault'] == 'coupled-zero-output')
            row[field] = row['execution'] if field == 'omission' else row['omission']
            with self.subTest(field=field), self.assertRaises(ValueError):
                gate.verify_mutations(self.output, {**self.report, 'challenges': bad}, self.ctx)

    def test_ordinary_execution_binding(self):
        items = self.report['challenges']
        row = next(r for r in items if r['fault'] == 'sign-reversed')
        record = row['execution']
        invocation = record['invocation']
        other = next(r['execution'] for r in items if r['fault'] == 'sign-strict')

        def reject(change, reason):
            altered = [dict(r, execution=change) if r is row else r for r in items]
            with self.assertRaisesRegex(ValueError, 'zip219-sign-reversed: ' + reason):
                gate.verify_mutations(self.output, dict(self.report, challenges=altered), self.ctx)

        reject(None, 'missing compilation evidence')
        reject({k: v for k, v in record.items() if k != 'invocation'}, 'missing invocation')
        reject(dict(record, invocation=other['invocation']), 'failed or foreign compilation')
        reject(other, 'substituted cases')
        stale = dict(invocation, experimentSha256=other['invocation']['experimentSha256'])
        reject(dict(record, invocation=stale), 'stale invocation')
        reject(dict(record, caseIds=record['caseIds'][::-1]), 'substituted cases')
        duplicate = [dict(r, invocation=invocation) if r is row else r for r in items]
        with self.assertRaisesRegex(ValueError, 'zip219-sign-reversed: duplicate execution'):
            gate.verify_mutations(self.output, dict(self.report, challenges=duplicate), self.ctx)
        reject(dict(record, unit=other['unit']), 'mutant source identity mismatch')
        for field, value in [('command', ['lean']), ('cwd', '/foreign'), ('exitCode', 1),
                             ('exitCode', False), ('timedOut', True), ('timeoutSeconds', 1)]:
            with self.subTest(field=field, value=value):
                reject(dict(record, invocation={**invocation, field: value}), 'failed or foreign compilation')
        for stream in ('stdin', 'stdout', 'stderr'):
            with self.subTest(stream=stream):
                bad = dict(invocation[stream], sha256='0'*64)
                reject(dict(record, invocation={**invocation, stream: bad}), 'changed ' + stream + ' identity')

    def test_wrong_proof_or_probe(self):
        for key, value in (('stages', self.report['stages'][:-1]), ('audit', self.report['dispatch']['stdout']),
                           ('buildOutputs', {**self.report['buildOutputs'], gate.PROBE: self.report['audit']})):
            with self.subTest(key=key), self.assertRaises(ValueError):
                gate.verify_build(self.output, {**self.report, key: value}, self.binding)
        wrong = deepcopy(self.ctx.audit)
        wrong['probeKernel']['kernelDependencies'].remove(gate.audit.OWNER + '.decidePolicy')
        with self.assertRaisesRegex(ValueError, 'skips deployed'):
            gate.audit.validate(wrong, self.binding)


if __name__ == '__main__':
    Zip219Runner.path = Path(sys.argv.pop(1)).resolve(strict=True)
    unittest.main()
