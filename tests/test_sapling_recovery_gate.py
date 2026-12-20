"""Consumer-visible controls against the same cold reader as the actual gate."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import sapling_recovery_capsule as capsule
import sapling_recovery_qualification as gate
import sapling_recovery_sessions as sessions
from observations import identity


def receipt():
    vector = json.loads((ROOT / 'fixtures/golden/sapling-recovery-nu7-h412.json').read_text())
    return {'job': {'kind': 10, 'txIndex': 0, 'parentHash': '01' * 32, 'profileSha256': '02' * 32},
            'saplingRecovery': [vector['trace']],
            'recoveredOutputs': [vector['record']]}


class SaplingGateTests(unittest.TestCase):
    def test_evidence_substitution(self):
        cases = [dict(family='sapling-recovery-late-check', id='commit', executions=1, status='passed')]
        families = {cases[0]['family']: 1}
        for changes in (dict(id='esk'), dict(status='failed'), dict(executions=True), dict(executions=0)):
            with self.assertRaises(ValueError):
                gate.check_rows([dict(cases[0], **changes)], families, (families, cases))
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / 'provider'
            path.write_bytes(b'current')
            bound = identity(path)
            path.write_bytes(b'foreign')
            with self.assertRaisesRegex(ValueError, 'changed recovery dependency'):
                gate._identity(bound)
        refused = dict(request=dict(id='commit'), status='ok', kind='provider', code='sapling-recovery',
                       retained=True, detail=None)
        with self.assertRaisesRegex(ValueError, 'commit refusal'):
            sessions._verdict(refused, 'commitmentMismatch', {})

    def test_missing_source_response_and_private_artifacts(self):
        names = {'source/requirements/current-contract.json', 'runtime/branch/output.jsonl',
                 'runtime/baseline/artifacts/lean/.lake/build/lib/lean/Tests/SaplingRecovery.olean.private'}
        for name in names:
            with self.assertRaises(ValueError) as error:
                capsule._members(names, names - {name} | {'unrelated'})
            self.assertEqual(str(error.exception), 'missing recovery artifact: ' + name)
        expected = [dict(id=name, family='branch', status='passed', executions=1)
                    for name in ('suffix-wrong-ovk', 'suffix-healthy-retry')]
        for last in ('suffix-wrong-ovk', 'foreign-retry'):
            with self.assertRaisesRegex(ValueError, r'recovery case inventory\[1\]\.id: JSON value differs'):
                gate.check_rows([expected[0], dict(expected[1], id=last)], {'branch': 2}, ({'branch': 2}, expected))

    def test_trace_association(self):
        original = receipt()
        second = deepcopy(original['saplingRecovery'][0])
        second['outputIndex'] = 1
        second['output'] = sessions._flip(second['output'])
        original['saplingRecovery'].append(second)
        poisons = {name: (rows, error) for name, rows, error in sessions.challenges([original])}
        self.assertEqual(poisons['missing-receipt'], ([], 'receipt-association'))
        (changed,), reason = poisons['copied-ordinal']
        self.assertEqual(reason, 'association')
        self.assertEqual(changed['saplingRecovery'][0], original['saplingRecovery'][0] | {'outputIndex': 1})
        (swapped,), reason = poisons['swapped-ordinals']
        self.assertEqual(reason, 'association')
        self.assertEqual([t['outputIndex'] for t in swapped['saplingRecovery']], [1, 0])
        self.assertEqual([t['output'] for t in swapped['saplingRecovery']],
                         [t['output'] for t in original['saplingRecovery']])
        for name, reason in [('esk', 'eskMismatch'), ('commit', 'commitmentMismatch'), ('epk', 'ephemeralKeyMismatch')]:
            (changed,), actual = poisons[name]
            self.assertEqual(actual, reason)
            a = original['saplingRecovery'][0]['calls']
            b = changed['saplingRecovery'][0]['calls']
            self.assertEqual([x['role'] for x, y in zip(a, b, strict=True) if x != y], [name])
            self.assertEqual([c['input'] for c in a], [c['input'] for c in b])

    def test_untruthful_primitive(self):
        original = receipt()
        false, = sessions.false_memo([original])
        self.assertEqual(original['recoveredOutputs'], false['recoveredOutputs'])
        fake = false['saplingRecovery'][0]
        self.assertEqual(fake['sdkPlaintext'], fake['calls'][5]['output'])
        from sapling_recovery_reference import recover_output
        t, _ = recover_output(bytes.fromhex(fake['output']), raw_sha256=fake['rawSha256'], branch_id=fake['branchId'],
                              format=fake['format'], output_index=0, start=fake['start'])
        self.assertEqual(t['sdkPlaintext'][:-2], fake['sdkPlaintext'][:-2])
        self.assertNotEqual(t['sdkPlaintext'], fake['sdkPlaintext'])

    def test_exact_transport_inventory(self):
        names = ['test_pinned_only_and_source_projection', 'test_mismatch_and_wrong_scope_are_not_repaired',
                 'test_fresh_trace_and_projection_are_authenticated']
        def check(cases, skipped=0):
            log = ''.join(f'{name} (__main__.TransportControls.{name}) ... ok\n' for name in cases)
            log += f'\nRan {len(cases)} tests in 0.001s\n\nOK' + (f' (skipped={skipped})' if skipped else '')
            row = dict(testsRun=len(cases), executions=len(cases), skipped=skipped, passedCases=sorted(cases))
            return gate._case_names('test_sapling_recovery_transport.py', log, row)

        self.assertEqual(check(names), names)
        for i in range(len(names)):
            rest = names[:i] + names[i+1:]
            for changed in (rest, rest + [rest[0]], rest + ['test_unrelated']):
                with self.assertRaisesRegex(ValueError, 'missing reference work'):
                    check(changed)
        with self.assertRaisesRegex(ValueError, 'missing reference work'):
            check(names, 1)

    def test_missing_work(self):
        with self.assertRaisesRegex(ValueError, 'missing or duplicated'):
            gate._rows({'groups': {'branch': ['healthy']}}, {'reference': ['source']}, ['skip-esk'], [])
        families = {'sapling-recovery-native-v6': 1}
        rows = [dict(family='sapling-recovery-native-v6', id='H425-multi-zero', executions=1, status='passed')]
        for missing in ([], rows + rows):
            with self.assertRaises(ValueError):
                gate.check_rows(missing, families, (families, rows))


if __name__ == '__main__':
    unittest.main()
