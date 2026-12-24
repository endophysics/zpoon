"""Receipt failures are missing evidence, not cryptographic or consensus failures."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import concrete_sha_qualification as gate
from qualification import MANDATORY_CASES, SHA_TESTS, run_process


class GateControls(unittest.TestCase):
    def setUp(self):
        self.tests = []
        for name in SHA_TESTS:
            label = Path(name).stem
            ids = [label + '.' + test for test in sorted(MANDATORY_CASES[name])]
            self.tests.append(dict(label=label, exitCode=0, skipped=0, passedTestIds=ids,
                                   executions=len(ids), testsRun=len(ids)))

    def test_missing_required_work(self):
        audit = dict(AUDIT=gate.CLAIMS, PATH=gate.PATHS, RUNTIME=gate.RUNTIME)
        observations = dict(rows=[1], lengths=[1], batch=[1])
        for missing in ('rows', 'lengths', 'batch'):
            with self.subTest(missing=missing), self.assertRaisesRegex(ValueError, 'omitted required work'):
                gate.fast_families(audit, dict(observations, **{missing: []}), {'requests': 14}, self.tests)
        with self.assertRaisesRegex(ValueError, 'omitted required work'):
            gate.fast_families(audit, observations, {'requests': 0}, self.tests)

    def test_zero_exit_is_not_execution(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            cases = []
            transcript, _, _ = run_process(root, root, 'empty', [sys.executable, '-c', 'pass'], cases)
            self.assertEqual(cases[0]['exitCode'], 0)
            with self.assertRaises(ValueError):
                gate.audit_inventory(transcript)
            with self.assertRaisesRegex(ValueError, 'membership'):
                gate.vectors.verify(root)
        case = self.tests[0]
        case.update(testsRun=0, executions=0, passedTestIds=[])
        with self.assertRaisesRegex(ValueError, 'required tests not run'):
            gate.check_tests(self.tests)

    def test_missing_family_and_same_count_substitution(self):
        self.assertGreater(gate.check_tests(self.tests), 0)
        for i, case in enumerate(self.tests):
            with self.subTest(family=case['label']), self.assertRaisesRegex(ValueError, 'missing SHA test family'):
                gate.check_tests(self.tests[:i] + self.tests[i+1:])
        self.tests[0]['passedTestIds'][0] = 'unrelated.positive'
        with self.assertRaisesRegex(ValueError, 'required tests not run'):
            gate.check_tests(self.tests)

    def test_missing_runtime_path_or_private_claim(self):
        report = ['CONCRETE_SHA_TIMING replay publish clock 9', 'CONCRETE_SHA_TIMING refusal publish clock 9']
        for kind, names in [('AUDIT', gate.CLAIMS), ('TYPE', gate.CLAIMS), ('PATH', gate.PATHS),
                            ('RUNTIME', gate.RUNTIME)]:
            report.extend(f'CONCRETE_SHA_{kind} {name} 1' for name in names)
        self.assertIn('Zcash.Primitives.Sha256.hash_eq_model', gate.audit_inventory('\n'.join(report))['AUDIT'])
        for prefix in ('TIMING', 'AUDIT', 'TYPE', 'PATH', 'RUNTIME'):
            index = next(i for i, row in enumerate(report) if row.startswith('CONCRETE_SHA_' + prefix + ' '))
            with self.subTest(missing=prefix), self.assertRaises(ValueError):
                gate.audit_inventory('\n'.join(report[:index] + report[index+1:]))


if __name__ == '__main__':
    unittest.main()
