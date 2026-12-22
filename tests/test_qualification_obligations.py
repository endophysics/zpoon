from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import qualification


class QualificationObligations(unittest.TestCase):
    def test_assessment_uses_registered_gate(self):
        assessment = qualification.gate_assessment('mainnet-preflight-fixtures')
        self.assertEqual(assessment['roles'], ['harness/evidence reliability'])
        self.assertEqual(assessment['registeredFamilies'], ['mainnet-adapter-close-fixtures'])
        self.assertIn('tests/mainnet_canopy_preflight_regressions.py', assessment['registeredSources'])
        self.assertTrue(assessment['prerequisites'] and assessment['domain'] and assessment['observation'])
        self.assertTrue(set(qualification.CATALOG_TESTS) <= qualification.MANDATORY_CASES.keys())

    def test_unittest_identity_inventory(self):
        transcript = ('test_one (__main__.First) ... warning: diagnostic\nok\n'
                      'test_one (__main__.Second)\nA description ... ok\n')
        self.assertEqual(qualification.unittest_identities(transcript, 'sample', 2),
                         ['__main__.First.test_one', '__main__.Second.test_one'])

    def test_missing_or_duplicate_identity_refused(self):
        row = 'test_one (__main__.First) ... ok\n'
        for transcript in (row, row + row):
            with self.subTest(transcript=transcript), self.assertRaises(qualification.QualificationError):
                qualification.unittest_identities(transcript, 'sample', 2)

    def test_zero_work_and_skips_refused(self):
        for transcript in ('', 'Ran 0 tests in 0.000s\n\nOK\n',
                           'Ran 1 test in 0.000s\n\nOK (skipped=1)\n'):
            with self.subTest(transcript=transcript), self.assertRaises(qualification.QualificationError):
                qualification.parse_unittest_count(transcript, 'sample')

    def test_unittest_runner_records_real_work(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / 'tests').mkdir()
            output = root / 'output'
            output.mkdir()
            (root / 'tests' / 'sample.py').write_text(
                'import unittest\nclass Example(unittest.TestCase):\n'
                ' def test_expected(self): self.assertEqual(1, 1)\n'
                'if __name__ == "__main__": unittest.main()\n')
            with patch.dict(qualification.MANDATORY_CASES, {'sample.py': {'Example.test_expected'}}):
                families, cases, _ = qualification.run_unittest_controls(
                    root, output, gate='example', tests=('sample.py',), family='example')
            self.assertEqual(families, {'example': 1})
            self.assertEqual(cases[0]['passedTestIds'], ['sample.Example.test_expected'])
            self.assertGreaterEqual(cases[0]['wallSeconds'], 0)
            output2 = root / 'output2'
            output2.mkdir()
            with patch.dict(qualification.MANDATORY_CASES, {'sample.py': {'Example.test_missing'}}):
                with self.assertRaises(qualification.QualificationError):
                    qualification.run_unittest_controls(root, output2, gate='example',
                                                        tests=('sample.py',), family='example')

    def test_equal_count_class_substitution_refused_before_execution(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / 'tests').mkdir()
            output = root / 'output'
            output.mkdir()
            (root / 'tests' / 'sample.py').write_text(
                'import unittest\nclass Replacement(unittest.TestCase):\n'
                ' def test_expected(self): pass\n'
                'if __name__ == "__main__": unittest.main()\n')
            with patch.dict(qualification.MANDATORY_CASES, {'sample.py': {'Example.test_expected'}}):
                with self.assertRaisesRegex(qualification.QualificationError, 'absent from discovery'):
                    qualification.run_unittest_controls(root, output, gate='example',
                                                        tests=('sample.py',), family='example')
            self.assertFalse((output / 'sample.stdout.log').exists())


if __name__ == '__main__':
    unittest.main()
