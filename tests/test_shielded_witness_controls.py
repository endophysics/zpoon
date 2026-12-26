"""Bounded witness controls using a frozen sample of real Lean observations."""
from itertools import islice
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import shielded_witness_controls as controls


# Verbatim rows 1–4, 1498, 1515, 1957, 30806–30807 of the reviewed
# bounded.jsonl (SHA-256 a4d4251984862fb8c4724c4c08d434090fb17f4a26220cafd583c3aa024bd02d).
# Keep a small sample rather than shipping the whole campaign in a unit test.
PREFIX = '''[0, 0, 0, 0, 1, 0, 0, 2, 2]
[0, 0, 0, 1, 1, 0, 0, 2, 2]
[0, 0, 1, 0, 2, 0, 1, 2, 2, 0, 2, 2, 2]
[0, 0, 1, 1, 2, 0, 1, 2, 2]
'''
SAMPLE = PREFIX + '''[1, 0, 0, 0, 0, 0, 1, 1]
[1, 0, 0, 0, 0, 1, 1, 0]
[1, 1, 1, 0, 0, 1, 1, 2, 0, 1, 0, 1, 0, 0, 1, 2]
[2, 0, 0, 0, 0, 53930]
[2, 0, 1, 0, 3, 18736, 0, 2, 18736, 7, 35236, 27577, 50604, 53435, 33196, 14615, 55253, 48900, 36022, 40583, 44471, 40304, 64192, 19171, 48177, 36413, 34244, 15641, 12585, 51535, 56435, 54479, 33573, 41670, 19782, 9530, 44317, 20582, 47705, 44121, 29881, 0, 1, 0, 0, 1, 2, 18736]
'''

# Lossless spelling of the retained merges.log's consecutive level sweeps
# (SHA-256 4c0060df9a7f19d67d0857d5e69bf1fd2c4b15fb58d14a47004d001d87ef62ea).
SWEEP = ''.join(f'merge:{level}\n' for level in range(32))
TRACE = ('track-3\n' + 4 * SWEEP + 'append-3\n' + 3 * SWEEP +
         'lookup\ninterval\nrebuild-6\n' + 7 * SWEEP + 'equation\n' + SWEEP + 'done\n')


class ShieldedWitnessControls(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.evidence = self.root / 'evidence'
        self.evidence.mkdir()
        self.observations = self.evidence / 'bounded.jsonl'
        self.trace = self.evidence / 'merges.log'

    def lake(self, stdout, status):
        (self.root / 'lean').mkdir()
        path = self.root / 'lake'
        path.write_text(
            '#!/bin/sh\n'
            'if [ "$1" = build ]; then exit 0; fi\n'
            f'printf %s {shlex.quote(stdout)}\n'
            f'printf %s {shlex.quote(TRACE)} >&2\n'
            f'exit {status}\n', encoding='ascii')
        path.chmod(0o700)
        return path

    def verify_sample(self):
        self.observations.write_text(SAMPLE, encoding='ascii')
        # The production entry point never projects: it requires the complete
        # oracle stream, including its final row.
        numbers = {1, 2, 3, 4, 1498, 1515, 1957, 30806, 30807}
        want = (row for i, row in enumerate(islice(controls.expected(), max(numbers)), 1) if i in numbers)
        return controls._verify(self.observations, self.trace, want)

    def test_correct_driver_evidence(self):
        self.trace.write_text(TRACE, encoding='ascii')
        self.assertEqual(self.verify_sample(), {
            'smallProbes': 4, 'shapes': 2, 'appendSplits': 3, 'absent': 1,
            'invalid': 1, 'present': 1, 'depth32Boundaries': 1, 'depth32Paths': 1,
            'measuredCompressions': {
                'track-3': 128, 'append-3': 96, 'lookup': 0, 'interval': 0, 'rebuild-6': 224, 'equation': 32,
            },
        })

    def test_missing_observations(self):
        self.trace.write_text(TRACE, encoding='ascii')
        with self.assertRaises(FileNotFoundError) as error:
            controls.verify(self.observations, self.trace)
        self.assertEqual(error.exception.filename, str(self.observations))

    def test_empty_observations(self):
        lake = self.lake('', 0)
        with patch.dict('os.environ', {'PATH': str(lake.parent)}):
            with self.assertRaisesRegex(ValueError, 'bounded campaign length at 1$'):
                controls.run(self.root, self.evidence, lake=lake.name)
        self.assertEqual(self.trace.read_text(encoding='ascii'), TRACE)

    def test_truncated_observations(self):
        self.observations.write_text(PREFIX, encoding='ascii')
        self.trace.write_text(TRACE, encoding='ascii')
        with self.assertRaisesRegex(ValueError, 'bounded campaign length at 5$'):
            controls.verify(self.observations, self.trace)

    def test_substituted_observation(self):
        rows = PREFIX.splitlines(keepends=True)
        rows[0] = rows[1]  # Valid row from the same driver, wrong case.
        self.observations.write_text(''.join(rows), encoding='ascii')
        with self.assertRaisesRegex(ValueError, 'bounded observation 1:'):
            controls.verify(self.observations, self.trace)

    def test_wrong_observation(self):
        rows = PREFIX.splitlines()
        row = json.loads(rows[2])
        for field, value in ((-1, 3), (-1, 2.0), (6, True)):
            with self.subTest(field=field, value=value):
                wrong = row.copy()
                wrong[field] = value
                rows[2] = json.dumps(wrong)
                self.observations.write_text('\n'.join(rows) + '\n', encoding='ascii')
                with self.assertRaisesRegex(ValueError, 'bounded observation 3:'):
                    controls.verify(self.observations, self.trace)

    def test_missing_compression_trace(self):
        with self.assertRaises(FileNotFoundError) as error:
            self.verify_sample()
        self.assertEqual(error.exception.filename, str(self.trace))

    def test_corrupt_compression_trace(self):
        # Keep the total and all markers, but assign one call to the wrong level.
        self.trace.write_text(TRACE.replace('merge:0\n', 'merge:1\n', 1), encoding='ascii')
        with self.assertRaisesRegex(ValueError, 'merge trace: track-3$'):
            self.verify_sample()

    def test_incomplete_compression_trace(self):
        for bad, message in (('', 'missing operation marker: track-3'),
                             (TRACE.removesuffix('done\n'), 'incomplete or trailing merge trace'),
                             (TRACE + 'merge:0\n', 'incomplete or trailing merge trace')):
            with self.subTest(length=len(bad)):
                self.trace.write_text(bad, encoding='ascii')
                with self.assertRaisesRegex(ValueError, message):
                    self.verify_sample()

    def test_failed_driver_cannot_pass(self):
        lake = self.lake(PREFIX, 17)
        with self.assertRaises(subprocess.CalledProcessError) as error:
            controls.run(self.root, self.evidence, lake=lake)
        self.assertEqual(error.exception.returncode, 17)
        self.assertEqual(self.observations.read_text(encoding='ascii'), PREFIX)
        self.assertEqual(self.trace.read_text(encoding='ascii'), TRACE)


if __name__ == '__main__':
    unittest.main()
