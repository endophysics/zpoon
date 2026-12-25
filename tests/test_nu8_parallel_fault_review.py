"""Run the trusted detached CLI on the old selection and independently re-sealed faults.

Set NU8_PARALLEL_REVIEW_BUNDLE to the extracted original NU8 parallel bundle.
"""
from copy import deepcopy
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
from nu8_acceptance_campaign import wire
from nu8_acceptance_identity import info
from review_transport import digest, load

BUNDLE = os.environ.get('NU8_PARALLEL_REVIEW_BUNDLE')
ORIGINAL = '3061b4325fb34e2033b80096528583750955a1c99a607d4c1d0c659c66824c2d'


def _attempt(path):
    value = load(path)
    [attempt] = value['attempts']
    return value, attempt


def _only_owner(a):
    a['parallel'] = {key: a['parallel'][key] for key in ('session', 'generation', 'workers')}


def _no_collector(a):
    del a['parallel']


def _wrong_owner(a):
    a['parallel']['generation'] += 1


def _foreign_slot(a):
    next(r for r in a['parallel']['tasks'] if r['family'] == 'shielded')['occurrence'] -= 1


def _duplicate_task(a):
    tasks = a['parallel']['tasks']
    tasks[1] = deepcopy(tasks[0])


def _omit_retired(a):
    tasks = a['parallel']['tasks']
    [retired] = [i for i, t in enumerate(tasks) if t['speculative']]
    del tasks[retired]


def _suppress_work(a):
    [row] = a['shielded']
    row['response']['calls'].clear()
    task = next(r for r in a['parallel']['tasks'] if r['family'] == 'shielded')
    task['operations'] = 0
    task['responseBytes'] = task['retainedBytes'] = len(wire(row['response']))


def _hide_false(a):
    [row] = a['shielded']
    [bad] = [call for call in row['response']['calls'] if call['accepted'] is False]
    bad['accepted'] = True
    task = next(r for r in a['parallel']['tasks'] if r['family'] == 'shielded')
    task['responseBytes'] = task['retainedBytes'] = len(wire(row['response']))


def _suppress_trace(a):
    del a['shielded']


@unittest.skipUnless(BUNDLE, 'set the extracted NU8 parallel review bundle')
class Reader(unittest.TestCase):
    @staticmethod
    def _read(root, seal):
        return subprocess.run([sys.executable, '-B', str(ROOT / 'tools/nu8_parallel_review.py'), str(root),
                               '--manifest-sha256', seal], text=True, capture_output=True)

    def test_normal_reader_and_resealed_semantics(self):
        original = Path(BUNDLE).resolve()
        baseline = self._read(original, ORIGINAL)
        self.assertEqual(baseline.returncode, 0, baseline.stderr)
        controls = [
            ('malformed', _only_owner, 'malformed: schedule fields'),
            ('healthy-malformed', _no_collector, 'healthy-malformed: missing collector'),
            ('bounded-timeout-failure', _no_collector, 'bounded-timeout-failure: missing collector'),
            ('malformed', _wrong_owner, 'malformed: dispatch owner'),
            ('malformed', _foreign_slot, 'malformed: task site, charge or wire counter'),
            ('malformed', _duplicate_task, 'malformed: misplaced/duplicate result'),
            ('bad-legacy-auth', _omit_retired, 'bad-legacy-auth: missing or extra wave member'),
            ('healthy-malformed', _suppress_work, 'parallel demand: shielded primitive cardinality'),
            ('false-receipt', _hide_false, 'false-receipt: missing false receipt'),
            ('malformed', _suppress_trace, 'malformed: shielded failure trace'),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            copied = Path(tmp) / 'bundle'
            shutil.copytree(original, copied)
            for name, mutate, reason in controls:
                with self.subTest(case=name, control=mutate.__name__):
                    member = f'evidence/transport/{name}.json'
                    manifest = load(original / 'manifest.json')
                    path = copied / member
                    value, attempt = _attempt(path)
                    mutate(attempt)
                    path.write_bytes(wire(value))
                    manifest['files'][member] = info(path)
                    selected = copied / 'manifest.json'
                    selected.write_bytes(wire(manifest))
                    try:
                        seal = digest(selected)
                        result = self._read(copied, seal)
                        self.assertNotEqual(result.returncode, 0, result.stdout)
                        self.assertIn('ValueError: ' + reason, result.stderr)
                        if __name__ == '__main__':
                            print(f'{seal} {name} {mutate.__name__}: {reason}', flush=True)
                    finally:
                        shutil.copyfile(original / member, path)


if __name__ == '__main__':
    unittest.main()
