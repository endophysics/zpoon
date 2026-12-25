"""Re-seal the reviewed observations; run only the independently selected reader."""
import json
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
import nu8_parallel_precedence as probe
from nu8_parallel_schedule import EvidenceError
from review_transport import digest, load

PRIOR = os.environ.get('NU8_PARALLEL_REVIEW_BUNDLE')
CLOSURE = os.environ.get('NU8_PARALLEL_CLOSURE_BUNDLE')
SEAL = 'a6ceca5b49ddbfacc73dc607b9d4f0dea0c1bf0bc4c536f1373ee82dc013f8e5'
LANE = Path('evidence/precedence/parallel-2')


def _hide_cost(a):
    first = a['parallel']['tasks'][0]
    first.update(operations=0, retainedBytes=0)


def _overlap(a):
    schedule = a['parallel']
    start, end = schedule['startedNs'], schedule['finishedNs']
    for i, task in enumerate(schedule['tasks']):
        task.update(dispatchNs=start + 1 + i, startNs=start + 10, endNs=end - 10, joinNs=end - 5 + i)


def _omit_vms(a):
    a['transparent']['legacy'] = []
    a['old'] = []
    a['parallel']['tasks'] = [t for t in a['parallel']['tasks'] if t['family'] not in ('legacy', 'old')]


@unittest.skipUnless(PRIOR and CLOSURE, 'set NU8_PARALLEL_REVIEW_BUNDLE and NU8_PARALLEL_CLOSURE_BUNDLE')
class Closure(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(CLOSURE).resolve()
        cls.prior = Path(PRIOR).resolve()
        if digest(cls.root / 'manifest.json') != SEAL or digest(cls.prior / 'manifest.json') != probe.PRIOR:
            raise ValueError('not the selected review pair')

    def _read(self, root, seal):
        return subprocess.run([sys.executable, '-B', str(ROOT / 'tools/nu8_parallel_closure.py'), str(root),
                               '--prior', str(self.prior), '--manifest-sha256', seal],
                              capture_output=True, text=True, timeout=600)

    def test_complete_reader(self):
        baseline = self._read(self.root, SEAL)
        self.assertEqual(baseline.returncode, 0, baseline.stderr)
        self.assertEqual(json.loads(baseline.stdout), load(self.root / 'checked.json'))
        controls = [('hidden-vm-cost', 'native-vm-negative', _hide_cost, 'accounting'),
                    ('over-width', 'native-vm-negative', _overlap, 'lifecycle'),
                    ('omitted-healthy-vms', 'h601', _omit_vms, 'inventory')]
        member = LANE / 'stdout.jsonl'
        for name, target, mutate, stage in controls:
            with self.subTest(control=name), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp) / 'copy'
                shutil.copytree(self.root, root)
                stream = probe.read_lines(self.root / member)
                changed = 0
                with (root / member).open('wb') as out:
                    out.write(wire(next(stream)))
                    for step, value in zip(probe.steps(2), stream, strict=True):
                        if step.name == target:
                            attempt, = value['attempts']
                            mutate(attempt)
                            changed += 1
                        out.write(wire(value))
                self.assertEqual(changed, 1)
                manifest = load(self.root / 'manifest.json')
                manifest['files'][str(member)] = info(root / member)
                selected = root / 'manifest.json'
                selected.write_bytes(wire(manifest))
                seal = digest(selected)
                self.assertNotEqual(seal, SEAL)
                result = self._read(root, seal)
                self.assertEqual(result.returncode, 1, result.stdout)
                refusal = json.loads(result.stderr)
                self.assertEqual(refusal['stage'], stage, refusal)
                if __name__ == '__main__':
                    print(json.dumps(dict(control=name, manifest=seal, exit=result.returncode, **refusal)), flush=True)

    def test_vm_waves(self):
        _, _, _, vectors, _ = probe.prior(self.prior)
        folder = self.root / LANE
        stream = probe.read_lines(folder / 'stdout.jsonl')
        next(stream)  # initialization
        generation = next(stream)['generation']  # H600 installed, H601 about to be attempted
        stream.close()
        probe.check_vm(folder, vectors, generation)
        controls = [('suppressed-first', 'wave', 0, dict(operations=0), 'accounting'),
                    ('suppressed-retry', 'healthyWave', 2, dict(operations=0), 'accounting'),
                    ('unanswered-as-consumed', 'wave', 1, dict(operations=2), 'interruption'),
                    ('invented-diagnostic', 'wave', 1, dict(extra=[]), 'interruption'),
                    ('overlapping-waves', 'healthyWave', 2, None, 'lifecycle')]
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            shutil.copyfile(folder / 'vm-provider.json', out / 'vm-provider.json')
            for name, key, index, change, stage in controls:
                with self.subTest(control=name):
                    report = load(folder / 'vm.json')
                    rows = report[key]['tasks']
                    if change is None:
                        # Keep every task individually ordered and joins sorted.
                        rows[index].update(dispatchNs=rows[1]['startNs'], startNs=rows[1]['startNs'])
                    else:
                        rows[index].update(change)
                    (out / 'vm.json').write_bytes(wire(report))
                    with self.assertRaises(EvidenceError) as caught:
                        probe.check_vm(out, vectors, generation)
                    self.assertEqual(caught.exception.stage, stage)
                    if __name__ == '__main__':
                        print(json.dumps(dict(control=name, stage=stage, error=str(caught.exception))), flush=True)

    def test_pq_and_recovery_cannot_disappear_with_tasks(self):
        _, _, originals, _, _ = probe.prior(self.prior)
        folder = self.root / LANE
        replies = probe.read_lines(folder / 'stdout.jsonl')
        before = next(replies)
        for step, request, result in zip(probe.steps(2), probe.read_lines(folder / 'stdin.jsonl'), replies, strict=True):
            if step.original == 'h602':
                break
            before = result
        self.assertEqual(step.original, 'h602')
        a, = result['attempts']
        for family in ('pq', 'recovery'):
            with self.subTest(family=family):
                tasks = [r for r in a['parallel']['tasks'] if r['family'] != family]
                attempt = dict(a, parallel=dict(a['parallel'], tasks=tasks))
                if family == 'pq':
                    attempt['transparent'] = dict(a['transparent'], pq=[])
                else:
                    attempt['recovery'] = []
                with self.assertRaises(EvidenceError) as caught:
                    probe.validate_reply(step, before, request, dict(result, attempts=[attempt]), originals['h602'], 2, [])
                self.assertEqual(caught.exception.stage, 'inventory')


if __name__ == '__main__':
    unittest.main()
