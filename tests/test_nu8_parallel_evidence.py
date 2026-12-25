"""Read actual issued sessions, rebind stream seals, then require semantic refusal."""
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import nu8_parallel_batch as batch
import nu8_parallel_history as history
from nu8_acceptance_campaign import wire
from nu8_acceptance_identity import info
from review_transport import load


@unittest.skipUnless(os.environ.get('NU8_PARALLEL_HISTORY') and os.environ.get('NU8_PARALLEL_BATCH')
                     and os.environ.get('NU8_TRANSITION_INPUTS'), 'set the paired history, batch and input roots')
class Reader(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(os.environ['NU8_PARALLEL_HISTORY'])
        cls.inputs = Path(os.environ['NU8_TRANSITION_INPUTS'])
        cls.batch = Path(os.environ['NU8_PARALLEL_BATCH'])
        cls.lane = load(cls.root / 'workload.json')['lanes']['mixed']
        cls.ids = load(cls.root / 'identity.json')['realization']
        cls.cases = list(batch.trials(cls.root / 'older-native-serial'))
        cls.results = batch.check(cls.batch, cls.root, cls.cases)
        cls.serial = cls.root / 'mixed-native-serial'
        cls.parallel = cls.root / 'mixed-native-parallel-2'
        for path, width in ((cls.serial, None), (cls.parallel, 2)):
            history.acceptance.check(cls.inputs, cls.lane, cls.ids, 'native', path, workers=width)
        cls.good = history._pair(cls.lane, cls.serial, cls.parallel, 2)

    def test_isolation_and_reservation(self):
        for row in self.results['samples']:
            if row['mode'] == 'conditional' and row['origin'] == 'accepted-job':
                self.assertEqual((row['status'], row['individualChecks']), ('accepted', 0))
                self.assertTrue(row['conditionalRanges'])
            if row['origin'] == 'primitive-negative' and row['mode'] == 'conditional':
                if row['quota'] == 1:
                    self.assertEqual((row['status'], row['reason'], row['fallbackChecks']), ('operational', 'quota', 0))
                else:
                    self.assertEqual((row['status'], row['fallbackChecks']), ('rejected', row['width']))
            self.assertLessEqual(row['aggregateMembers'] + row['individualChecks'], row['maximumMemberVisits'])
        self.assertEqual(self.good[4]['attempts'][0]['schedule']['speculativeTasks'], 1)
        self.assertEqual(self.good[7]['state'], self.good[9]['state'])
        self.assertNotEqual(self.good[7]['generation'], self.good[9]['generation'])

    def test_rebound_batch_certificates(self):
        # Positive, invalid-first-position, then charged failure at width one.
        for name, pos, direction, error in [
                ('fabricated', 0, 'reply', 'individual evidence'),
                ('foreign', 0, 'reply', 'certificate ownership'),
                ('coupled', 0, 'both', 'original-derived batch job'),
                ('substitute', 0, 'request', 'original-derived batch job'),
                ('unissued', 0, 'reply', 'omitted chunk'),
                ('forge', 3, 'reply', 'conditional soundness event'),
                ('suppress', 3, 'reply', 'suppressed or unissued fallback'),
                ('reset', 4, 'reply', 'entropy debit')]:
            with self.subTest(control=name), tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp) / 'spend'
                shutil.copytree(self.batch, out)
                manifest = load(out / 'run.json')
                files = manifest['processes']['conditional']['files']
                for side, kind in (('request', 'requests'), ('reply', 'replies')):
                    if direction not in ('both', side):
                        continue
                    path = out / ('conditional.' + kind)
                    lines = path.read_bytes().splitlines(keepends=True)
                    value = json.loads(lines[pos])
                    request = value.get('request', value)
                    if name in ('foreign', 'coupled'):
                        request['group']['generation'] += 1
                    elif name == 'substitute':
                        value = json.loads(lines[3])
                    elif name == 'unissued':
                        value['chunks'].clear()
                    else:
                        chunk = value['chunks'][0]
                        if name == 'fabricated':
                            chunk['individual'] = [True, True]
                        elif name == 'forge':
                            chunk.update(aggregate=True, fallback=False, individual=[], individualNs=0)
                            value['status'] = 'accepted'
                        elif name == 'suppress':
                            chunk['fallback'] = False
                        elif name == 'reset':
                            value['chunks'][-1]['randomBytes'] = 0
                    lines[pos] = wire(value)
                    path.write_bytes(b''.join(lines))
                    files[kind] = info(path)
                (out / 'run.json').write_bytes(wire(manifest))
                with self.assertRaisesRegex(ValueError, error):
                    batch.check(out, self.root, self.cases)

    def test_private_events_cannot_disappear_or_move(self):
        for change, expected in [('omit', 'missing or extra wave member'), ('replace', 'speculative script or message'),
                                 ('reset', 'task site, charge or wire counter'), ('owner', 'dispatch owner'),
                                 ('precedence', 'value mismatch')]:
            with self.subTest(change=change), tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp)
                for src in self.parallel.glob('*.json'):
                    if src.name != '5.json':
                        (out / src.name).symlink_to(src.resolve())
                failed = load(self.parallel / '5.json')
                attempt = failed['attempts'][0]
                trace = attempt['parallel']
                jobs = trace['tasks']
                if change == 'omit':
                    del jobs[1]
                elif change == 'replace':
                    jobs[1]['extra']['message'] = attempt['transparent']['legacy'][0]['message']
                elif change == 'reset':
                    jobs[0]['operations'] = 0
                elif change == 'owner':
                    trace['generation'] -= 1
                else:
                    failed['reason'] = attempt['reason'] = 'pqScript'
                (out / '5.json').write_bytes(wire(failed))
                with self.assertRaisesRegex(ValueError, expected):
                    history._pair(self.lane, self.serial, out, 2)

    def test_common_mode_wrong_failure_and_changed_source(self):
        # Equal pairs can both be wrong. Check the original profile against a
        # fully re-sealed worker stream, independently of paired equality.
        with tempfile.TemporaryDirectory() as tmp:
            for i, folder in enumerate((self.serial, self.parallel)):
                out = Path(tmp) / str(i)
                shutil.copytree(folder, out)
                failed = load(out / '5.json')
                failed['reason'] = failed['attempts'][0]['reason'] = 'pqScript'
                (out / '5.json').write_bytes(wire(failed))
                with (out / 'stdout.jsonl').open('wb') as stream:
                    for j in range(len(self.lane['steps']) + 1):
                        stream.write((out / f'{j}.json').read_bytes())
                result = load(out / 'result.json')
                result['stdout'] = info(out / 'stdout.jsonl')
                (out / 'result.json').write_bytes(wire(result))
                with self.assertRaisesRegex(ValueError, 'h601-bad-legacy-auth lifecycle'):
                    history.acceptance.check(self.inputs, self.lane, self.ids, 'native', out, workers=2 if i else None)
            self.assertEqual(history._pair(self.lane, Path(tmp)/'0', Path(tmp)/'1', 2)[4]['reason'], 'pqScript')
        source = deepcopy(self.lane)
        source['steps'][4]['frame'] = source['steps'][5]['frame']
        with self.assertRaisesRegex(ValueError, 'h601-bad-legacy-auth request'):
            history.acceptance.check(self.inputs, source, self.ids, 'native', self.parallel, workers=2)


if __name__ == '__main__':
    unittest.main()
