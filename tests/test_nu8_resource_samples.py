import copy
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from nu8_resource_wire import line, validate_samples


class SampleControls(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.out = Path(self.tmp.name)
        self.rows = {name: {'request': {'case': name}, 'expected': {'ok': True}}
                     for name in ('a', 'b')}
        self.meta = {'files': {}, 'samples': []}
        for name, row in self.rows.items():
            for repetition in range(3):
                prefix = f'{name}-{repetition}'
                request, response = line(row['request']), line(row['expected'])
                for suffix, data in (('.in.jsonl', request * 2),
                                     ('.out.jsonl', response * 2), ('.stderr', b'')):
                    (self.out / (prefix + suffix)).write_bytes(data)
                    self.meta['files'][prefix + suffix] = 'sealed'
                self.meta['samples'].append(dict(case=name, repetition=repetition, prefix=prefix,
                    coldNs=10, warmNs=5, shutdownNs=0, childCpuSeconds=0.1,
                    childMaxRssCumulative=100, inputBytes=len(request), outputBytes=2 * len(response)))
        self.summary = validate_samples(self.out, self.rows, self.meta)

    def check_rejected(self, meta, reason):
        with self.assertRaisesRegex(ValueError, reason):
            validate_samples(self.out, self.rows, meta)

    def test_duplicate_identity(self):
        meta = copy.deepcopy(self.meta)
        meta['samples'][1] = copy.deepcopy(meta['samples'][0])
        self.check_rejected(meta, 'duplicate sample identity')

    def test_byte_units(self):
        for field in ('inputBytes', 'outputBytes'):
            meta = copy.deepcopy(self.meta)
            meta['samples'][0][field] = 0
            self.check_rejected(meta, field + ' mismatch')
        meta = copy.deepcopy(self.meta)
        meta['samples'][0]['inputBytes'] *= 2
        self.check_rejected(meta, 'inputBytes mismatch')

    def test_invalid_measurements(self):
        for field in ('coldNs', 'warmNs', 'shutdownNs', 'childCpuSeconds', 'childMaxRssCumulative'):
            for value in (-1, float('nan'), float('inf'), True):
                meta = copy.deepcopy(self.meta)
                meta['samples'][0][field] = value
                self.check_rejected(meta, 'invalid measurement')

    def test_missing_repetition(self):
        meta = copy.deepcopy(self.meta)
        meta['samples'].pop()
        self.check_rejected(meta, 'missing sample identity')

    def test_foreign_case_and_repetition(self):
        for field, value in (('case', 'foreign'), ('repetition', 3), ('repetition', True)):
            meta = copy.deepcopy(self.meta)
            meta['samples'][0][field] = value
            self.check_rejected(meta, 'foreign or invalid sample identity')

    def test_swapped_prefix(self):
        meta = copy.deepcopy(self.meta)
        meta['samples'][0]['prefix'], meta['samples'][1]['prefix'] = (
            meta['samples'][1]['prefix'], meta['samples'][0]['prefix'])
        self.check_rejected(meta, 'sample prefix mismatch')

    def test_stored_summary(self):
        meta = copy.deepcopy(self.meta)
        meta['summary'] = copy.deepcopy(self.summary)
        self.assertEqual(validate_samples(self.out, self.rows, meta), self.summary)
        meta['summary']['a']['coldNs']['median'] += 1
        self.check_rejected(meta, 'stored summary mismatch')

    def test_incomplete_or_unsealed_transcript(self):
        meta = copy.deepcopy(self.meta)
        del meta['files']['a-0.stderr']
        self.check_rejected(meta, 'unsealed sample transcript')
        (self.out / 'a-0.out.jsonl').write_bytes(line({'ok': True}))
        self.check_rejected(self.meta, 'transcript mismatch')


if __name__ == '__main__':
    unittest.main()
