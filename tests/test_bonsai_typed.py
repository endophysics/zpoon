import copy
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import bonsai_concrete_qualification as concrete
import bonsai_vm_qualification as vm
import v7_digest_json as strict


class TypedBonsai(unittest.TestCase):
    def worker(self, directory, body):
        path = Path(directory) / 'worker'
        path.write_text(f'#!{sys.executable}\nimport json, sys\n' + body)
        path.chmod(0o755)
        return path

    def record(self, accepted):
        return {'name': 'mock', 'request': {'key': '00'},
                'actual': {'accepted': accepted, 'roots': None},
                'native': {'accepted': accepted, 'request': {'binding': {}, 'operation': 'verify'}},
                'referenceHashCalls': {'short': 1, 'long': 0}, 'referenceStage': 'root',
                'referenceRoots': None, 'counters': [0, 1]}

    def test_live_boolean_responses(self):
        with tempfile.TemporaryDirectory() as d:
            worker = self.worker(d, 'q = json.loads(sys.stdin.readline())\nprint(json.dumps({"accepted": q["answer"], "roots": None}), flush=True)\n')
            for verdict in (True, False):
                actual, elapsed = concrete.exchange(worker, {'answer': verdict})
                expected = self.record(verdict)
                concrete.validate_record(dict(expected, actual=actual, seconds=elapsed, nativeSeconds=0), expected)
            for verdict in (0, 1):
                actual, elapsed = concrete.exchange(worker, {'answer': verdict})
                expected = self.record(bool(verdict))
                with self.assertRaisesRegex(ValueError, 'signature observation'):
                    concrete.validate_record(dict(expected, actual=actual, seconds=elapsed, nativeSeconds=0), expected)

    def test_record_nested_types_and_shape(self):
        expected = self.record(True)
        good = dict(copy.deepcopy(expected), seconds=0.1, nativeSeconds=0)
        concrete.validate_record(good, expected)
        for mutate in (lambda r: r['counters'].__setitem__(0, False),
                       lambda r: r['referenceHashCalls'].__setitem__('short', True),
                       lambda r: r['actual'].__setitem__('extra', 1),
                       lambda r: r.pop('native'), lambda r: r.__setitem__('seconds', True)):
            bad = copy.deepcopy(good); mutate(bad)
            error = 'signature record shape' if 'native' not in bad else (
                'invalid duration' if bad['seconds'] is True else 'signature observation')
            with self.assertRaisesRegex(ValueError, error):
                concrete.validate_record(bad, expected)

    def test_live_framing_and_duplicates(self):
        with tempfile.TemporaryDirectory() as d:
            for payload, reason in (('{"a":{"b":1,"b":2}}\\n', 'malformed JSON'),
                                    ('{"x":NaN}\\n', 'malformed JSON'),
                                    ('{"x":1}', 'unterminated'), ('{}\\n{}\\n', 'surplus stdout')):
                worker = self.worker(d, f'sys.stdin.readline()\nsys.stdout.write({payload!r}.replace("\\\\n", "\\n")); sys.stdout.flush()\n')
                with self.assertRaisesRegex(ValueError, reason):
                    concrete.exchange(worker, {})

    def test_vm_stream_exchange_and_extra_frame(self):
        with tempfile.TemporaryDirectory() as d:
            worker = self.worker(d, 'for line in sys.stdin:\n print(json.dumps(json.loads(line)), flush=True)\n')
            self.assertEqual(vm.run_session([str(worker)], [{'x': True}, {'x': False}], timeout=5), [{'x': True}, {'x': False}])
            worker = self.worker(d, 'for line in sys.stdin:\n print(line.strip(), flush=True)\nprint("{}", flush=True)\n')
            with self.assertRaisesRegex(ValueError, 'surplus stdout'):
                vm.run_session([str(worker)], [{'x': 1}], timeout=5)

    def test_retained_concrete_poison(self):
        with tempfile.TemporaryDirectory() as d:
            base = Path(d)
            root = base / 'evidence'
            vectors = root / 'upstream/vectors'
            vectors.mkdir(parents=True)
            fixture = base / 'fixtures/v7-pq/signatures.json'
            fixture.parent.mkdir(parents=True)
            fixture.write_text('{"cases": {}}')
            (root / 'signatures.json').write_bytes(fixture.read_bytes())
            (vectors / 'kat.json').write_text('{"cases": []}')
            expected = self.record(True)
            answer = hashlib.blake2s(b'', person=bytes(8)).hexdigest()
            report = {'fixtureSha256': hashlib.sha256(fixture.read_bytes()).hexdigest(),
                      'upstreamKatSha256': hashlib.sha256((vectors / 'kat.json').read_bytes()).hexdigest(),
                      'probeSha256': 'probe', 'nativeSha256': 'native',
                      'hashes': [{'domain': 's-tree', 'bytes': 0, 'expected': answer,
                                  'actual': {'output': answer}, 'seconds': 0}],
                      'signatures': [dict(copy.deepcopy(expected), seconds=0, nativeSeconds=0)],
                      'childrenPeakRssPlatformUnits': 1, 'rssMeaning': concrete.RSS_MEANING}
            ids = {'probe': {'sha256': 'probe'}, 'pq': {'sha256': 'native'}}
            def save(value):
                (root / 'differential.json').write_text(json.dumps(value))
            with patch.object(concrete, 'ROOT', base), \
                 patch.object(concrete, 'DOMAINS', {'s-tree': (hashlib.blake2s, bytes(8), 32)}), \
                 patch.object(concrete, 'LENGTHS', (0,)), \
                 patch.object(concrete, 'requests_for', return_value=[('mock', {}, True, {})]), \
                 patch.object(concrete, 'reference_record', return_value=expected):
                save(report); concrete.verify_retained(root, ids, legacy=True)
                for reason, mutate in (
                        ('signature observation', lambda r: r['signatures'][0]['actual'].__setitem__('accepted', 1)),
                        ('signature observation', lambda r: r['signatures'][0]['counters'].__setitem__(0, False)),
                        ('hash observation', lambda r: r['hashes'][0].__setitem__('bytes', False)),
                        ('RSS type', lambda r: r.__setitem__('childrenPeakRssPlatformUnits', True)),
                        ('signature observation', lambda r: r['signatures'][0].__setitem__('actual', [])),
                        ('non-finite', lambda r: r['signatures'][0].__setitem__('seconds', float('inf'))),
                        ('signature record shape', lambda r: r['signatures'][0].pop('actual'))):
                    bad = copy.deepcopy(report); mutate(bad); save(bad)
                    with self.assertRaisesRegex(ValueError, reason): concrete.verify_retained(root, ids, legacy=True)
                (root / 'differential.json').write_text('{"x":{"a":1,"a":2}}')
                with self.assertRaisesRegex(ValueError, 'duplicate'): concrete.verify_retained(root, ids, legacy=True)

    def test_retained_vm_poison(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            lock = hashlib.sha256((ROOT / 'crates/bonsai-native/Cargo.lock').read_bytes()).hexdigest()
            ids = {'vm': {'path': '/recorded/probe'}, 'pq': {'path': '/recorded/native', 'sha256': 'abc'}}
            requests = [{'id': name} for name in vm.IDS]
            answers = [{'id': name, 'parent': {'counter': 0}, 'coverage': [{'events': [{'operation': 'other', 'accepted': True}]}]} for name in vm.IDS]
            outputs = {mode: {'seconds': 1, 'rows': copy.deepcopy(answers), 'argv': ['/recorded/probe', '/recorded/native', 'abc', lock] + (['--local-bonsai'] if mode == 'local' else [])} for mode in ('native', 'local')}
            controls = {'local/pq-signed-single': copy.deepcopy(answers[0]),
                        'native/pq-signed-single': {'error': 'capability', 'id': vm.IDS[0], 'parent': {'counter': 0}},
                        'local/pq-sha256': {'error': 'capability', 'id': 'pq-sha256', 'parent': {'counter': 0}}}
            report = {'requests': requests, 'expected': answers, 'outputs': outputs, 'controls': controls, 'binarySha256': 'abc', 'lockSha256': lock}
            def save(value):
                (root / 'vm.json').write_text(json.dumps(value))
            with patch.object(vm, 'inputs', return_value=(requests, answers)):
                save(report); vm.verify_retained(root, ids, legacy=True)
                for reason, mutate in (
                        ('native: differs', lambda r: r['outputs']['native']['rows'][0]['coverage'][0]['events'][0].__setitem__('accepted', 1)),
                        ('local: differs', lambda r: r['outputs']['local']['rows'][0]['parent'].__setitem__('counter', False)),
                        ('local: differs', lambda r: r['outputs']['local']['rows'][0].__setitem__('extra', 1)),
                        ('local: differs', lambda r: r['outputs']['local']['rows'][0]['coverage'][0]['events'][0].__setitem__('operation', 'changed')),
                        ('VM launch identity', lambda r: r['outputs']['native']['argv'].__setitem__(0, '/other')),
                        ('missing native capability', lambda r: r['controls']['native/pq-signed-single'].__setitem__('id', 'other'))):
                    bad = copy.deepcopy(report); mutate(bad); save(bad)
                    with self.assertRaisesRegex(ValueError, reason): vm.verify_retained(root, ids, legacy=True)
                (root / 'vm.json').write_text('{"nested":{"accepted":false,"accepted":true}}')
                with self.assertRaisesRegex(ValueError, 'duplicate'): vm.verify_retained(root, ids, legacy=True)


if __name__ == '__main__':
    unittest.main()
