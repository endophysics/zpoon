import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import sapling_recovery_native as native
from observations import identity


class NativeReceiptTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.output = Path(self.temp.name).resolve()
        self.root = self.output / 'source'
        self.work = self.output / 'native-test'
        self.work.mkdir()
        self.binary = {'path': '/build/native-test', 'bytes': 10, 'sha256': 'a' * 64}
        self.report = {
            'executedTests': [native.TEST], 'executionsByFamily': {native.FAMILY: 1},
            'executable': self.binary,
            'buildCommand': ['cargo', 'test', '--offline', '--locked', '--release', '--manifest-path',
                             str(self.root / native.MANIFEST), '--bin', native.TARGET, '--no-run', '--message-format=json'],
            'results': [{'test': native.TEST, 'command': [self.binary['path'], '--exact', native.TEST,
                        '--test-threads=1', '--show-output'], 'exitCode': 0,
                        'stdout': f'running 1 test\ntest {native.TEST} ... ok\n\ntest result: ok. 1 passed; '
                                  '0 failed; 0 ignored; 0 measured; 12 filtered out; finished in 0.02s\n'}],
        }
        self.messages = [
            {'reason': 'compiler-artifact', 'manifest_path': str(self.root / native.MANIFEST),
             'target': {'name': native.TARGET, 'kind': ['bin']}, 'profile': {'test': True},
             'executable': self.binary['path']},
            {'reason': 'build-finished', 'success': True},
        ]
        (self.work / (native.TARGET + '.build.log')).write_text('')

    def check(self):
        receipt = self.work / (native.TARGET + '.tested.json')
        build = self.work / (native.TARGET + '.build.jsonl')
        receipt.write_text(json.dumps(self.report))
        build.write_text(''.join(json.dumps(row) + '\n' for row in self.messages))
        record = {'executable': self.binary, 'receipt': identity(receipt), 'buildStdout': identity(build),
                  'buildStderr': identity(self.work / (native.TARGET + '.build.log')), 'buildExitCode': 0}
        return native.check(self.output, {'root': str(self.root), 'output': str(self.output), 'nativeTest': record})

    def test_exact_native_receipt(self):
        self.assertEqual(self.check(), native.TEST)

    def test_missing_skipped_or_substituted_work(self):
        result = self.report['results'][0]
        original = result['stdout']
        for changed in (original.replace('running 1 test', 'running 0 tests'),
                        original.replace('0 ignored', '1 ignored'),
                        original.replace(native.TEST, 'other_test'),
                        original + f'test {native.TEST} ... ok\n'):
            with self.subTest(changed=changed):
                result['stdout'] = changed
                with self.assertRaises(ValueError):
                    self.check()
        result['stdout'] = original
        self.report['executedTests'] = []
        with self.assertRaises(ValueError):
            self.check()

    def test_wrong_build_target_or_missing_build(self):
        self.messages[0]['manifest_path'] = '/other/Cargo.toml'
        with self.assertRaises(ValueError):
            self.check()
        self.messages[0]['manifest_path'] = str(self.root / native.MANIFEST)
        self.messages.pop()
        with self.assertRaises(ValueError):
            self.check()


if __name__ == '__main__':
    unittest.main()
