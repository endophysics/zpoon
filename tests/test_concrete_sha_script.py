import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import concrete_sha_script as sha


class LocalOpcodeControls(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name).resolve()
        self.probe = self.root / 'probe'
        self.probe.write_bytes(b'probe identity')
        self.out = self.root / 'evidence'

    def produce(self):
        def execute(command, *, stdin, stdout, stderr, **kwargs):
            self.assertEqual(command[1:], [str(self.out / 'provider-trap'), '--concrete-sha'])
            self.assertTrue(Path(command[1]).is_file())
            self.assertFalse((self.out / 'provider-called').exists())
            rows = sha.records(stdin.read())
            stdout.write(b''.join(sha.wire(sha.vm.expected(row)) for row in rows))
            return subprocess.CompletedProcess(command, 0)
        with mock.patch.object(sha.subprocess, 'run', side_effect=execute):
            return sha.run_local(self.probe, self.out)

    def replace_log(self, name, data):
        (self.out / name).write_bytes(data)
        path = self.out / 'producer.json'
        manifest = json.loads(path.read_bytes())
        manifest['logs'][name] = hashlib.sha256(data).hexdigest()
        path.write_bytes(sha.wire(manifest))

    def test_direct_corpus_source_digest_and_result(self):
        cases = sha.local_cases()
        self.assertEqual([x['id'] for x in cases[:2]], ['hash-a8', 'hash-aa'])
        for algorithm in ('sha256', 'hash256'):
            selected = [x for x in cases if x['id'].startswith('direct-' + algorithm)]
            self.assertEqual(len(selected), 6)
            payloads = []
            for case in selected:
                result = sha.vm.expected(case)
                self.assertEqual(result['status'], 'ok')
                event, = result['events']
                payload = bytes.fromhex(event['input'])
                payloads.append(payload)
                digest = hashlib.sha256(payload).digest()
                if algorithm == 'hash256':
                    digest = hashlib.sha256(digest).digest()
                self.assertEqual(event['output'], digest.hex())
                self.assertEqual((event['phase'], event['pc'], event['ordinal']), ('lock', len(payload) + 1, 1))
                changed = copy.deepcopy(case)
                program = bytearray.fromhex(changed['lock'])
                program[-2] ^= 1
                changed['lock'] = program.hex()
                self.assertEqual(sha.vm.expected(changed)['status'], 'falseTop')
            self.assertEqual([len(x) for x in payloads], [55, 56, 63, 64, 65, 55])
            self.assertNotEqual(payloads[0], payloads[-1])
            self.assertTrue(any(0 in x for x in payloads))
            self.assertTrue(any(any(b >= 128 for b in x) for x in payloads))

    def test_local_positive_and_missing_work(self):
        summary = self.produce()
        self.assertEqual(summary['requests'], 14)
        self.assertEqual(sha.verify_local(self.out), summary)
        rows = sha.records((self.out / 'local.stdout.jsonl').read_bytes())
        self.replace_log('local.stdout.jsonl', b''.join(map(sha.wire, rows[:-1])))
        with self.assertRaises((ValueError, AssertionError)):
            sha.verify_local(self.out)

    def test_wrong_source_and_digest_rejected(self):
        self.produce()
        rows = sha.records((self.out / 'local.stdout.jsonl').read_bytes())
        rows[2]['events'][0]['input'] = rows[7]['events'][0]['input']
        self.replace_log('local.stdout.jsonl', b''.join(map(sha.wire, rows)))
        with self.assertRaises((ValueError, AssertionError)):
            sha.verify_local(self.out)
        rows = [sha.vm.expected(row) for row in sha.local_cases()]
        rows[2]['events'][0]['output'] = '00' * 32
        self.replace_log('local.stdout.jsonl', b''.join(map(sha.wire, rows)))
        with self.assertRaises((ValueError, AssertionError)):
            sha.verify_local(self.out)

    def test_substituted_schedule_and_reference_rejected(self):
        self.produce()
        cases = sha.local_cases()
        cases[2] = cases[7]
        self.replace_log('input.jsonl', b''.join(map(sha.wire, cases)))
        with self.assertRaises((ValueError, AssertionError)):
            sha.verify_local(self.out)
        self.replace_log('input.jsonl', b''.join(map(sha.wire, sha.local_cases())))
        rows = [sha.vm.expected(row) for row in sha.local_cases()]
        rows[2]['events'][0]['output'] = '00' * 32
        self.replace_log('expected.jsonl', b''.join(map(sha.wire, rows)))
        with self.assertRaises((ValueError, AssertionError)):
            sha.verify_local(self.out)

    def test_provider_trap_and_failed_probe(self):
        def fallback(command, **kwargs):
            self.assertTrue(Path(command[1]).is_file())
            raise subprocess.CalledProcessError(1, command)
        with mock.patch.object(sha.subprocess, 'run', side_effect=fallback):
            with self.assertRaises(subprocess.CalledProcessError):
                sha.run_local(self.probe, self.out)
        self.assertFalse((self.out / 'producer.json').exists())

    def test_provider_substitution_rejected(self):
        self.produce()
        (self.out / 'provider-called').write_text('')
        with self.assertRaises((ValueError, AssertionError)):
            sha.verify_local(self.out)
        (self.out / 'provider-called').unlink()
        (self.out / 'provider-trap').write_text('unexpected provider')
        with self.assertRaises((ValueError, AssertionError)):
            sha.verify_local(self.out)


if __name__ == '__main__':
    unittest.main()
