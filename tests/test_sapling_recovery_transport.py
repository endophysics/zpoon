import copy
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import sapling_recovery_transport as transport
import script_sigops_jobs as jobs


class TransportControls(unittest.TestCase):
    def setUp(self):
        self.record = dict(outputIndex=0, recipient='11' * 43, value=7, plaintextVersion=2)
        self.trace = dict(rawSha256='aa' * 32, branchId=1, format=5, outputIndex=0,
                          start=12, output='00' * 756, calls=[], sdkPlaintext='00' * 564)
        job = dict(kind=10, txIndex=0, joinSplitIndex=0, rawSha256='aa' * 32,
                   blockHash='bb' * 32, parentHash='cc' * 32, height=108)
        self.frame = dict(request=dict(id='original-108', sourceHex='0102', start=0, limit=2),
                          finalize=dict(receipts=[dict(job=job, ok=True, code='ok',
                                                       recoveredOutputs=[self.record])]))
        self.block = SimpleNamespace(raw_sha256='aa' * 32, block_hash='bb' * 32, parent_hash='cc' * 32,
                                     transactions=[SimpleNamespace(coinbase=True, version=5)])

    def capsule(self, directory, frames):
        content = b''.join(json.dumps(f).encode() + b'\n' for f in frames)
        manifest = json.dumps({'roles': {'output/history/script-history.input.jsonl':
                               {'bytes': len(content), 'sha256': hashlib.sha256(content).hexdigest()}}}).encode()
        (directory / 'script-history.input.jsonl').write_bytes(content)
        (directory / 'script-vm-capsule.json').write_bytes(manifest)
        return hashlib.sha256(manifest).hexdigest()

    def test_pinned_only_and_source_projection(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            challenged = copy.deepcopy(self.frame)
            challenged['request']['id'] = 'challenged'
            pin = self.capsule(directory, [self.frame, challenged])
            with patch.object(transport, 'SCRIPT_AUTHORITY', pin), \
                 patch.object(transport, 'read_original', return_value=self.block), \
                 patch.object(transport, 'expected_recovery', return_value=([self.trace], [self.record])):
                rows = transport.load_pinned_script_frames(directory)
                self.assertEqual(rows[0]['finalize']['receipts'][0]['saplingRecovery'], [self.trace])
                self.assertEqual(rows[1], challenged)
                self.assertNotIn('saplingRecovery', self.frame['finalize']['receipts'][0])
                self.assertEqual(transport.load_pinned_script_frame(directory, 'original-108'), rows[0])
                (directory / 'script-history.input.jsonl').write_bytes(b'changed')
                with self.assertRaisesRegex(ValueError, 'input changed'):
                    transport.load_pinned_script_frames(directory)

    def test_mismatch_and_wrong_scope_are_not_repaired(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            for field in ('recoveredOutputs', 'txIndex', 'ok', 'saplingRecovery'):
                frame = copy.deepcopy(self.frame)
                receipt = frame['finalize']['receipts'][0]
                if field == 'recoveredOutputs':
                    receipt[field][0]['value'] += 1
                elif field == 'txIndex':
                    receipt['job'][field] = 1
                elif field == 'ok':
                    receipt[field] = False
                else:
                    receipt[field] = []
                pin = self.capsule(directory, [frame])
                with patch.object(transport, 'SCRIPT_AUTHORITY', pin), \
                     patch.object(transport, 'read_original', return_value=self.block), \
                     patch.object(transport, 'expected_recovery', return_value=([self.trace], [self.record])):
                    with self.assertRaises(ValueError, msg=field):
                        transport.load_pinned_script_frames(directory)

    def test_fresh_trace_and_projection_are_authenticated(self):
        job = self.frame['finalize']['receipts'][0]['job']
        block = {'transactions': [{'version': 5, 'saplingCommitments': ['x']}]}
        receipt = dict(jobs.EMPTY, job=job, ok=True, code='ok', sigops=0,
                       recoveredOutputs=[self.record], saplingRecovery=[self.trace])
        with patch.object(jobs, 'expected_recovery', return_value=([self.trace], [self.record])):
            jobs.check_receipt(receipt, job, block, False, b'raw')
            for key in ('saplingRecovery', 'recoveredOutputs'):
                bad = copy.deepcopy(receipt)
                bad[key] = []
                with self.assertRaises(ValueError, msg=key):
                    jobs.check_receipt(bad, job, block, False, b'raw')
        high = dict(self.record, value=1 << 63)
        receipt['recoveredOutputs'] = [high]
        with patch.object(jobs, 'expected_recovery', return_value=([self.trace], [high])):
            jobs.check_receipt(receipt, job, block, False, b'raw')


if __name__ == '__main__':
    unittest.main()
