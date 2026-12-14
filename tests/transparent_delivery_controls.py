"""Challenge the final compressed delivery, including a jointly omitted role and declaration."""
from compression import zstd
import hashlib
import io
import json
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import transparent_delivery as delivery


def encoded(data):
    return json.dumps(data).encode()


def seal(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


class Transport(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        history = {'components/v7_transparent_probe.zst': zstd.compress(b'probe'),
                   'linux/linux-evidence.tar.zst': b'campaign', 'linux/verified.json': b'{}',
                   'components/fee-boundary/receipt.json': b'{}', 'linux/export.sh': b'export'}
        old = dict(delivery={k: seal(v) for k, v in history.items()}, revision='a'*40,
                   sourceSha256='b'*64, contractDigest='c'*64,
                   executed={'probes': {'v7_transparent_probe': seal(b'probe')}})
        self.previous = seal(encoded(old))['sha256']
        for name, data in {**history, 'handoff.json': encoded(old)}.items():
            path = self.root / 'previous' / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        now = self.root / 'components'
        now.mkdir()
        plans, results, receipts = {}, {}, {}
        for gate in delivery.GATES:
            path = now / gate
            path.write_bytes(encoded({'gate': gate}))
            receipts[gate] = path
            results[gate] = {'receiptSha256': delivery.digest(path)}
            plans[gate] = dict(receipt=gate, rebuildOnly={}, toolchain={'leanVersion': 'test platform'})
        for name, gate in delivery.PROBES.items():
            data = name.encode()
            (now / name).write_bytes(data)
            plans[gate]['rebuildOnly']['lean/.lake/build/bin/' + name] = seal(data)
        shared = dict(selection=delivery.GATES, sourceSha256='d'*64, contractDigest='e'*64, scope='observations')
        manifest = dict(shared, externalVendor={}, dependencies=plans.pop('zip219'), components=plans)
        pin = delivery.transport.pack(now / 'review.tar.gz', receipts, 'zip219-review.json', encoded(manifest))
        (now / 'manifest.sha256').write_text(pin)
        (now / 'verified.json').write_bytes(encoded(dict(shared, manifestSha256=pin, partial=False,
                                                        gates=results, verifiedVendor={})))
        (now / 'controls.log').write_text('controls')
        self.archive = self.root / 'issued.tar.gz'
        self.pins = delivery.export(self.archive, self.root, self.previous, 'f'*40)
        with tarfile.open(self.archive) as tar:
            self.files = {m.name: tar.extractfile(m).read() for m in tar}

    def reject(self, files, reason, duplicate=None):
        # Renew transport and handoff hashes so an incidental stale checksum
        # cannot stand in for the required inventory and association checks.
        changed = self.root / 'repacked.tar.gz'
        with tarfile.open(changed, 'w:gz') as package:
            for name in [*files, *([duplicate] if duplicate else [])]:
                header = tarfile.TarInfo(name)
                header.size = len(files[name])
                package.addfile(header, io.BytesIO(files[name]))
        with self.assertRaisesRegex(ValueError, reason):
            delivery.verify(changed, delivery.digest(changed), seal(files['handoff.json'])['sha256'], self.previous)

    def test_exact_delivery_and_wrong_archive(self):
        checked = delivery.verify(self.archive, self.pins['archive']['sha256'], self.pins['handoffSha256'], self.previous)
        self.assertEqual(checked['verifiedMembers'], sorted(self.files))
        self.archive.write_bytes(self.archive.read_bytes()[:-1])
        with self.assertRaisesRegex(ValueError, 'wrong transported archive'):
            delivery.verify(self.archive, self.pins['archive']['sha256'], self.pins['handoffSha256'], self.previous)

    def test_joint_omissions(self):
        for name in ('previous/linux/linux-evidence.tar.zst', 'previous/linux/export.sh',
                     'components/v7_transparent_probe', 'components/controls.log'):
            with self.subTest(role=name):
                files = self.files.copy()
                del files[name]
                self.reject(files, 'missing or unexpected delivery role')
                handoff = json.loads(files['handoff.json'])
                del handoff['included'][name]
                files['handoff.json'] = encoded(handoff)
                self.reject(files, 'missing or unexpected delivery role')

    def test_substitution_and_duplicate(self):
        role = 'components/v7_transparent_probe'
        self.reject(self.files, 'duplicate or unsafe', duplicate=role)
        self.reject({**self.files, role: self.files['components/fees_nsm_probe']}, 'wrong current executable')
        self.reject({**self.files, 'previous/linux/linux-evidence.tar.zst': b'campaig'}, 'changed original')
        files = self.files.copy()
        files['components/other'] = files.pop(role)
        self.reject(files, 'missing or unexpected delivery role')

    def test_stale_source_or_report(self):
        handoff = json.loads(self.files['handoff.json'])
        handoff['sourceSha256'] = '0'*64
        self.reject({**self.files, 'handoff.json': encoded(handoff)}, 'stale delivery inventory')
        report = json.loads(self.files['components/verified.json'])
        report['contractDigest'] = '0'*64
        self.reject({**self.files, 'components/verified.json': encoded(report)}, 'stale component report')
        self.reject({**self.files, 'previous/handoff.json': b'{}'}, 'wrong original handoff')


if __name__ == '__main__':
    unittest.main()
