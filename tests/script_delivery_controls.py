"""Exercise the transferred distribution and its actual Script observation roles."""
from copy import deepcopy
import hashlib
import io
import json
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import script_delivery as delivery
import script_vm_capsule as script
from script_vm_composed import consumer
from review_transport import digest, load, unpack


class Delivery(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.root = Path(temp.name).resolve()
        cls.record = load(cls.descriptor)
        cls.payload = cls.record['delivery']['included']
        cls.selection = cls.payload[delivery.SCRIPT]['selection']
        cls.pin = cls.payload[delivery.SCRIPT]['manifestSha256']
        cls.issued = cls.root / 'script'
        unpack(cls.archive, cls.root / 'outer', delivery.MANIFEST, cls.record['manifestSha256'])
        unpack(cls.root / 'outer' / delivery.SCRIPT, cls.issued, script.MANIFEST, cls.pin)

    def reject(self, record, reason, archive=None):
        descriptor = self.root / 'changed.json'
        descriptor.write_bytes(delivery.encoded(record))
        with self.assertRaisesRegex(ValueError, reason):
            delivery.verify(archive or self.archive, descriptor, digest(descriptor), self.selection, self.vendor)

    def test_detached_identity(self):
        with self.assertRaisesRegex(ValueError, 'wrong detached descriptor'):
            delivery.verify(self.archive, self.descriptor, '0' * 64, self.selection, self.vendor)
        for field, value in [('bytes', self.archive.stat().st_size + 1), ('sha256', '0' * 64)]:
            changed = deepcopy(self.record)
            changed['archive'][field] = value
            self.reject(changed, 'wrong transported archive')
        for path in ('previous/handoff.json', 'linux/linux-evidence.tar.zst'):
            changed = deepcopy(self.record)
            changed['delivery']['included'][path] = self.payload[delivery.SCRIPT]
            self.reject(changed, 'descriptor names a different delivery')

    def test_resealed_members(self):
        # Even a new descriptor and manifest cannot drop a role together,
        # substitute one capsule for another, or authorize unsafe members.
        for bad, reason in [('omit', 'unexpected delivery role'), ('swap', 'wrong capsule bytes'),
                            ('duplicate', 'duplicate or unsafe'), ('link', 'duplicate or unsafe'),
                            ('../escape', 'bad dependency path'), ('._extra', 'unexpected delivery role')]:
            with self.subTest(bad=bad):
                archive = self.root / 'changed.tar.gz'
                record = deepcopy(self.record)
                included = record['delivery']['included']
                if bad == 'omit':
                    del included[delivery.SCRIPT]
                manifest = delivery.encoded(record['delivery'])
                record['manifestSha256'] = hashlib.sha256(manifest).hexdigest()
                with tarfile.open(archive, 'w:gz') as package:
                    def put(name, data):
                        entry = tarfile.TarInfo(name)
                        entry.size = len(data)
                        package.addfile(entry, io.BytesIO(data))
                    put(delivery.MANIFEST, manifest)
                    for name in included:
                        if bad == 'swap':
                            package.add(self.root / 'outer' / delivery.COMPONENTS, arcname=name)
                        else:
                            put(name, b'')
                    if bad == 'duplicate':
                        put(delivery.COMPONENTS, b'')
                    elif bad == 'link':
                        link = tarfile.TarInfo('other')
                        link.type, link.linkname = tarfile.SYMTYPE, delivery.SCRIPT
                        package.addfile(link)
                    elif bad in ('../escape', '._extra'):
                        put(bad, b'')
                record['archive'] = delivery.content(archive)
                self.reject(record, reason, archive)

    def test_wrong_campaign(self):
        for field in ('sourceSha256', 'contractDigest'):
            wrong = {**self.selection, field: '0' * 64}
            with self.assertRaisesRegex(ValueError, 'foreign ' + field):
                delivery.consume(delivery.COMPONENTS, self.root / 'outer' / delivery.COMPONENTS,
                                 self.payload[delivery.COMPONENTS]['manifestSha256'], self.vendor, wrong)

    def test_omitted_observations(self):
        for name in ('output/receipt.json', 'output/history/script-history.stdout.jsonl',
                     *(f'output/mutations/callers/{name}/{file}'
                       for name in ('absent-interpreter-caller', 'absent-staged-interpreter-caller')
                       for file in ('proof.stdout', 'observe.stdout')),
                     'source/' + delivery.GENERATED):
            with self.subTest(name=name):
                path = self.issued / name
                saved = path.rename(self.root / 'removed')
                try:
                    with self.assertRaisesRegex(ValueError, 'capsule member mismatch'):
                        script.verify(self.issued, self.pin, self.vendor)
                finally:
                    saved.rename(path)

    def test_no_credit_for_copied_totals(self):
        receipt = load(self.issued / 'output/receipt.json')
        for total in (0, self.payload[delivery.COMPONENTS]['gates']['zip219']['executions']):
            with self.assertRaisesRegex(ValueError, 'invalid script-vm accounting'):
                script.receipt_check({**receipt, 'executions': total})

    def test_pure_finish_required(self):
        with (self.issued / 'output/history/script-history.stdout.jsonl').open('rb') as stream:
            row = next(item for item in map(json.loads, stream) if item.get('request', {}).get('id') == 'original-425')
        consumer(row, row['scriptTrace'], 'ok')
        for field in ('state', 'receipts'):
            changed = deepcopy(row)
            changed['scriptCheck']['pureFinish'][field] = False
            with self.assertRaisesRegex(ValueError, 'pure finish and staged'):
                consumer(changed, row['scriptTrace'], 'ok')

    def test_vendor_unavailable_or_wrong(self):
        missing = self.root / 'vendor'
        with self.assertRaisesRegex(ValueError, 'unavailable external Zebra'):
            script.vendor_pin(self.issued / 'source', missing)
        missing.mkdir()
        with self.assertRaisesRegex(ValueError, 'unverified external Zebra'):
            script.vendor_pin(self.issued / 'source', missing)


if __name__ == '__main__':
    Delivery.archive, Delivery.descriptor, Delivery.vendor = [Path(sys.argv.pop(1)).resolve(strict=True) for _ in range(3)]
    unittest.main()
