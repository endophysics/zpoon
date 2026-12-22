import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import source_inventory as source
import review_transport as transport


class SourceInventoryControls(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.base = Path(self.temp.name).resolve()
        self.root = self.base / 'checkout'
        self.root.mkdir()
        subprocess.run(['git', 'init', '-q', str(self.root)], check=True)
        self.put('lean/Zcash.lean', 'module\n')
        self.put('lean/Zcash/Foo.lean', 'module\n')
        self.put('lean/lakefile.toml', '')
        self.put('lean/Zcash/._Foo.lean', 'metadata')
        self.put('script', '#!/bin/sh\n')
        (self.root / 'script').chmod(0o755)
        subprocess.run(['git', 'add', '-f', '.'], cwd=self.root, check=True)

    def put(self, name, data):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(data)
        return path

    def export(self):
        archive = self.base / 'source.tar.xz'
        inventory = self.base / 'trusted.json'
        source.export(self.root, archive, inventory)
        return archive, inventory

    def test_clean_export_relocates_and_preserves_membership_and_mode(self):
        archive, inventory = self.export()
        with tarfile.open(archive, 'r:xz') as tar:
            self.assertNotIn('lean/Zcash/._Foo.lean', tar.getnames())
        destination = self.base / 'elsewhere' / 'source'
        destination.parent.mkdir()
        source.relocate(archive, destination, inventory)
        self.assertEqual(source.selected_modules(destination), (['Zcash', 'Zcash.Foo'], []))
        self.assertTrue((destination / 'script').stat().st_mode & 0o111)
        self.assertEqual(source.verify(destination, inventory)['schema'], source.SCHEMA)

    def test_unregistered_and_hidden_lean_are_rejected(self):
        extra = self.put('lean/Zcash/Extra.lean', 'module\n')
        with self.assertRaisesRegex(ValueError, 'unexpected'):
            source.selected_modules(self.root)
        subprocess.run(['git', 'add', 'lean/Zcash/Extra.lean'], cwd=self.root, check=True)
        self.assertIn('Zcash.Extra', source.selected_modules(self.root)[0])
        subprocess.run(['git', 'rm', '--cached', '-q', 'lean/Zcash/Extra.lean'], cwd=self.root, check=True)
        extra.unlink()
        self.put('lean/Zcash/.hidden/Extra.lean', 'module\n')
        with self.assertRaisesRegex(ValueError, 'hidden Lean source'):
            self.export()

    def test_symlink_sources_rejected(self):
        (self.root / 'lean/Zcash/link').symlink_to(self.root / 'lean/Zcash', target_is_directory=True)
        with self.assertRaisesRegex(ValueError, 'indirect source directory'):
            self.export()

    def test_external_gitlink_and_materialized_tracked_link(self):
        (self.root / 'alias').symlink_to('script')
        subprocess.run(['git', 'add', 'alias'], cwd=self.root, check=True)
        oid = '1234567890abcdef1234567890abcdef12345678'
        subprocess.run(['git', 'update-index', '--add', '--cacheinfo',
                        f'160000,{oid},vendor/zebra'], cwd=self.root, check=True)
        archive, inventory = self.export()
        data = json.loads(inventory.read_text())
        self.assertEqual(data['external'], {'vendor/zebra': oid})
        self.assertEqual(data['materialized_links'], {'alias': 'script'})
        destination = self.base / 'source'
        source.relocate(archive, destination, inventory)
        self.assertFalse((destination / 'alias').is_symlink())
        self.assertEqual((destination / 'alias').read_text(), '#!/bin/sh\n')
        self.assertFalse((destination / 'vendor/zebra').exists())

    def test_archive_rejects_symlink_and_unexpected_member(self):
        archive, inventory = self.export()
        for kind in ('link', 'extra'):
            bad = self.base / (kind + '.tar.xz')
            with tarfile.open(archive, 'r:xz') as original, tarfile.open(bad, 'w:xz') as output:
                for member in original:
                    with original.extractfile(member) as stream:
                        output.addfile(member, stream)
                member = tarfile.TarInfo('lean/Zcash/Injected.lean')
                if kind == 'link':
                    member.type = tarfile.SYMTYPE
                    member.linkname = 'Foo.lean'
                    output.addfile(member)
                else:
                    member.size = 1
                    output.addfile(member, io.BytesIO(b'x'))
            dest = self.base / kind
            with self.assertRaises(ValueError):
                source.relocate(bad, dest, inventory)
            self.assertFalse(dest.exists())

    def test_external_inventory_and_bytes_are_required(self):
        archive, inventory = self.export()
        altered = self.base / 'untrusted.json'
        data = json.loads(inventory.read_text())
        data['files']['lean/Zcash/Foo.lean']['sha256'] = '0' * 64
        altered.write_bytes(source.encoded(data))
        with self.assertRaisesRegex(ValueError, 'bad dependency'):
            source.relocate(archive, self.base / 'bad', altered)
        destination = self.base / 'good'
        source.relocate(archive, destination, inventory)
        (destination / 'lean/Zcash/Foo.lean').write_text('changed')
        with self.assertRaisesRegex(ValueError, 'source content mismatch'):
            source.verify(destination, inventory)

    def test_legacy_contract_and_explicit_inventory(self):
        names = {'lean/Zcash.lean', 'lean/Zcash/Foo.lean'}
        self.assertEqual(source.selected_modules(self.root, source_names=names), (['Zcash', 'Zcash.Foo'], []))
        (self.root / '.git').rename(self.base / 'git-backup')
        self.put('requirements/current-contract.json', json.dumps({'import_graph': [
            {'module': 'Zcash'}, {'module': 'Zcash.Foo'}]}))
        self.assertEqual(source.selected_modules(self.root), (['Zcash', 'Zcash.Foo'], []))
        self.put('lean/Zcash/Extra.lean', 'module\n')
        with self.assertRaisesRegex(ValueError, 'unexpected'):
            source.selected_modules(self.root)

    def test_gzip_and_xz_transport(self):
        item = self.put('payload', 'hello')
        for suffix in ('.tar.gz', '.tar.xz'):
            archive = self.base / ('transport' + suffix)
            pin = transport.pack(archive, {'payload': item}, 'manifest', b'manifest')
            dest = self.base / ('unpacked' + suffix)
            transport.unpack(archive, dest, 'manifest', pin)
            self.assertEqual((dest / 'payload').read_text(), 'hello')


if __name__ == '__main__':
    unittest.main()
