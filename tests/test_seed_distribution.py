#!/usr/bin/env python3
"""Exercise the source view of the seed release, not its quarantined binaries."""
import io
from pathlib import Path
import stat
import sys
import tarfile
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import seed_distribution as distribution
import zip_source


class SeedDistributionTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name).resolve()

    def restore(self, fault=None):
        # Use the real pinned manifest and bodies. Only the named member differs.
        archive = self.root / 'sources.tar'
        source = ROOT / 'atlas/source'
        with tarfile.open(archive, 'w') as package:
            package.add(ROOT / 'vendor/zebra', 'vendor/zebra', recursive=False)
            for path in sorted(source.rglob('*')):
                if not path.is_file():
                    continue
                header = package.gettarinfo(str(path), path.relative_to(ROOT).as_posix())
                if path == source / 'zcash-zips-source/links_and_dests.py':
                    if fault == 'missing':
                        continue
                    header.mode = 0o644 if fault == 'mode' else 0o7777
                    if fault == 'bytes':
                        data = path.read_bytes()
                        package.addfile(header, io.BytesIO(bytes([data[0] ^ 1]) + data[1:]))
                        continue
                if path == source / 'zcash-zips-source/protocol/protocol.tex':
                    header.mode = 0o6666
                if path == source / 'source-manifest.json' and fault == 'manifest':
                    # Even a semantically equivalent, internally consistent replacement
                    # must not silently become the selected source manifest.
                    header.size += 1
                    package.addfile(header, io.BytesIO(path.read_bytes() + b'\n'))
                    continue
                with path.open('rb') as stream:
                    package.addfile(header, stream)
        with tarfile.open(archive, 'r|') as package:
            return distribution.restore_upstream(package, self.root / 'restored')

    def test_upstream_rejects_unsafe_or_colliding_members(self):
        for name, kind, message in (
                ('atlas/../outside', tarfile.REGTYPE, 'bad dependency path'),
                ('vendor/a', tarfile.REGTYPE, 'duplicate or unsafe archive member'),
                ('vendor/link', tarfile.LNKTYPE, 'duplicate or unsafe archive member'),
                ('atlas/link', tarfile.SYMTYPE, 'escaping upstream symlink')):
            with self.subTest(name=name), tempfile.TemporaryDirectory(dir=self.root) as dest:
                data = io.BytesIO()
                with tarfile.open(fileobj=data, mode='w') as archive:
                    archive.addfile(tarfile.TarInfo('vendor/A'))
                    header = tarfile.TarInfo(name)
                    header.type = kind
                    if kind != tarfile.REGTYPE:
                        header.linkname = '../../outside'
                    archive.addfile(header)
                data.seek(0)
                with tarfile.open(fileobj=data, mode='r|') as archive:
                    with self.assertRaisesRegex(ValueError, message):
                        distribution.extract(archive, Path(dest), upstream=True)

    def test_pinned_source_restores_only_executable_marker(self):
        result = self.restore()
        source = self.root / 'restored/atlas/source'
        rows = zip_source.check(source)
        self.assertEqual(result['fileCount'], len(rows))
        self.assertEqual(rows['links_and_dests.py']['mode'], '100755')
        for name, row in rows.items():
            mode = (source / 'zcash-zips-source' / name).stat().st_mode
            self.assertEqual(stat.S_IMODE(mode), int(row['mode'][-3:], 8), name)

    def test_changed_executable_rejected_by_source_checker(self):
        with self.assertRaisesRegex(ValueError, r'^pinned source mode changed: links_and_dests\.py$'):
            self.restore('mode')

    def test_missing_protocol_member_rejected_by_inventory(self):
        with self.assertRaisesRegex(ValueError, r"^source inventory mismatch: missing=\['links_and_dests\.py'\]"):
            self.restore('missing')

    def test_same_size_protocol_substitution_rejected_by_digest(self):
        with self.assertRaisesRegex(ValueError, r'^pinned source size or digest changed: links_and_dests\.py$'):
            self.restore('bytes')

    def test_replaced_source_manifest_rejected_by_pin(self):
        with self.assertRaisesRegex(ValueError, '^unexpected pinned protocol manifest$'):
            self.restore('manifest')


if __name__ == '__main__':
    unittest.main()
