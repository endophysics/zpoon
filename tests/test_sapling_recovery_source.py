import hashlib
import io
import json
import os
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import sapling_recovery_source as source


class SourceArchiveTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.base = Path(self.temp.name)
        self.root = self.base / 'root'
        self.root.mkdir()
        self.runtime = self.base / 'runtime'
        self.runtime.mkdir()
        self.identity = {'commit': 'abc', 'sourceSha256': 'closure'}
        (self.runtime / 'dependencies.json').write_text(json.dumps({
            'checkout': self.identity, 'sourceSha256': 'closure'}))
        for path in ('Cargo.lock', 'toolchains.lock.toml', 'lean/lean-toolchain',
                     'tools/sapling_recovery_build.py', 'tools/sapling_recovery_private.py'):
            p = self.root / path
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(path)

    def issue(self, archive, *, identity=None):
        def git(root, *args):
            self.assertEqual(args, ('ls-files', '-z'))
            return b'Cargo.lock\0toolchains.lock.toml\0lean/lean-toolchain\0'

        def sdk(root, destination):
            destination.mkdir()
            (destination / 'body').write_text('sdk')
            return []

        with patch.object(source, 'checkout', return_value=identity or self.identity), \
             patch.object(source, '_git', side_effect=git), \
             patch.object(source, '_untracked', return_value=['tools/sapling_recovery_build.py', 'tools/sapling_recovery_private.py']), \
             patch.object(source, '_vendor', return_value=[]), \
             patch.object(source, 'source_closure', return_value='closure'), \
             patch.object(source, '_sdk', side_effect=sdk):
            return source.issue(self.root, self.runtime, archive)

    def test_source_archive_excludes_unrelated_and_binds_manifest(self):
        archive = self.base / 'source.tar.gz'
        result = self.issue(archive)
        with tarfile.open(archive, 'r:gz') as package:
            names = set(package.getnames())
            manifest_bytes = package.extractfile(source.MANIFEST).read()
            manifest = json.loads(manifest_bytes)
            self.assertIn('checkout/tools/sapling_recovery_build.py', names)
            self.assertNotIn('checkout/tools/sapling_recovery_private.py', names)
            self.assertEqual(set(manifest['roles']), names - {source.MANIFEST})
            self.assertEqual(manifest['checkout'], self.identity)
            for name, row in manifest['roles'].items():
                self.assertEqual(hashlib.sha256(package.extractfile(name).read()).hexdigest(), row['sha256'])
        self.assertEqual(hashlib.sha256(manifest_bytes).hexdigest(), result['manifestSha256'])
        with self.assertRaises(ValueError):
            self.issue(archive)

    def test_mismatched_runtime_refuses_without_archive(self):
        archive = self.base / 'source.tar.gz'
        with self.assertRaisesRegex(ValueError, 'runtime checkout'):
            self.issue(archive, identity={'commit': 'different', 'sourceSha256': 'closure'})
        self.assertFalse(archive.exists())

    def test_external_symlinks_are_not_copied(self):
        path = self.root / 'tools/sapling_recovery_build.py'
        path.unlink()
        path.symlink_to(self.base / 'secret')
        (self.base / 'secret').write_text('secret')
        archive = self.base / 'source.tar.gz'
        with self.assertRaisesRegex(ValueError, 'escaping source symlink'):
            self.issue(archive)
        self.assertFalse(archive.exists())
        self.assertEqual((self.base / 'secret').read_text(), 'secret')

    def test_reader_identity_needs_no_git_and_detects_changes(self):
        reader = self.root / 'tools/sapling_recovery_capsule.py'
        reader.write_text('trusted reader')
        first = source.reader_identity(self.root)
        reader.write_text('different reader')
        self.assertNotEqual(first, source.reader_identity(self.root))
        reader.unlink()
        reader.symlink_to(self.base / 'secret')
        with self.assertRaisesRegex(ValueError, 'indirect trusted reader'):
            source.reader_identity(self.root)

    def test_locked_sdk_checksum_and_tar_paths(self):
        cache = self.base / 'cargo/registry/cache/index'
        cache.mkdir(parents=True)
        lock = []
        for name, version in source.SDK:
            crate = cache / f'{name}-{version}.crate'
            with tarfile.open(crate, 'w:gz') as package:
                body = f'{name} body'.encode()
                member = tarfile.TarInfo(f'{name}-{version}/src/lib.rs')
                member.size = len(body)
                package.addfile(member, io.BytesIO(body))
            checksum = hashlib.sha256(crate.read_bytes()).hexdigest()
            lock.append(f'[[package]]\nname = "{name}"\nversion = "{version}"\n'
                        f'source = "registry+https://github.com/rust-lang/crates.io-index"\nchecksum = "{checksum}"\n')
        (self.root / 'Cargo.lock').write_text('\n'.join(lock))
        with patch.dict(os.environ, {'CARGO_HOME': str(self.base / 'cargo')}):
            sdk = source._sdk(self.root, self.base / 'sdk')
            self.assertEqual(len(sdk), 3)
            self.assertEqual((self.base / 'sdk/sapling-crypto-0.9.0/src/lib.rs').read_text(),
                             'sapling-crypto body')
            (cache / 'jubjub-0.11.1.crate').write_bytes(b'changed')
            with self.assertRaisesRegex(ValueError, 'checksum mismatch'):
                source._sdk(self.root, self.base / 'other-sdk')


if __name__ == '__main__':
    unittest.main()
