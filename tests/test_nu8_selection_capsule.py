import hashlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest

MODULE = Path(__file__).resolve().parents[1] / 'tools/nu8_selection_capsule.py'
spec = importlib.util.spec_from_file_location('nu8_selection_capsule', MODULE)
capsule = importlib.util.module_from_spec(spec)
spec.loader.exec_module(capsule)


def git(root, *args):
    return subprocess.check_output(['git', *args], cwd=root, stderr=subprocess.DEVNULL).decode().strip()


class TransportControls(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.repo = self.root / 'repo'
        self.repo.mkdir()
        git(self.repo, 'init', '-q')
        git(self.repo, 'config', 'user.email', 'test@example.invalid')
        git(self.repo, 'config', 'user.name', 'Test')
        (self.repo / 'source.lean').write_text('def value := 1\n')
        git(self.repo, 'add', '.')
        git(self.repo, 'commit', '-qm', 'base')
        self.base = git(self.repo, 'rev-parse', 'HEAD')
        (self.repo / 'source.lean').write_text('def value := 2\n')
        git(self.repo, 'commit', '-qam', 'change')
        self.evidence = self.root / 'evidence'
        self.evidence.mkdir()
        (self.evidence / 'observation.json').write_text('{"kind":"source-only"}\n')
        self.archive = self.root / 'capsule.tar.xz'

    def pack(self):
        return capsule.pack(self.archive, self.evidence, self.repo, self.base)

    def extract(self):
        destination = self.root / 'unpacked'
        destination.mkdir()
        return capsule.extract(self.archive, destination)

    def rewrite(self, change):
        with tarfile.open(self.archive, 'r:xz') as tar:
            entries = [(m, tar.extractfile(m).read()) for m in tar]
        entries = change(entries)
        self.archive.unlink()
        with tarfile.open(self.archive, 'x:xz') as tar:
            for member, data in entries:
                tar.addfile(member, io.BytesIO(data))
        descriptor_path = Path(str(self.archive) + '.json')
        descriptor = json.loads(descriptor_path.read_bytes())
        descriptor.update(capsule.file_info(self.archive))
        descriptor_path.write_bytes(capsule.encoded(descriptor))

    def test_roundtrip_and_source_delta(self):
        manifest = self.pack()
        self.assertEqual(self.extract(), manifest)
        self.assertIn(b'def value := 2', (self.root / 'unpacked/source/source.lean').read_bytes())
        self.assertIn(b'+def value := 2', (self.root / 'unpacked/baseline.diff').read_bytes())
        self.assertEqual(manifest['head'], git(self.repo, 'rev-parse', 'HEAD'))

    def test_mutated_or_omitted_source_rejected_even_with_resealed_archive_digest(self):
        for omit in (False, True):
            with self.subTest(omit=omit):
                if self.archive.exists():
                    self.archive.unlink()
                    Path(str(self.archive) + '.json').unlink()
                self.pack()
                def change(entries):
                    result = []
                    for member, data in entries:
                        if member.name == 'source/source.lean':
                            if omit:
                                continue
                            data = b'def value := 9\n'
                            member.size = len(data)
                        result.append((member, data))
                    return result
                self.rewrite(change)
                with tempfile.TemporaryDirectory() as temp, self.assertRaises(ValueError):
                    capsule.extract(self.archive, Path(temp))

    def test_unsafe_members_rejected_after_descriptor_reseal(self):
        for name, kind in [('../escape', tarfile.REGTYPE), ('source/link', tarfile.SYMTYPE),
                           ('evidence/OBSERVATION.JSON', tarfile.REGTYPE)]:
            with self.subTest(name=name):
                self.archive.unlink(missing_ok=True)
                Path(str(self.archive) + '.json').unlink(missing_ok=True)
                self.pack()
                def change(entries):
                    member = tarfile.TarInfo(name)
                    member.type = kind
                    member.linkname = 'target' if kind == tarfile.SYMTYPE else ''
                    member.size = 0
                    return entries + [(member, b'')]
                self.rewrite(change)
                with tempfile.TemporaryDirectory() as temp, self.assertRaises(ValueError):
                    capsule.extract(self.archive, Path(temp))

    def test_native_excluded_and_opaque_rejected(self):
        (self.evidence / 'disguised.txt').write_bytes(b'prefix' + b'\xcf\xfa\xed\xfe' + b'arm64')
        manifest = self.pack()
        self.assertEqual(manifest['excluded_evidence'][0]['path'], 'disguised.txt')
        self.extract()
        self.assertFalse((self.root / 'unpacked/evidence/disguised.txt').exists())
        (self.evidence / 'nested.txt').write_bytes(b'prefix\xfd7zXZ\x00opaque')
        with self.assertRaisesRegex(ValueError, 'opaque archive'):
            capsule.evidence_selection(self.evidence)

    def test_evidence_links_and_dirty_source_rejected(self):
        (self.evidence / 'link').symlink_to('observation.json')
        with self.assertRaisesRegex(ValueError, 'link'):
            self.pack()
        (self.evidence / 'link').unlink()
        (self.repo / 'source.lean').write_text('changed')
        with self.assertRaisesRegex(ValueError, 'clean'):
            self.pack()

    def test_descriptor_digest_is_required(self):
        self.pack()
        with self.archive.open('ab') as stream:
            stream.write(b'extra')
        with self.assertRaisesRegex(ValueError, 'archive digest or size'):
            self.extract()


if __name__ == '__main__':
    unittest.main()
