import hashlib
import importlib.util
import io
import json
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest import mock

SPEC = importlib.util.spec_from_file_location("work_delivery", Path(__file__).resolve().parents[1] / "tools/work_delivery.py")
delivery = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(delivery)


class DeliveryTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.campaign = self.root / "campaign"
        (self.campaign / "source").mkdir(parents=True)
        (self.campaign / "binaries").mkdir()
        (self.campaign / "source" / "proof.lean").write_bytes(b"theorem evidence\n")
        (self.campaign / "source" / "proof.lean").chmod(0o640)
        (self.campaign / "binaries" / "runner").write_bytes(b"\xcf\xfa\xed\xfe original ARM")
        self.out = self.root / "delivery"

    def pack(self):
        delivery.pack(self.campaign, self.out)
        return self.out / "index.json"

    def verify(self, index, digest=None):
        delivery.verify(index, digest or delivery.digest_file(index), self.root / "extract")

    def rewrite_index(self, index, obj):
        index.write_bytes(delivery.json_bytes(obj))

    def test_roundtrip_inventory_and_modes(self):
        index = self.pack()
        obj = json.loads(index.read_bytes())
        self.assertEqual(obj["intentionally_excluded"][0]["sha256"], hashlib.sha256(b"\xcf\xfa\xed\xfe original ARM").hexdigest())
        self.assertTrue(obj["unavailable"])
        self.verify(index)
        self.assertEqual((self.root / "extract/source/proof.lean").read_bytes(), b"theorem evidence\n")
        self.assertEqual((self.root / "extract/source/proof.lean").stat().st_mode & 0o777, 0o640)
        self.assertFalse((self.root / "extract/binaries").exists())
        self.assertTrue((self.out / "verification.log").exists())

    def test_missing_sidecars_are_incomplete(self):
        index = self.pack()
        dest = self.root / "extract"
        trusted = delivery.digest_file(index)
        with self.assertRaisesRegex(ValueError, "incomplete delivery: missing independently supplied"):
            delivery.verify(index, None, dest)
        index.unlink()
        with self.assertRaisesRegex(ValueError, "incomplete delivery: missing external index"):
            delivery.verify(index, trusted, dest)
        self.assertFalse(dest.exists())

    def test_external_inventory_must_match_distribution(self):
        manifest = self.campaign / "external-inputs.json"
        manifest.write_text(json.dumps([dict(source="upstream", revision="selected",
            inventory="source/proof.lean", sha256=delivery.digest_file(self.campaign / "source/proof.lean"))]))
        index = self.pack()
        obj = json.loads(index.read_bytes())
        obj["externally_retrievable"] = []
        self.rewrite_index(index, obj)
        with self.assertRaisesRegex(ValueError, "external dependency metadata differs"):
            self.verify(index)

    def test_multiple_independently_hashed_parts(self):
        (self.campaign / "source/second").write_bytes(bytes(range(180)))
        with mock.patch.object(delivery, "LIMIT", 350):
            index = self.pack()
        self.assertEqual(len(json.loads(index.read_bytes())["parts"]), 2)
        self.verify(index)

    def test_reject_substituted_index_or_archive(self):
        index = self.pack()
        trusted = delivery.digest_file(index)
        obj = json.loads(index.read_bytes())
        obj["contained"][0]["sha256"] = "0" * 64
        self.rewrite_index(index, obj)
        with self.assertRaisesRegex(ValueError, "index SHA256"):
            self.verify(index, trusted)
        with self.assertRaisesRegex(ValueError, "content mismatch"):
            self.verify(index)
        obj["contained"][0]["sha256"] = "1" * 64
        self.rewrite_index(index, obj)
        archive = self.out / obj["parts"][0]["name"]
        archive.write_bytes(archive.read_bytes() + b"tampering")
        with self.assertRaisesRegex(ValueError, "archive size or SHA256"):
            self.verify(index)

    def replace_archive(self, index, name, data=b"payload", kind=tarfile.REGTYPE, mode=0o640):
        obj = json.loads(index.read_bytes())
        archive = self.out / obj["parts"][0]["name"]
        with tarfile.open(archive, "w:xz") as tar:
            entry = tarfile.TarInfo(name)
            entry.type = kind
            entry.mode = mode
            entry.size = len(data) if kind == tarfile.REGTYPE else 0
            entry.linkname = "../../outside" if kind != tarfile.REGTYPE else ""
            tar.addfile(entry, io.BytesIO(data) if entry.size else None)
        obj["parts"][0]["size"] = archive.stat().st_size
        obj["parts"][0]["sha256"] = delivery.digest_file(archive)
        self.rewrite_index(index, obj)

    def test_reject_traversal_links_and_modes_even_if_outer_hash_updated(self):
        index = self.pack()
        for name, kind, mode in [("../escape", tarfile.REGTYPE, 0o640),
                                 ("source/proof.lean", tarfile.SYMTYPE, 0o640),
                                 ("source/proof.lean", tarfile.LNKTYPE, 0o640),
                                 ("source/proof.lean", tarfile.REGTYPE, 0o777)]:
            with self.subTest(name=name, kind=kind, mode=mode):
                self.replace_archive(index, name, b"theorem evidence\n", kind, mode)
                with self.assertRaises(ValueError):
                    self.verify(index)
                self.assertFalse((self.root / "extract").exists())
        self.assertFalse((self.root / "escape").exists())

    def test_reject_unexpected_binary_archive_and_symlink(self):
        file = self.campaign / "source" / "bad"
        for contents in (b"\x7fELF" + b"\x00" * 100, b"\xca\xfe\xba\xbe", b"PK\x03\x04junk"):
            file.write_bytes(contents)
            with self.assertRaisesRegex(ValueError, "native binary or nested archive"):
                self.pack()
        file.unlink()
        file.symlink_to("proof.lean")
        with self.assertRaisesRegex(ValueError, "non-regular"):
            self.pack()

    def test_limit_is_actual_compressed_size_and_cleans_failure(self):
        with mock.patch.object(delivery, "LIMIT", 10):
            with self.assertRaisesRegex(ValueError, "exceeds"):
                self.pack()
        self.assertFalse(self.out.exists())

    def test_destination_must_be_new_and_outside_campaign(self):
        with self.assertRaises(ValueError):
            delivery.pack(self.campaign, self.campaign / "nested")
        index = self.pack()
        (self.root / "extract").mkdir()
        with self.assertRaisesRegex(ValueError, "must not exist"):
            self.verify(index)


if __name__ == "__main__":
    unittest.main()
