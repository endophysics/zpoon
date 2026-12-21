from pathlib import Path
import json
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import work_reference as r


class WorkReferenceTests(unittest.TestCase):
    def test_compact_boundaries(self):
        for word in (-1, 1 << 32, True, 0, 0x1d80ffff, 0x01000001, 0x22000100):
            with self.subTest(word=word), self.assertRaises(ValueError):
                r.work(word)
        self.assertEqual(r.work(0x01010000), 1 << 255)
        self.assertEqual(r.work(0x1d00ffff), (1 << 256) // ((0xffff << 208) + 1))
        self.assertEqual(r.work(0x220000ff), (1 << 256) // ((0xff << 248) + 1))
        self.assertGreater(r.work(0x1100ffff), 1 << 128)
        self.assertEqual(r.work(0x11010000), (1 << 128) - 1)

    def test_full_path_totals_and_order(self):
        light, heavy = 0x1d00ffff, 0x01010000
        self.assertEqual(r.compare_work([light], [light]), 0)
        self.assertGreater(r.compare_work([heavy], [light, light]), 0)
        self.assertLess(r.compare_work([light], [heavy]), 0)
        self.assertEqual(r.compare_work([light, heavy], [heavy, light]), 0)
        self.assertGreater(r.compare_work([light, heavy], [light, light]), 0)
        self.assertEqual(r.total_work([heavy, heavy, heavy]), 3 << 255)
        self.assertGreater(r.total_work([heavy, heavy, heavy]), 1 << 256)
        with self.assertRaises(ValueError):
            r.total_work([light, 0])

    def test_header_framing(self):
        header = bytearray(141)
        header[104:108] = (0x1d00ffff).to_bytes(4, "little")
        self.assertEqual(r.bits_of(bytes(header)), 0x1d00ffff)
        header[140:] = b"\xfd\xfd\x00" + bytes(253)
        self.assertEqual(r.bits_of(bytes(header)), 0x1d00ffff)
        for raw in (bytes(header[:-1]), bytes(header) + b"x", bytes(140),
                    bytes(140) + b"\xfd\x01\x00\x00", bytes(140) + b"\xfe\x01"):
            with self.subTest(length=len(raw)), self.assertRaises(ValueError):
                r.bits_of(raw)

    def test_detached_exact_recheck(self):
        words = [0x1d00ffff, 0x01010000, 0]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "root"
            binary = root / "target/release/work-zebra-observe"
            binary.parent.mkdir(parents=True)
            binary.write_bytes(b"executable identity")
            output = Path(tmp) / "output"
            class Result:
                returncode = 0
                stdout = r._json(r._observations(words + list(r.VECTORS)))
                stderr = b""
            with patch.dict(r.os.environ, {"CARGO_TARGET_DIR": str(root / "target")}), \
                    patch.object(r.subprocess, "run", return_value=Result()):
                result = r.compare(root, output, words)
            binary.unlink()
            self.assertEqual(r.verify(output, words), result)
            self.assertGreater(result["valid_overflow"], 0)
            with self.assertRaises(ValueError):
                r.verify(output, words[:-1])
            response = json.loads((output / "stdout.json").read_bytes())
            response[0]["work"] = str(int(response[0]["work"]) + 1)
            data = r._json(response)
            (output / "stdout.json").write_bytes(data)
            manifest = json.loads((output / "manifest.json").read_bytes())
            manifest["files"]["stdout.json"] = r._digest(data)
            (output / "manifest.json").write_bytes(r._json(manifest))
            with self.assertRaisesRegex(ValueError, "observations differ"):
                r.verify(output, words)
            response.pop()
            data = r._json(response)
            (output / "stdout.json").write_bytes(data)
            manifest["files"]["stdout.json"] = r._digest(data)
            (output / "manifest.json").write_bytes(r._json(manifest))
            with self.assertRaisesRegex(ValueError, "observations differ"):
                r.verify(output, words)


if __name__ == "__main__":
    unittest.main()
