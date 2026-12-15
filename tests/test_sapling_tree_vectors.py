import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import sapling_tree_vectors as vectors


class SaplingTreeVectorsTest(unittest.TestCase):
    def test_fixed_vectors_accept_matching_queries(self):
        for name, node in vectors.EXPECTED.items():
            with self.subTest(name=name):
                self.assertTrue(vectors.check_vector(name, vectors.expected_query(name), node))

    def test_distinct_canonical_substitutions_fail(self):
        for i, name in enumerate(vectors.EXPECTED):
            with self.subTest(name=name, substitute=i):
                self.assertFalse(vectors.check_vector(name, vectors.expected_query(name), i.to_bytes(32, "little")))
        name = "valid"
        lie = (int.from_bytes(vectors.EXPECTED[name], "little") + 1) % vectors.Q
        self.assertFalse(vectors.check_vector(name, vectors.expected_query(name), lie.to_bytes(32, "little")))

    def test_request_binding(self):
        name = "valid"
        query = vectors.expected_query(name)
        for field, value in (("level", 0), ("left", query["right"]), ("message", "00" * 65),
                             ("job", 2), ("domain", "Zcash_XX")):
            with self.subTest(field=field):
                self.assertFalse(vectors.check_vector(name, query | {field: value}, vectors.EXPECTED[name]))
        self.assertFalse(vectors.check_vector("unknown", query, vectors.EXPECTED[name]))

    def test_six_bit_level_and_high_child_bits(self):
        for name, level, high_left in (("valid", 7, True), ("bottom-level", 0, True),
                                       ("root-level", 31, True), ("reversed", 7, False)):
            with self.subTest(name=name):
                row = vectors.expected_query(name)
                bits = int.from_bytes(bytes.fromhex(row["message"]), "little")
                left, right = (vectors.Q - 1, 5) if high_left else (5, vectors.Q - 1)
                self.assertEqual(bits & 63, level)
                self.assertEqual((bits >> 6) & ((1 << 255) - 1), left)
                self.assertEqual(bits >> 261, right)


if __name__ == "__main__":
    unittest.main()
