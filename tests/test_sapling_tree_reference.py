import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import sapling_tree_reference as r
import sapling_tree_component as component
from qualification import QualificationError


class SaplingTreeReference(unittest.TestCase):
    def test_compression_boundaries(self):
        data = r.compression_message(31, r.Q - 1, 5)
        n = int.from_bytes(data, "little")
        self.assertEqual(len(data), 65)
        self.assertEqual(n & 63, 31)
        self.assertEqual((n >> 6) & ((1 << 255) - 1), r.Q - 1)
        self.assertEqual((n >> 261) & ((1 << 255) - 1), 5)
        self.assertEqual(n >> 516, 0)
        self.assertNotEqual(data, r.compression_message(0, r.Q - 1, 5))
        self.assertNotEqual(data, r.compression_message(31, 5, r.Q - 1))

    def test_independent_interval_order_and_batch(self):
        full = r.PerfectTree([0, 1, 2, 1], r.toy_compression, depth=3).observe()
        first = r.PerfectTree([0, 1], r.toy_compression, depth=3).observe()
        second = r.PerfectTree([2, 1], r.toy_compression, depth=3,
                               parent_frontier=bytes.fromhex(first.frontier)).observe()
        self.assertEqual(full, second)
        self.assertNotEqual(full.root, r.PerfectTree([1, 0, 2, 1], r.toy_compression, depth=3).observe().root)
        self.assertEqual(full.count, 4)

    def test_reader_writer_distinction(self):
        frontier = bytes.fromhex(r.PerfectTree([7], r.toy_compression).observe().frontier)
        redundant = frontier[:-1] + b"\x02\x00\x00"
        self.assertEqual(r.decode_frontier(frontier), r.decode_frontier(redundant, canonical=False))
        with self.assertRaises(ValueError):
            r.decode_frontier(redundant)
        for malformed in (b"", b"\x00\x00\x01\x00", b"\x02\x00\x00", frontier + b"\x00",
                          b"\x01" + r.Q.to_bytes(32, "little") + b"\x00\x00"):
            with self.assertRaises(ValueError):
                r.decode_frontier(malformed, canonical=False)

    def test_inventory_and_compression_controls(self):
        inventory = component.inventory()
        identifiers = [name for cases in inventory.values() for name in cases]
        self.assertEqual(len(identifiers), len(set(identifiers)))
        self.assertEqual(set(inventory), component.FAMILIES)
        self.assertIn("source/v5-coinbase", identifiers)
        self.assertIn("transport/wrong-node", identifiers)
        self.assertIn("boundary/job-overflow", identifiers)
        message = component.compression_cases()["high-padding"][0]["message"]
        self.assertEqual(len(bytes.fromhex(message)), 65)
        self.assertNotEqual(bytes.fromhex(message)[-1] & 0xf0, 0)

    def test_schedule_rejects_relabelled_round(self):
        trace = []
        node = r.UNCOMMITTED
        for level in range(r.DEPTH):
            query = component.request(level, node, node, 1) | {
                "round": level, "candidate": f"{1:064x}", "parent": f"{2:064x}",
                "rawSha256": f"{3:064x}", "phase": "empty", "position": 0}
            node = r.toy_compression(level, node, node)
            trace.append({"request": query, "replies": [{"request": query, "result": r.raw_node(node).hex()}]})
        root = r.raw_node(node)[::-1].hex()
        query = {"parentFrontier": "000000", "parentCount": 0, "parentRoot": root,
                 "initialRoot": root, "leaves": []}
        self.assertEqual(component.audit_trace(query, trace, 1), component.initial_observation(root))
        bad = [{"request": dict(row["request"]), "replies": [dict(row["replies"][0])]} for row in trace]
        bad[0]["request"]["phase"] = "next"
        bad[0]["replies"][0]["request"] = bad[0]["request"]
        with self.assertRaises(QualificationError):
            component.audit_trace(query, bad, 1)
        with self.assertRaises(QualificationError):
            component.audit_trace(query, trace[:-1], 1)

    def test_supplied_capacity_and_empty_append(self):
        full = r.encode_frontier(1 << 32, lambda start, width: (start + width) % r.Q)
        self.assertEqual(r.decode_frontier(full)[0], 1 << 32)
        self.assertEqual(r.PerfectTree([], r.toy_compression, parent_frontier=full).observe().frontier, full.hex())
        with self.assertRaisesRegex(ValueError, "capacity"):
            r.PerfectTree([0], r.toy_compression, parent_frontier=full)
        near = r.encode_frontier((1 << 32) - 1, lambda start, width: (start + width) % r.Q)
        result = r.PerfectTree([0], r.toy_compression, parent_frontier=near).observe()
        self.assertEqual(result.count, 1 << 32)
        with self.assertRaisesRegex(ValueError, "capacity"):
            r.PerfectTree([0, 1], r.toy_compression, parent_frontier=near)


if __name__ == "__main__":
    unittest.main()
