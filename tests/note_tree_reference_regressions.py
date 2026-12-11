"""Run from the worktree root: python3 -m tests.note_tree_reference_regressions."""

import json
import os
from pathlib import Path
import sys
import tarfile
from dataclasses import replace
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from historical_note_tree_qualification import (
    NATIVE_IDS, check_native_inventory, native_inventory_controls,
)
from historical_note_tree_reference import NativeCase

from tools.historical_note_tree_reference import (
    DEPTH, Q, PerfectTree, compression_message, decode_frontier, encode_frontier,
    message_controls, message_control_outputs, native_cases, raw_node, small_cases,
    toy_compression,
)


class NoteTreeReference(unittest.TestCase):
    def test_completed_intervals_and_sdk_parity(self):
        even_tip = PerfectTree((9, 8, 7), toy_compression, depth=2).observe()
        odd_tip = PerfectTree((9, 8, 7, 6), toy_compression, depth=2).observe()
        left_half = raw_node(toy_compression(1, 9, 8))
        self.assertEqual(bytes.fromhex(even_tip.frontier),
                         b"\x01\x02" + b"\x00" * 7 + raw_node(7) + b"\x00\x01" + left_half)
        self.assertEqual(bytes.fromhex(odd_tip.frontier),
                         b"\x01\x03" + b"\x00" * 7 + raw_node(7) + b"\x01" + raw_node(6) + b"\x01" + left_half)

    def test_model_exception_and_order(self):
        before = PerfectTree((0, 2), toy_compression, depth=2)
        after = PerfectTree((2, 0), toy_compression, depth=2)
        self.assertEqual(before.layers(), ((3351,), (0, 108), (0, 2, 2, 2)))
        self.assertNotEqual(before.observe().root, after.observe().root)
        self.assertNotEqual(PerfectTree((2,), toy_compression, depth=2).observe().frontier, "00")
        self.assertEqual(PerfectTree((2,), toy_compression, depth=2).observe().root,
                         PerfectTree((), toy_compression, depth=2).observe().root)

    def test_bounded_append_partitions_have_the_same_prefix_observations(self):
        for case in small_cases():
            previous = b"\x00"
            for batch, expected in zip(case.batches, case.expected, strict=True):
                observed = PerfectTree(batch, toy_compression, depth=case.depth,
                                       parent_frontier=previous).observe()
                if observed != expected:
                    self.fail((case, batch, observed))
                previous = bytes.fromhex(observed.frontier)

    def test_full_depth_boundary_and_exact_decode(self):
        capacity = 1 << DEPTH
        uniform = PerfectTree((), toy_compression)
        parent = encode_frontier(capacity - 1, lambda _, width: uniform.empty(width), DEPTH)
        full = PerfectTree((42,), toy_compression, parent_frontier=parent).observe()
        self.assertEqual((full.count, full.position), (capacity, capacity - 1))
        serialized = bytes.fromhex(full.frontier)
        self.assertEqual(PerfectTree((), toy_compression, parent_frontier=serialized).observe(), full)
        with self.assertRaisesRegex(ValueError, "capacity"):
            PerfectTree((42,), toy_compression, parent_frontier=serialized)
        for malformed in (b"", b"\x00\x00", serialized[:-1], serialized + b"\x00",
                          serialized[:41] + b"\x00" + serialized[42:],
                          serialized[:9] + Q.to_bytes(32, "little") + serialized[41:]):
            with self.subTest(malformed=malformed[:43].hex()), self.assertRaises(ValueError):
                decode_frontier(malformed)

    def test_message_boundaries_and_negative_controls(self):
        # Set bit 254 in both canonical children; the message has no spare bits.
        message = compression_message(0, 1 << 254, (1 << 254) + 1)
        self.assertEqual(message, b"\x1f" + b"\x00" * 32 + b"\x03" + b"\x00" * 30 + b"\x80")
        self.assertEqual(len(message_controls()["per-field-padding"][1]), 66)
        self.assertEqual(len(set(message_control_outputs().values())), 5)

    def test_self_agreeing_junk_inventory_is_rejected(self):
        rows = [NativeCase(id, "raw-component", {}, {"value": 1}, {"value": 1}, ({"junk": 1},))
                for id in sorted(NATIVE_IDS)]
        with self.assertRaisesRegex(ValueError, "primitive/empty-level-0: wrong scope"):
            check_native_inventory(rows)

    def test_retained_native_semantic_identity_controls(self):
        archive = Path(__file__).resolve().parents[1] / "artifacts/note-tree/review/reviewed-component.tar.gz"
        if not archive.exists():
            self.skipTest("immutable reviewed component archive not present")
        with tarfile.open(archive) as source:
            stream = source.extractfile("production-observations.jsonl")
            rows = [NativeCase(**json.loads(line)) for line in stream]
        check_native_inventory(rows)
        for name, poisoned, obligation in native_inventory_controls(rows):
            with self.subTest(control=name), self.assertRaisesRegex(ValueError, obligation):
                check_native_inventory(poisoned)
        empty = next(row for row in rows if row.id == "sequence/0")
        relabelled = [replace(empty, id=row.id, scope=row.scope, source=row.source) for row in rows]
        with self.assertRaisesRegex(ValueError, "primitive/empty-level-0: wrong frozen request"):
            check_native_inventory(relabelled)

        for index, row in enumerate(rows):
            with self.subTest(omitted=row.id), self.assertRaisesRegex(ValueError, "wrong native note-tree case inventory"):
                check_native_inventory(rows[:index] + rows[index + 1:])
            donor = rows[(index + 1) % len(rows)]
            with self.subTest(duplicated=row.id), self.assertRaisesRegex(ValueError, "wrong native note-tree case inventory"):
                check_native_inventory(rows[:index] + [donor] + rows[index + 1:])
        for index, row in enumerate(rows):
            donor = rows[(index + 1) % len(rows)]
            for field in ("request", "expected", "actual", "trace", "scope", "source"):
                value = getattr(donor, field)
                if value == getattr(row, field):
                    continue
                poisoned = rows[:index] + [replace(row, **{field: value})] + rows[index + 1:]
                with self.subTest(id=row.id, field=field), self.assertRaises(ValueError):
                    check_native_inventory(poisoned)

    @unittest.skipUnless(os.environ.get("NOTE_TREE_NATIVE"), "set NOTE_TREE_NATIVE to the scoped native executable")
    def test_selected_native_comparisons(self):
        cases = {case.id: case for case in native_cases(os.environ["NOTE_TREE_NATIVE"])}
        check_native_inventory(list(cases.values()))
        for case in cases.values():
            with self.subTest(id=case.id):
                self.assertTrue(case.agrees(), (case.expected, case.actual))
        self.assertEqual(cases["sequence/9"].actual, cases["sequence/3-then-6"].actual)
        self.assertEqual(cases["sequence/3"].actual, cases["sequence/no-append"].actual)
        self.assertNotEqual(cases["sequence/2"].actual["root"], cases["sequence/swapped"].actual["root"])
        changed = cases["supplied/changed-same-count-node"].actual
        self.assertEqual(changed["count"], cases["sequence/3"].actual["count"])
        self.assertNotEqual(changed["root"], cases["sequence/3"].actual["root"])
        self.assertEqual(cases["supplied/last-append"].actual, cases["supplied/full-empty-append"].actual)


if __name__ == "__main__":
    unittest.main()
