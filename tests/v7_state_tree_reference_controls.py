"""Focused structural controls; toy compression is not cryptographic evidence."""
import copy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import historical_note_tree_reference as modern
import sapling_tree_reference as sapling
from v7_state_tree_reference import Trees, verify_runtime_trace, CAPACITY


class ToyTrees(Trees):
    def __init__(self):
        super().__init__(transcript=[])

    def _compress(self, pool, level, left, right):
        kind = "sapling" if pool == "sapling" else "sinsemilla"
        mod = sapling if kind == "sapling" else modern
        key = (kind, level, left, right)
        if key not in self._values:
            value = (3 + 17 * level + 13 * left + 31 * right) % mod.Q
            self._values[key] = mod.raw_node(value).hex()
        return int.from_bytes(bytes.fromhex(self._values[key]), "little")


class TreeControls(unittest.TestCase):
    def test_wire_order_replay_boundaries_and_errors(self):
        for pool in ("sapling", "orchard", "ironwood"):
            with self.subTest(pool=pool):
                mod = sapling if pool == "sapling" else modern
                t = ToyTrees()
                empty = t.empty(pool)
                leaves = [mod.raw_node(x).hex() for x in (4, 5, 4)]
                one = t.append(pool, empty, leaves[:1])
                all_at_once = t.append(pool, empty, leaves)
                self.assertEqual(all_at_once, t.append(pool, one, leaves[1:]))
                self.assertNotEqual(all_at_once["root"], t.append(pool, empty, list(reversed(leaves[:2])))["root"])
                self.assertEqual(t.append(pool, one, []), one)
                near = t.boundary(pool, CAPACITY - 1)
                full = t.append(pool, near, leaves[:1])
                self.assertEqual(full["count"], CAPACITY)
                self.assertEqual(t.append(pool, full, []), full)
                with self.assertRaisesRegex(ValueError, "^capacity:" + pool + "$"):
                    t.append(pool, full, leaves[:1])
                with self.assertRaisesRegex(ValueError, "^capacity:" + pool + "$"):
                    t.preflight(pool, full, ["ff"])
                for field, value, code in (("count", 2, "parentCount"),
                                           ("frontier", "ff", "parentEncoding"),
                                           ("root", "00" * 32, "parentRoot")):
                    with self.assertRaisesRegex(ValueError, "^" + code + ":" + pool + "$"):
                        t.append(pool, empty | {field: value}, [])
                with self.assertRaisesRegex(ValueError, "^commitment:" + pool + "$"):
                    t.append(pool, empty, [mod.Q.to_bytes(32, "little").hex()])
                with Trees(transcript=t.export()) as replay:
                    self.assertEqual(replay.append(pool, empty, leaves), all_at_once)
                    self.assertEqual(replay.append(pool, full, []), full)
                with Trees(transcript=[]) as replay:
                    with self.assertRaisesRegex(ValueError, "missing primitive"):
                        replay.empty(pool)

    def test_modern_schedule_two_pools(self):
        t = ToyTrees()
        parent = t.empty("orchard")
        leaf = modern.raw_node(9).hex()
        orchard = t.append("orchard", parent, [leaf])
        ironwood = t.append("ironwood", parent, [leaf])
        trace = []

        def call(pool, phase, position, level, left, right):
            req = {"job": 1, "round": len(trace), "candidate": "11" * 32, "parent": "22" * 32,
                   "rawSha256": "33" * 32, "pool": pool, "phase": phase, "position": position,
                   "level": level, "left": modern.raw_node(left).hex(), "right": modern.raw_node(right).hex(),
                   "domain": modern.DOMAIN, "message": modern.compression_message(31 - level, left, right).hex()}
            value = t._compress("orchard", level, left, right)
            trace.append({"request": req, "replies": [{"request": dict(req), "result": modern.raw_node(value).hex()}]})
            return value

        empty = [modern.UNCOMMITTED]
        for level in range(32):
            empty.append(call("shared", "empty", 0, level, empty[-1], empty[-1]))
        for pool in ("orchard", "ironwood"):
            node = 9
            for level in range(32):
                node = call(pool, "next", 0, level, node, empty[level])
        ops = [("orchard", parent, [leaf], orchard), ("ironwood", parent, [leaf], ironwood)]
        kw = dict(job=1, candidate="11" * 32, parent="22" * 32, raw_sha256="33" * 32, transcript=t.export())
        self.assertTrue(verify_runtime_trace(trace, ops, **kw))
        bad = copy.deepcopy(trace)
        bad[32]["request"]["pool"] = "ironwood"
        bad[32]["replies"][0]["request"]["pool"] = "ironwood"
        with self.assertRaises(ValueError):
            verify_runtime_trace(bad, ops, **kw)

    def test_schedule_context_roles_echo_and_results(self):
        t = ToyTrees()
        tree = t.empty("sapling")
        records = t.export()
        trace = []
        node = sapling.UNCOMMITTED
        for level, record in enumerate(records):
            request = {"job": 7, "round": level, "candidate": "11" * 32, "parent": "22" * 32,
                       "rawSha256": "33" * 32, "pool": "sapling", "phase": "empty", "position": 0,
                       "level": level, "left": sapling.raw_node(node).hex(), "right": sapling.raw_node(node).hex(),
                       "domain": sapling.DOMAIN, "message": sapling.compression_message(level, node, node).hex()}
            node = int.from_bytes(bytes.fromhex(record["result"]), "little")
            trace.append({"request": request, "replies": [{"request": dict(request), "result": record["result"]}]})
        ops = [("sapling", tree, [], tree)]
        kw = dict(job=7, candidate="11" * 32, parent="22" * 32, raw_sha256="33" * 32, transcript=records)
        self.assertTrue(verify_runtime_trace(trace, ops, **kw))
        refused = [("sapling", tree | {"root": "00" * 32}, [], None)]
        self.assertTrue(verify_runtime_trace(trace, refused, failure="parentRoot:sapling", **kw))
        with self.assertRaises(ValueError):
            verify_runtime_trace(trace[:-1], refused, failure="parentRoot:sapling", **kw)
        with self.assertRaises(ValueError):
            verify_runtime_trace(trace, ops, failure="parentRoot:sapling", **kw)
        for field, value in (("phase", "next"), ("job", 8), ("round", 1), ("left", "00" * 32)):
            bad = copy.deepcopy(trace)
            bad[0]["request"][field] = value
            bad[0]["replies"][0]["request"][field] = value
            with self.assertRaises(ValueError):
                verify_runtime_trace(bad, ops, **kw)
        bad = copy.deepcopy(trace)
        bad[0]["replies"][0]["result"] = "00" * 32
        with self.assertRaises(ValueError):
            verify_runtime_trace(bad, ops, **kw)
        with self.assertRaises(ValueError):
            verify_runtime_trace(trace[:-1], ops, **kw)
        with self.assertRaises(ValueError):
            verify_runtime_trace(trace + trace[:1], ops, **kw)


if __name__ == "__main__":
    unittest.main()
