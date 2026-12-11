#!/usr/bin/env python3
"""Controls for complete shielded snapshot/history comparison."""
from copy import deepcopy
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from checked_shielded_history import _require_fresh_refusal_actions
from qualification import QualificationError
from mixed_block_context import IDS
from shielded_history_evidence import compare_compatibility_cut, compare_continuation, compare_cut


class EvidenceControls(unittest.TestCase):
    def fixture(self):
        a, b = bytes([1]) * 32, bytes([2]) * 32
        def entry(value):
            text = value[::-1].hex()
            return {"key": text, "value": text}
        events = (SimpleNamespace(height=7, transaction=1, action=0, position=0, nullifier=a, cmx=b),
                  SimpleNamespace(height=7, transaction=2, action=0, position=1, nullifier=b, cmx=a))
        pool = SimpleNamespace(active=True, events=events, nullifiers={a: a, b: b},
                               anchors={b: b}, commitments=(b, a))
        cut = SimpleNamespace(height=7, pools={"orchard": pool, "ironwood": pool})
        tree = SimpleNamespace(count=2, frontier="00", root=b[::-1].hex())
        state = {"height": 7, "inactiveComponents": [], **{
            pool + suffix: value for pool in ("orchard", "ironwood")
            for suffix, value in (("LeafCount", 2), ("Frontier", "00"), ("Root", tree.root), ("ValueBalance", 0))}}
        names = ("headers", "utxos", "sproutAnchors", "sproutNullifiers", "saplingAnchors",
                 "saplingNullifiers", "historyPeaks", "prefix", "orchardAnchors", "orchardNullifiers",
                 "ironwoodAnchors", "ironwoodNullifiers")
        counts = {name: 2 if name.endswith("Nullifiers") and name.startswith(("orchard", "ironwood"))
                  else int(name.startswith(("orchard", "ironwood"))) for name in names}
        frames = [{"schemaVersion": 2, "outcome": "snapshot_begin", "state": state,
                   "storedNsmValueBalance": 0}]
        for name in names:
            if counts[name]:
                frames.append({"schemaVersion": 2, "outcome": "snapshot_page", "component": name,
                               "ordinal": 0, "entries": [entry(b)] if counts[name] == 1 else [entry(a), entry(b)]})
        frames.append({"schemaVersion": 2, "outcome": "snapshot_end", "counts": counts})
        stream = [(e.height, e.transaction, e.action, e.position, e.nullifier, e.cmx) for e in events]
        return cut, frames, {"orchard": tree, "ironwood": tree}, {"orchard": stream, "ironwood": stream}

    def test_complete_pages_source_and_generation(self):
        cut, frames, trees, streams = self.fixture()
        compare_compatibility_cut(cut, frames, trees, streams, "control")
        variants = []
        missing = deepcopy(frames); del missing[1]; variants.append(missing)
        duplicate = deepcopy(frames); duplicate.insert(1, deepcopy(duplicate[1])); variants.append(duplicate)
        surplus = deepcopy(frames); surplus[1]["entries"].append(deepcopy(surplus[1]["entries"][0])); variants.append(surplus)
        generation = deepcopy(frames); generation[0]["state"]["height"] += 1; variants.append(generation)
        source = deepcopy(frames); source[2]["entries"][0]["key"] = "03" * 32; variants.append(source)
        wrong_value = deepcopy(frames); wrong_value[2]["entries"][0]["value"] = "04" * 32; variants.append(wrong_value)
        malformed = deepcopy(frames); del malformed[2]["entries"][0]["value"]; variants.append(malformed)
        for frames in variants:
            with self.subTest(frames=frames), self.assertRaises((ValueError, QualificationError)):
                compare_compatibility_cut(cut, frames, trees, streams, "mutant")

    def test_equal_count_stream_must_keep_order_and_occurrence(self):
        cut, frames, trees, streams = self.fixture()
        for variant in (streams["orchard"][::-1], [(7, 9, 0, 0, *streams["orchard"][0][4:]),
                                                   streams["orchard"][1]]):
            with self.assertRaises((ValueError, QualificationError)):
                compare_compatibility_cut(cut, frames, trees, {**streams, "orchard": variant}, "mutant")

    def full_snapshot(self):
        cut, frames, trees, streams = self.fixture()
        identity = {"height": 7, "tip": "99" * 32, "profileSha256": "88" * 32}
        tree = trees["ironwood"]
        trees["ironwood"] = SimpleNamespace(count=0, root=tree.root, frontier="00")
        prior = cut.pools["ironwood"]
        cut.pools["ironwood"] = SimpleNamespace(active=False, events=(), nullifiers={},
                                               anchors=prior.anchors, commitments=())
        streams["ironwood"] = []
        fields = {p: {"active": cut.pools[p].active, "root": t.root, "frontier": t.frontier,
                      "leafCount": t.count, "valueBalance": 0} for p, t in trees.items()}
        counts = {name: n for name, n in frames[-1]["counts"].items() if name.startswith(("orchard", "ironwood"))}
        counts["ironwoodNullifiers"] = 0
        pages = [page for page in frames[1:-1] if page["component"] != "ironwoodNullifiers"]
        return cut, {"schemaVersion": 2, **identity, "pools": fields, "counts": counts, "pages": pages}, trees, streams, identity

    def test_exact_dormant_observation(self):
        cut, snapshot, trees, streams, identity = self.full_snapshot()
        compare_cut(cut, snapshot, trees, streams, identity, "control")
        mutations = {
            "missing anchor": lambda s: (s["pages"].pop(), s["counts"].update(ironwoodAnchors=0)),
            "extra anchor": lambda s: (s["pages"][-1]["entries"].append({"key": "03" * 32, "value": "03" * 32}),
                                        s["counts"].update(ironwoodAnchors=2)),
            "foreign anchor value": lambda s: s["pages"][-1]["entries"][0].update(value="03" * 32),
            "fabricated nullifier": lambda s: (s["pages"].append({**deepcopy(s["pages"][-1]), "component": "ironwoodNullifiers"}),
                                                s["counts"].update(ironwoodNullifiers=1)),
            "wrong root": lambda s: s["pools"]["ironwood"].update(root="03" * 32),
            "wrong frontier": lambda s: s["pools"]["ironwood"].update(frontier="01"),
            "wrong leaf count": lambda s: s["pools"]["ironwood"].update(leafCount=1),
            "foreign pool": lambda s: s["pools"].update(foreign=s["pools"].pop("ironwood")),
            "missing page": lambda s: s["pages"].pop(),
            "duplicate page": lambda s: s["pages"].append(deepcopy(s["pages"][-1])),
            "stale tip": lambda s: s.update(tip="00" * 32),
            "same-count active replacement": lambda s: s["pools"]["ironwood"].update(active=True),
        }
        for name, mutate in mutations.items():
            with self.subTest(name=name), self.assertRaises((QualificationError, ValueError)):
                altered = deepcopy(snapshot)
                mutate(altered)
                compare_cut(cut, altered, trees, streams, identity, name)

    def test_snapshot_and_coordinates_reject_coercion(self):
        cut, snapshot, trees, streams, identity = self.full_snapshot()
        for scalar in (False, 0.0, -1, 2**64):
            with self.subTest(scalar=scalar):
                for change in (
                    lambda s: s["pools"]["ironwood"].update(leafCount=scalar),
                    lambda s: s["counts"].update(ironwoodNullifiers=scalar),
                    lambda s: s["pages"][0].update(ordinal=scalar),
                ):
                    altered = deepcopy(snapshot)
                    change(altered)
                    with self.assertRaises(QualificationError):
                        compare_cut(cut, altered, trees, streams, identity, "control")
                origin = streams["orchard"]
                changed = dict(streams, orchard=[(*origin[0][:2], scalar, *origin[0][3:]), origin[1]])
                with self.assertRaisesRegex(QualificationError, "malformed event coordinates"):
                    compare_cut(cut, snapshot, trees, changed, identity, "control")

    def test_refusal_freshness_uses_owning_wire_nullifiers(self):
        stored = bytes([1]) + bytes(31)
        fresh = bytes([2]) + bytes(31)
        peer_key = bytes([3]) + bytes(31)
        peer_fresh = bytes([4]) + bytes(31)

        def bundle(pool, *keys):
            return SimpleNamespace(observation={"pool": pool, "actions": [{"nullifier": key.hex()} for key in keys]})

        for owner, peer in (("orchard", "ironwood"), ("ironwood", "orchard")):
            parent = SimpleNamespace(pools={
                owner: SimpleNamespace(nullifiers={stored: stored}),
                peer: SimpleNamespace(nullifiers={peer_key: peer_key}),
            })
            for name, keys in (("fresh beside reused", (stored, fresh)),
                               ("reversal of stored", (stored[::-1],)),
                               ("present only in peer", (peer_key,))):
                with self.subTest(pool=owner, case=name):
                    _require_fresh_refusal_actions(parent, [bundle(owner, *keys), bundle(peer, peer_fresh)], "poison")
            with self.subTest(pool=owner, case="reused with absent reversal"):
                with self.assertRaisesRegex(QualificationError, f"poison lacks fresh {owner} Actions"):
                    _require_fresh_refusal_actions(parent, [bundle(owner, stored), bundle(peer, peer_fresh)], "poison")

    def test_continuation_requires_exact_retry_and_successor_generations(self):
        _, before, _, _ = self.fixture()
        replacement, successor = deepcopy(before), deepcopy(before)
        replacement[0]["state"]["height"], successor[0]["state"]["height"] = 8, 9
        def response(name, status, snapshot, **equality):
            return {"request": {"id": IDS[name]}, "provider": "lean-staged", "status": status,
                    "beforeSnapshot": snapshot, "stateEquality": {"scheme": "State.fields", **equality}}
        poison = response("v6_poison", "refused", before, initialRetained=True)
        poison.update(kind="complete", code="combined-receipt")
        healthy = response("v6_healthy", "ok", before, initialRetained=True, installed=True)
        healthy["nextSnapshot"] = replacement
        following = response("v6_followup", "ok", replacement, consumedInstalled=True, installed=True)
        following["nextSnapshot"] = successor
        compare_continuation([poison, healthy, following], before, replacement, successor, "control")
        for variant in ([poison, healthy], [poison, following, healthy],
                        [poison, healthy, {**following, "beforeSnapshot": before}],
                        [{**poison, "nextSnapshot": replacement}, healthy, following]):
            with self.assertRaises(QualificationError):
                compare_continuation(variant, before, replacement, successor, "mutant")


if __name__ == "__main__":
    unittest.main()
