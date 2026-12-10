#!/usr/bin/env python3
"""Abstract source-model controls; these do not verify proofs or block admission."""
import importlib.util
from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import shielded_history_reference as model
from v6_reference import source_block
spec = importlib.util.spec_from_file_location("action_fixture_builders", ROOT / "tests/orchard_action_reference.py")
fixtures = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixtures)
action, component, transaction, coinbase_input, le = (
    fixtures.action, fixtures.component, fixtures.transaction, fixtures.coinbase_input, fixtures.le)

PROFILE = json.loads((ROOT / "profiles/configured-regtest-nu63.json").read_bytes())
EMPTY = bytes(32)
INITIAL = {pool: EMPTY for pool in model.POOLS}


def root(pool, commitments):
    # Deliberately abstract; no claim about deployed note-tree compression.
    return sha256(pool.encode() + b"".join(commitments)).digest() if commitments else EMPTY


def new_history():
    return model.History(PROFILE, root_name="test-sha256-symbolic", root=root, initial_roots=INITIAL)


def advance(history, height):
    empty = source_block([])
    while history.tip.height < height:
        history.append(empty)


def bundle(*rows, anchor=EMPTY, flags=3):
    return component(list(rows), anchor=anchor, flags=flags, proof_length=1)


def block(*transactions):
    return source_block(list(transactions))


class FiniteHistory(unittest.TestCase):
    def test_base_activation_and_repeated_roots(self):
        h = new_history()
        for p in model.POOLS:
            s = h.tip.pools[p]
            self.assertFalse(s.active)
            self.assertEqual(dict(s.nullifiers), {})
            self.assertEqual(dict(s.anchors), {EMPTY: EMPTY})
            self.assertEqual(s.commitments, ())
        with self.assertRaisesRegex(ValueError, "initial root disagreement"):
            model.History(PROFILE, root_name="bad", root=root, initial_roots={"orchard": le(1), "ironwood": EMPTY})
        advance(h, 107)
        self.assertFalse(h.tip.pools["orchard"].active)
        advance(h, 108)
        self.assertTrue(h.tip.pools["orchard"].active)
        self.assertFalse(h.tip.pools["ironwood"].active)
        advance(h, 109)
        s = h.tip.pools["orchard"]
        self.assertEqual([r.height for r in s.registrations], [0, 108, 109])
        self.assertEqual(dict(s.anchors), {EMPTY: EMPTY})
        self.assertEqual(s.root, EMPTY)

    def test_exact_events_spans_multiplicity_and_namespaces(self):
        h = new_history()
        advance(h, 419)
        a, b, c = action(nullifier=le(2), cmx=le(9)), action(nullifier=le(3), cmx=le(9)), action(nullifier=le(4), cmx=le(8))
        tx0 = transaction(6, 420, bundle(a, b, flags=2), bundle(a, flags=1), inputs=[coinbase_input(420)])
        tx1 = transaction(5, 420, bundle(c, flags=1))
        raw = block(tx0, tx1)
        cut = h.append(raw)
        o, i = cut.pools["orchard"], cut.pools["ironwood"]
        self.assertEqual(dict(o.nullifiers), {le(n): le(n) for n in (2, 3, 4)})
        self.assertEqual(dict(i.nullifiers), {le(2): le(2)})
        self.assertEqual(o.commitments, (le(9), le(9), le(8)))
        self.assertEqual([(e.height, e.transaction, e.action, e.position) for e in o.events],
                         [(420, 0, 0, 0), (420, 0, 1, 1), (420, 1, 0, 2)])
        self.assertEqual(i.events[0].position, 0)
        for e in (*o.events, *i.events):
            self.assertEqual(raw[slice(*e.nullifier_span)], e.nullifier)
            self.assertEqual(raw[slice(*e.cmx_span)], e.cmx)
            self.assertTrue(e.transaction_span[0] <= e.bundle_span[0] <= e.action_span[0])
            self.assertTrue(e.action_span[1] <= e.bundle_span[1] <= e.transaction_span[1])
            self.assertEqual(h.blocks[e.block_index], raw)
        self.assertNotEqual(o.events[0].action_span, i.events[0].action_span)
        self.assertEqual(h.cuts[419].pools["orchard"].commitments, ())

    def test_duplicate_rejection_and_continuation(self):
        h = new_history()
        advance(h, 419)
        a, b = action(nullifier=le(1)), action(nullifier=le(2))
        parent = h.tip
        candidates = [
            block(transaction(6, 420, bundle(a, a))),
            block(transaction(6, 420, bundle(a), inputs=[coinbase_input(420)]), transaction(6, 420, bundle(a))),
        ]
        for raw in candidates:
            with self.assertRaisesRegex(model.Refusal, "duplicate nullifier"):
                h.append(raw)
            self.assertIs(h.tip, parent)
            self.assertEqual(len(h.blocks), 419)
        h.append(block(transaction(6, 420, bundle(a))))
        parent = h.tip
        with self.assertRaisesRegex(model.Refusal, "duplicate nullifier"):
            h.append(block(transaction(6, 420, bundle(b, a))))
        self.assertIs(h.tip, parent)
        result = h.append(block(transaction(6, 420, bundle(b))))
        self.assertEqual(dict(result.pools["orchard"].nullifiers), {le(1): le(1), le(2): le(2)})
        self.assertEqual(len(result.pools["orchard"].events), 2)

    def test_owning_parent_anchor_and_prior_roots(self):
        h = new_history()
        advance(h, 419)
        a = action(nullifier=le(1), cmx=le(8))
        h.append(block(transaction(6, 420, bundle(a))))
        orchard_root = h.tip.pools["orchard"].root
        self.assertNotEqual(orchard_root, EMPTY)
        parent = h.tip
        with self.assertRaisesRegex(model.Refusal, "unknown parent anchor"):
            h.append(block(transaction(6, 420, ironwood=bundle(action(nullifier=le(2)), anchor=orchard_root))))
        self.assertIs(h.tip, parent)
        partial = root("orchard", (le(8), le(7)))
        with self.assertRaisesRegex(model.Refusal, "unknown parent anchor"):
            h.append(block(transaction(6, 420, bundle(action(nullifier=le(2), cmx=le(7)))),
                           transaction(6, 420, bundle(action(nullifier=le(3)), anchor=partial))))
        self.assertIs(h.tip, parent)
        h.append(block(transaction(6, 420, bundle(action(nullifier=le(2)), anchor=EMPTY),
                                   bundle(action(nullifier=le(1)), anchor=EMPTY))))
        self.assertIn(orchard_root, h.tip.pools["orchard"].anchors)
        h.append(block(transaction(6, 420, bundle(action(nullifier=le(3)), anchor=orchard_root))))
        self.assertIn(EMPTY, h.tip.pools["orchard"].anchors)
        self.assertIn(EMPTY, h.tip.pools["ironwood"].anchors)

    def test_exact_map_and_sequence_distinguish_substitutions(self):
        h = new_history()
        advance(h, 419)
        first = action(nullifier=le(1), cmx=le(10))
        second = action(nullifier=le(2), cmx=le(11))
        third = action(nullifier=le(3), cmx=le(12))
        h.append(block(transaction(6, 420, bundle(first, second)),
                       transaction(6, 420, bundle(third))))
        state = h.tip.pools["orchard"]
        expected = {le(n): le(n) for n in (1, 2, 3)}
        self.assertEqual(dict(state.nullifiers), expected)
        self.assertEqual(state.commitments, (le(10), le(11), le(12)))
        self.assertEqual(dict(state.anchors), {EMPTY: EMPTY, state.root: state.root})
        observed = {
            "nullifiers": tuple(reversed(tuple(expected.items()))),
            "commitments": (le(10), le(11), le(12)),
            "anchors": ((EMPTY, EMPTY), (state.root, state.root)),
        }
        model.compare_inventory(state, **observed)
        for field, variants in {
            "nullifiers": (
                ((le(1), le(1)), (le(2), le(2))),
                (*expected.items(), (le(4), le(4))),
                tuple((expected | {le(2): le(4)}).items()),
                ((le(1), le(1)), (le(2), le(2)), (le(4), le(4))),
                (*expected.items(), (le(2), le(2))),
            ),
            "commitments": ((le(11), le(10), le(12)), (le(11), le(12)),
                            (le(10), le(11)), (le(10), le(11), le(13))),
            "anchors": (((EMPTY, EMPTY),), ((EMPTY, EMPTY), (state.root, EMPTY)),
                        (*observed["anchors"], (le(5), le(5))), (*observed["anchors"], (EMPTY, EMPTY))),
        }.items():
            for altered in variants:
                with self.subTest(field=field, altered=altered), self.assertRaisesRegex(ValueError, field):
                    model.compare_inventory(state, **(observed | {field: altered}))

    def test_activation_preserves_previous_pool_history_and_occurrence_identity(self):
        h = new_history()
        advance(h, 411)
        prior = block(transaction(5, 412, bundle(action(nullifier=le(6), cmx=le(7)))))
        h.append(prior)
        advance(h, 419)
        old = h.tip.pools["orchard"]
        self.assertFalse(h.tip.pools["ironwood"].active)
        h.append(block(transaction(6, 420, ironwood=bundle(action(nullifier=le(6), cmx=le(7))))))
        self.assertEqual(h.tip.pools["orchard"].events, old.events)
        self.assertEqual(h.tip.pools["orchard"].commitments, old.commitments)
        self.assertIn(old.root, h.tip.pools["orchard"].anchors)
        self.assertEqual(h.tip.pools["ironwood"].events[0].position, 0)
        other = new_history()
        advance(other, 411)
        other.append(block(transaction(5, 412, bundle(action(nullifier=le(6), cmx=le(8))))))
        advance(other, 420)
        self.assertEqual(len(h.tip.pools["orchard"].events), len(other.tip.pools["orchard"].events))
        self.assertNotEqual(h.tip.pools["orchard"].events, other.tip.pools["orchard"].events)
        self.assertNotEqual(h.blocks[411], other.blocks[411])

    def test_inactive_and_full_history_replay(self):
        h = new_history()
        with self.assertRaisesRegex(model.Refusal, "inactive pool"):
            h.append(block(transaction(6, 420, ironwood=bundle(action()))))
        self.assertEqual(h.tip.height, 0)
        advance(h, 419)
        h.append(block(transaction(5, 420, bundle(action(nullifier=le(7))))))
        h.append(block(transaction(6, 420, ironwood=bundle(action(nullifier=le(8))))))
        copy = model.replay(h.blocks, PROFILE, root_name="test-sha256-symbolic", root=root, initial_roots=INITIAL)
        self.assertEqual(copy.tip, h.tip)
        self.assertEqual(copy.tip.pools["orchard"].events[0].height, 420)
        self.assertEqual(copy.tip.pools["ironwood"].events[0].height, 421)
        self.assertNotEqual(copy.tip.pools["orchard"].root, copy.tip.pools["ironwood"].root)


if __name__ == "__main__":
    unittest.main()
