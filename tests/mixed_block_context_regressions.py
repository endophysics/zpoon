#!/usr/bin/env python3
"""Focused regressions for retained mixed-block probe context evidence."""
from copy import deepcopy
from hashlib import blake2b
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

import mixed_block_cases as fixtures
from mixed_block_context import (_assert_continuation_session, _assert_history_trace, _assert_reset_continuation_session,
                                 _assert_trace, _assert_v6_projection, _compact, _history_finalize, _state_view,
                                 _verified_note_streams, _assert_note_installation)
from historical_note_tree_reference import DEPTH, EMPTY_VECTOR_LE, Q, compression_request, encode_frontier
from mixed_block_reference import evaluate
from qualification import QualificationError


class MixedBlockContextRegressions(unittest.TestCase):
    def _rows(self):
        return [
            {"request": {"id": "mixed-block-native-combined-receipt-poison"}, "provider": "lean-staged",
             "status": "refused", "kind": "complete", "code": "combined-receipt",
             "stateEquality": {"scheme": "State.fields", "initialRetained": True}},
            {"request": {"id": "mixed-block-native-combined-receipt-healthy"}, "provider": "lean-staged",
             "status": "ok", "stateEquality": {"scheme": "State.fields", "initialRetained": True,
                                                "installed": True}},
            {"request": {"id": "mixed-block-native-combined-receipt-followup"}, "provider": "lean-staged",
             "status": "ok", "stateEquality": {"scheme": "State.fields", "consumedInstalled": True,
                                                "installed": True}},
        ]

    def test_retained_session_requires_poison_preservation_and_followup_consumption(self):
        _assert_continuation_session(self._rows())
        for index, fields in ((0, ("initialRetained",)), (1, ("initialRetained", "installed")),
                              (2, ("consumedInstalled", "installed"))):
            for field in fields:
                rows = self._rows()
                rows[index]["stateEquality"][field] = False
                with self.assertRaises(QualificationError):
                    _assert_continuation_session(rows)
        reset = self._rows()
        reset[2].update(status="refused", kind="prepare", code="parent")
        reset[2]["stateEquality"] = {"scheme": "State.fields", "consumedInstalled": False,
                                     "resetAfterHealthy": True}
        with self.assertRaises(QualificationError):
            _assert_continuation_session(reset)
        _assert_reset_continuation_session(reset)

    def test_activation_constructs_the_old_root_before_the_new_epoch_root(self):
        manifest = {"profileId": "regtest", "profileSha256": "11" * 32}

        def epoch(phase, branch, leaves, message):
            person = b"ZcashHistory" + branch.to_bytes(4, "little")
            digest = blake2b(message, digest_size=32, person=person).digest()
            request = {"job": 412, "occurrence": phase, "stage": "historyRoot", "index": leaves,
                       "personalization": person.hex(), "input": message.hex()}
            round_ = {"format": phase + 2, "branchId": branch, "request": request,
                      "replies": [{**request, "digest": digest.hex()}]}
            state = {**manifest, "tip": ("22", "33")[phase] * 32, "height": 419 + phase,
                     "history": {"branchId": branch, "leafCount": leaves, "root": digest[::-1].hex()}}
            return round_, [{"outcome": "snapshot_begin", "state": state}, {"outcome": "snapshot_end"}]

        old, before = epoch(0, 0x5437F330, 8, b"old")
        new, after = epoch(1, 0x37A5165B, 1, b"new")
        invocation = SimpleNamespace(
            stage=SimpleNamespace(manifest=manifest), request={"job": 412}, branch=0x37A5165B, history_reset=True,
            before=_state_view(before[0]["state"], manifest, "before"),
            after=_state_view(after[0]["state"], manifest, "after"))
        _assert_history_trace([old, new], invocation, before, after, "activation")
        foreign_root, _ = epoch(0, 0x5437F330, 8, b"different old")
        new_epoch_parent, _ = epoch(0, 0x37A5165B, 8, b"old")
        for trace, diagnostic in (([new, old], "ordered phase"), ([new_epoch_parent, new], "wrong epoch branch"),
                                  ([foreign_root, new], "retained phase root"), ([old], "both history roots")):
            with self.subTest(diagnostic=diagnostic), self.assertRaisesRegex(QualificationError, diagnostic):
                _assert_history_trace(trace, invocation, before, after, "activation")

    def test_v6_pool_coverage_distinguishes_omitted_bundles_and_unflagged_aliases(self):
        ironwood = fixtures._v6_component([fixtures._v6_action(0x71)], tag=0x70, flags=1, balance=11, proof=b"\xa5")
        raw = fixtures._block([fixtures._effective_v2(6, 2), fixtures._v6()[:-1] + ironwood])
        reference = evaluate(fixtures._request("context-ironwood-only", raw))
        formats = ("effective-v2", "v6")
        coverage = ((0, 0, 0, 1),)
        _assert_v6_projection(reference, formats, coverage, "ironwood-only")
        for field in ("orchard", "ironwood"):
            altered = deepcopy(reference)
            transaction = altered["block"]["transactions"][1]
            if field == "orchard":
                transaction[field] = {"actions": []}
            else:
                del transaction[field]
            with self.subTest(field=field), self.assertRaisesRegex(QualificationError, f"DTO 1 {field} projection differs"):
                _assert_v6_projection(altered, formats, coverage, "ironwood-only")

    def test_foreign_history_echo_cannot_pass_truthful_trace(self):
        request = {"job": 83_720, "occurrence": 0, "stage": "historyRoot", "index": 1,
                   "personalization": (b"ZcashHistory" + (0x37A5165B).to_bytes(4, "little")).hex(),
                   "input": "ab" * 32}
        digest = blake2b(bytes.fromhex(request["input"]), digest_size=32,
                         person=bytes.fromhex(request["personalization"])).hexdigest()
        _assert_trace([{"requests": [request], "replies": [{**request, "digest": digest}]}], "honest")
        with self.assertRaisesRegex(QualificationError, "exact echo"):
            _assert_trace([{"requests": [request], "replies": [{**request, "job": 83_721, "digest": digest}]}],
                          "foreign")

    def test_native_history_poison_changes_only_the_result_not_its_echoed_job(self):
        digest = "12" * 32
        job = {"kind": 9, "history": {"branchId": 0x37A5165B, "root": digest}}
        returned = {"branchId": 0x37A5165B, "root": digest, "leafCount": 5}
        frame = {"command": "finalize", "receipts": [{"job": job, "history": returned}]}
        with TemporaryDirectory() as work:
            output = Path(work)
            original = output / "original.jsonl"
            original.write_text(json.dumps(frame) + "\n")
            for field, value in (("branchId", 0x37A5165A), ("root", "02" + digest[2:])):
                with self.subTest(field=field):
                    observed = _history_finalize(output, SimpleNamespace(finalize=original), field, field=field)
                    expected = deepcopy(frame)
                    expected["receipts"][0]["history"][field] = value
                    self.assertEqual(json.loads(observed.read_text()), expected)
            self.assertEqual(json.loads(original.read_text()), frame)

    def test_v5_compact_reader_rejects_noncanonical_wire(self):
        self.assertEqual(_compact(b"\xfd\xfd\x00", 0, "canonical"), (253, 3))
        with self.assertRaisesRegex(QualificationError, "noncanonical"):
            _compact(b"\xfd\xfc\x00", 0, "noncanonical")

    def test_verified_note_sites_reject_same_count_donors_and_missing_slots(self):
        orchard_a, orchard_b, ironwood = (f"{value:02x}" + "00" * 31 for value in (1, 2, 3))
        def receipt(kind, pool, *leaves):
            return {"job": {"kind": kind, "txIndex": 1}, "ok": True, "code": "ok",
                    "proofs": 1, "bindingSignatures": 1, "spendSignatures": len(leaves),
                    "actionAuthorization": {"source": "zebra-halo2-item-input", "pool": pool, "format": 6,
                        "revision": "postNu63", "actions": [
                            {"ordinal": i, "cmx": leaf, "instance": ["00" * 32] * 6 + [leaf]}
                            for i, leaf in enumerate(leaves)]}}
        def bundle(*leaves):
            return {"actions": [{"commitment": bytes.fromhex(leaf)[::-1].hex()} for leaf in leaves]}
        block = {"transactions": [{"version": 6}, {"version": 6,
                    "orchard": bundle(orchard_a, orchard_b), "ironwood": bundle(ironwood)}]}
        good = [receipt(11, "orchard", orchard_a, orchard_b), receipt(15, "ironwood", ironwood)]
        streams = _verified_note_streams(block, good, "mixed")
        self.assertEqual([(r["transactionOrdinal"], r["actionOrdinal"], r["cmxLE"]) for r in streams["orchard"]],
                         [(1, 0, orchard_a), (1, 1, orchard_b)])
        self.assertEqual([r["cmxLE"] for r in streams["ironwood"]], [ironwood])
        altered_instance = deepcopy(good)
        altered_instance[0]["actionAuthorization"]["actions"][1]["instance"][6] = ironwood
        for rows, diagnostic in (
            (good[:1], "missing verifier receipt"),
            ([receipt(11, "orchard", orchard_b, orchard_a), good[1]], "cmx"),
            ([good[0], receipt(15, "ironwood", orchard_a)], "cmx"),
            ([receipt(11, "orchard", orchard_a), good[1]], "spendSignatures"),
            (altered_instance, "instance cmx differs"),
        ):
            with self.subTest(diagnostic=diagnostic), self.assertRaisesRegex(QualificationError, diagnostic):
                _verified_note_streams(block, rows, "mixed")



class NoteScheduleRegressions(unittest.TestCase):
    def test_independent_emitter_and_corrected_echo_role_mutation(self):
        # Complete interval geometry supplies the emitter, not the checker.
        def digest(level, left, right):
            return (17 + level * 101 + left * 13 + right * 29) % Q
        empty = [2]
        for level in range(DEPTH):
            empty.append(digest(level, empty[-1], empty[-1]))
        def wire(value):
            return value.to_bytes(32, "little").hex()
        def display(value):
            return bytes.fromhex(wire(value))[::-1].hex()
        for version, parents, added in (
            (5, {"orchard": [], "ironwood": None}, {"orchard": [7], "ironwood": []}),
            (6, {"orchard": [7, 7], "ironwood": [7]}, {"orchard": [7, 7], "ironwood": [7]}),
            (6, {"orchard": [3, 5, 9], "ironwood": None}, {"orchard": [11], "ironwood": [13]}),
            (6, {"orchard": [3], "ironwood": [5, 6]}, {"orchard": [], "ironwood": []}),
            (5, {"orchard": None, "ironwood": None}, {"orchard": [], "ironwood": []}),
        ):
            with self.subTest(version=version, parents=parents, added=added):
                block = {"hash": "11" * 32, "parentHash": "22" * 32, "rawSha256": "33" * 32,
                         "transactions": []}
                trace, before, after, receipts = [], {}, {}, []
                def emit(pool, phase, position, level, left, right):
                    request = compression_request(31 - level, left, right, job=1, round=len(trace),
                        candidate=block["hash"], parent=block["parentHash"], raw_sha256=block["rawSha256"],
                        pool=pool, phase=phase, position=position)
                    result = digest(level, left, right)
                    trace.append({"request": request, "replies": [{"request": dict(request), "result": wire(result)}]})
                    return result
                if parents["orchard"] is not None or any(added.values()):
                    for level in range(DEPTH):
                        emit("shared", "empty", 0, level, empty[level], empty[level])
                tx = {"version": version}
                for pool, kind in (("orchard", 11), ("ironwood", 15)):
                    parent = parents[pool]
                    if parent is None and not added[pool]:
                        continue
                    old = parent or []
                    leaves = old + added[pool]
                    def node(start, width, values):
                        if start >= len(values):
                            return empty[width.bit_length() - 1]
                        if width == 1:
                            return values[start]
                        half = width // 2
                        return digest(half.bit_length() - 1, node(start, half, values),
                                      node(start + half, half, values))
                    def state(values):
                        return {pool + "Root": display(node(0, 1 << DEPTH, values)),
                                pool + "Frontier": encode_frontier(len(values),
                                    lambda start, width: node(start, width, values), DEPTH).hex(),
                                pool + "LeafCount": len(values)}
                    def emit_root(values, phase):
                        if not values:
                            return
                        pos = len(values) - 1
                        current = values[pos]
                        for level in range(DEPTH):
                            width = 1 << level
                            start = pos // width * width
                            if start & width:
                                current = emit(pool, phase, pos, level, node(start - width, width, values), current)
                            else:
                                current = emit(pool, phase, pos, level, current, empty[level])
                    if parent is not None:
                        before.update(state(old))
                    after.update(state(leaves))
                    emit_root(old, "parent")
                    for pos in range(len(old), len(leaves)):
                        for level in range(DEPTH):
                            width = 1 << level
                            if not pos or pos % (2 * width):
                                break
                            emit(pool, "append", pos, level, node(pos - 2 * width, width, leaves),
                                 node(pos - width, width, leaves))
                    if added[pool]:
                        emit_root(leaves, "next")
                        tx[pool] = {"actions": [{"commitment": display(value)} for value in added[pool]]}
                        receipts.append({"job": {"kind": kind, "txIndex": 0}, "ok": True, "code": "ok",
                            "proofs": 1, "bindingSignatures": 1, "spendSignatures": len(added[pool]),
                            "actionAuthorization": {"source": "zebra-halo2-item-input", "pool": pool,
                                "format": version, "revision": "test", "actions": [
                                    {"ordinal": i, "cmx": wire(value), "instance": [None] * 6 + [wire(value)]}
                                    for i, value in enumerate(added[pool])]}})
                block["transactions"].append(tx)
                with patch.dict(EMPTY_VECTOR_LE, {DEPTH: wire(empty[-1])}):
                    _assert_note_installation(block, receipts, before, after, trace, "emitter")
                    if len(trace) > DEPTH:
                        mutated = deepcopy(trace)
                        mutated[DEPTH]["request"]["phase"] = "append"
                        mutated[DEPTH]["replies"][0]["request"] = dict(mutated[DEPTH]["request"])
                        with self.assertRaisesRegex(QualificationError, "schedule occurrence"):
                            _assert_note_installation(block, receipts, before, after, mutated, "mutated emitter")

if __name__ == "__main__":
    unittest.main()
