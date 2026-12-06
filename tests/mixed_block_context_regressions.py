#!/usr/bin/env python3
"""Focused regressions for retained mixed-block probe context evidence."""
from copy import deepcopy
from hashlib import blake2b
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

import mixed_block_cases as fixtures
from mixed_block_context import (_assert_continuation_session, _assert_history_trace, _assert_reset_continuation_session,
                                 _assert_trace, _assert_v6_projection, _compact, _history_finalize, _state_view)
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


if __name__ == "__main__":
    unittest.main()
