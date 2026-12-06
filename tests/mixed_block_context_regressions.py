#!/usr/bin/env python3
"""Focused regressions for retained mixed-block probe context evidence."""
from hashlib import blake2b
from pathlib import Path
import sys
import unittest
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from mixed_block_context import _assert_continuation_session, _assert_history_trace, _assert_reset_continuation_session, _state_view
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


if __name__ == "__main__":
    unittest.main()
