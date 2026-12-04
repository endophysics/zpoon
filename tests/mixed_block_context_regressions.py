#!/usr/bin/env python3
"""Focused regressions for retained mixed-block probe context evidence."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from mixed_block_context import _assert_continuation_session, _assert_reset_continuation_session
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


if __name__ == "__main__":
    unittest.main()
