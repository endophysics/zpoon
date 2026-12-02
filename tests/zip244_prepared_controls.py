#!/usr/bin/env python3
"""Focused receipt-shape controls for compiled ZIP 244 prepared context checks."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import zip244_prepared_controls as prepared


class Zip244PreparedControls(unittest.TestCase):
    @staticmethod
    def _rows(guards: tuple[tuple[str, str], ...]) -> list[dict]:
        return [{"id": identifier, "expected": outcome, "outcome": outcome, "passed": True}
                for identifier, outcome in guards]

    def _receipt(self, context: list[dict]) -> str:
        report = {
            "aggregate": self._rows(tuple((identifier, "accepted") for identifier in prepared.SUCCESS_FIXTURES)),
            "uses": self._rows(tuple((identifier, "accepted") for identifier in prepared.PREPARED_USE_GUARDS)),
            "refusals": self._rows(tuple((identifier, "missing-authorization")
                                         for identifier in prepared.PREPARED_USE_NEGATIVE_GUARDS)),
            "context": context,
        }
        temporary = tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", delete=False)
        self.addCleanup(Path(temporary.name).unlink, missing_ok=True)
        with temporary:
            temporary.write(json.dumps({"data": prepared.GUARD_REPORT_PREFIX + json.dumps(report)}) + "\n")
        return temporary.name

    def _assert_context_rejected(self, context: list[dict], diagnostic: str) -> None:
        receipt = self._receipt(context)
        with self.assertRaisesRegex(ValueError, diagnostic):
            prepared._guard_rows(receipt, "context", prepared.CONTEXT_FIXTURES, prepared.CONTEXT_OUTCOMES)

    def test_exact_compiled_context_rows_are_accepted(self) -> None:
        receipt = self._receipt(self._rows(prepared.CONTEXT_GUARDS))
        rows = prepared._guard_rows(receipt, "context", prepared.CONTEXT_FIXTURES, prepared.CONTEXT_OUTCOMES)
        self.assertEqual(rows, self._rows(prepared.CONTEXT_GUARDS))

    def test_missing_context_record_is_rejected(self) -> None:
        self._assert_context_rejected(self._rows(prepared.CONTEXT_GUARDS[1:]), "context guard IDs")

    def test_duplicate_context_record_is_rejected(self) -> None:
        rows = self._rows(prepared.CONTEXT_GUARDS)
        rows.insert(1, rows[0])
        self._assert_context_rejected(rows, "context guard IDs")

    def test_substituted_context_record_is_rejected(self) -> None:
        rows = self._rows(prepared.CONTEXT_GUARDS)
        rows[2] = {**rows[2], "id": rows[0]["id"]}
        self._assert_context_rejected(rows, "context guard IDs")

    def test_false_context_record_is_rejected(self) -> None:
        rows = self._rows(prepared.CONTEXT_GUARDS)
        rows[3] = {**rows[3], "outcome": "accepted", "passed": False}
        self._assert_context_rejected(rows, "expected checked outcome")


if __name__ == "__main__":
    unittest.main()
