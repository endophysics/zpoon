#!/usr/bin/env python3
"""Run the in-process omission harness and the recorded receipt rehearsal."""
from __future__ import annotations

from io import StringIO
from contextlib import redirect_stdout
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tests"))


class OmissionRehearsalControls(unittest.TestCase):
    def test_fast_harness_reducer_flow_passes(self):
        import orchard_action_omission_fast_harness
        buffer = StringIO()
        with redirect_stdout(buffer):
            self.assertEqual(orchard_action_omission_fast_harness.main(), 0)
        self.assertIn("LOCAL HARNESS PASS", buffer.getvalue())

    def test_real_data_rehearsal_derives_all_expectations(self):
        import orchard_action_omission_receipt_rehearsal
        buffer = StringIO()
        with redirect_stdout(buffer):
            self.assertEqual(orchard_action_omission_receipt_rehearsal.main(), 0)
        text = buffer.getvalue()
        self.assertIn("REAL-DATA REHEARSAL PASS", text)
        self.assertIn("weak-checker weakness demonstrated on 7", text)


if __name__ == "__main__":
    unittest.main()
