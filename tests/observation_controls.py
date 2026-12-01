#!/usr/bin/env python3
"""Reject stale exact-input observations and suppressed required executions."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from execution import CONTROL_GATES, InvalidObservation, control_stage, scenario_receipts
from observations import fresh_pass, identity, seal_row, write_report


class ObservationControls(unittest.TestCase):
    def setUp(self):
        self.directory = self.enterContext(tempfile.TemporaryDirectory())
        self.root = Path(self.directory)
        self.worker = self.root / "worker"
        self.worker.write_bytes(b"selected worker bytes")
        self.input = self.root / "controls.index.jsonl"
        self.input.write_bytes(b'{"name":"negative-fixture"}\n')
        self.result = self.root / "native-result.json"
        self.result.write_bytes(b'{"executions":2,"failures":0}\n')
        self.binding = {"contract": "contract-a", "source": "source-a", "toolchains": {"lean": "pinned"}}

    def observation(self, *, n=2, code=0, failure=None):
        return seal_row("test", **self.binding, executables=[identity(self.worker)], inputs=[identity(self.input)],
                        receipt=identity(self.result), command=[str(self.worker)], executions=n, exit_code=code, failure=failure)

    def test_zero_native_work_and_missing_native_prerequisite_are_not_success(self):
        self.assertEqual("failed", self.observation(n=0)["status"])
        self.assertEqual("blocked", self.observation(n=0, code=None, failure="adapter not supplied")["status"])
        case = {"id": "scenario:receipt-rejection", "required_families": ["genuine", "reject-wrong-context"]}
        with self.assertRaisesRegex(InvalidObservation, "reject-wrong-context"):
            scenario_receipts([case], {"genuine": 10})

    def test_full_report_cannot_suppress_a_selected_scenario(self):
        with self.assertRaisesRegex(ValueError, "every required lane"):
            write_report(self.root / "result.json", ["test", "required-native"], [self.observation()])

    def test_missing_mandatory_gate_is_blocked_even_without_native_history_change(self):
        work = self.root / "suppressed-gate"
        work.mkdir()
        row = control_stage(self.root, work, "catalog-integrity", control_scenarios={}, runner=self.worker,
                            assets=None, archives=None, prerequisite=None, contract="contract-a", source="source-a",
                            toolchains={"lean": "pinned"})
        self.assertEqual("blocked", row["status"])
        self.assertIn("required control scenario is absent", row["failure"])
        self.assertEqual({
            "catalog-integrity", "lean-integrity", "historical-retention", "linux-supervisor", "mainnet-preflight-fixtures",
            "historical-adversarial", "legacy-v1-byte-component",
            "legacy-v1-block-framing-component", "effective-v2-sprout-component",
            "v3-overwinter-sprout-component", "v4-sapling-component",
            "historical-legacy-identity",
            "historical-v3-signature-digest",
        }, set(CONTROL_GATES))

    def test_original_identity_is_checked_not_rebound(self):
        previous = self.observation()
        self.assertTrue(fresh_pass(previous, **self.binding))
        self.worker.write_bytes(b"updated bytes")
        self.assertFalse(fresh_pass(previous, **self.binding))
        self.worker.write_bytes(b"selected worker bytes")
        self.input.write_bytes(b'{}\n')
        self.assertFalse(fresh_pass(previous, **self.binding))
        self.input.write_bytes(b'{"name":"negative-fixture"}\n')
        self.assertFalse(fresh_pass(previous, **{**self.binding, "source": "source-b"}))
        self.result.write_bytes(b'{"executions":0,"failures":0}\n')
        self.assertFalse(fresh_pass(previous, **self.binding))


if __name__ == "__main__":
    unittest.main()
