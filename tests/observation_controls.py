#!/usr/bin/env python3
"""Reject stale exact-input observations and suppressed required executions."""
from pathlib import Path
import json
import sys
import tempfile
import unittest
from copy import deepcopy
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from execution import CONTROL_GATES, InvalidObservation, control_stage, scenario_receipts
import historical_v3_signature_digest as zip143
import nu8_capability_qualification as nu8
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
        for gate in CONTROL_GATES:
            with self.subTest(gate=gate):
                work = self.root / gate
                work.mkdir()
                row = control_stage(self.root, work, gate, control_scenarios={}, runner=self.worker,
                                    assets=None, archives=None, prerequisite=None, contract="contract-a", source="source-a",
                                    toolchains={"lean": "pinned"})
                self.assertEqual("blocked", row["status"])
                self.assertIn("required control scenario is absent", row["failure"])

    def test_nu8_summary_rejects_case_deletion_and_same_count_duplication(self):
        cases = [{"id": id, "family": family, "outcome": "passed", "executions": 1}
                 for id, family in nu8.CASE_FAMILIES.items()]
        families = {family: sum(row["family"] == family for row in cases) for family in nu8.FAMILIES}
        nu8.require_inventory(cases, families)
        victim = next(index for index, row in enumerate(cases) if row["id"] == "raw-at-malformed")
        incomplete = cases[:victim] + cases[victim + 1:]
        repeated = next(row for row in incomplete if row["id"] == "raw-below-malformed")
        for mutant in (incomplete, [*incomplete, repeated]):
            with self.assertRaisesRegex(ValueError, "mandatory case IDs"):
                nu8.require_inventory(mutant, families)

    def test_nu8_summary_rejects_absent_required_lane(self):
        with self.assertRaisesRegex(ValueError, "every required lane"):
            write_report(self.root / "result.json", ["test", nu8.GATE], [self.observation()])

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

    def test_zip143_comparison_controls_reject_isolated_changes(self):
        lean, native = self.zip143_baseline()
        controls = zip143._isolated_comparison_controls(lean, native)
        self.assertEqual({
            "lean-returned-digest-only", "lean-final-trace-digest-only",
            "lean-component-message-only", "lean-component-personalization-only",
            "native-digest-only", "native-context-only", "native-serialization-only",
        }, {item["id"] for item in controls})

    def test_zip143_controls_fail_if_returned_digest_is_not_compared(self):
        lean, native = self.zip143_baseline()
        validate = zip143.validate_lean_digest

        def ignores_returned_digest(actual, expected, label):
            altered = deepcopy(actual)
            altered["result"]["digest"] = expected["result"]["digest"]
            validate(altered, expected, label)

        with patch.object(zip143, "validate_lean_digest", ignores_returned_digest):
            with self.assertRaisesRegex(ValueError, "lean-returned-digest-only: comparator accepted"):
                zip143._isolated_comparison_controls(lean, native)

    @staticmethod
    def zip143_baseline():
        root = Path(__file__).resolve().parents[1]
        case = next(row for row in zip143.fixed.qualification_cases(root) if row["id"] == "mode-all")
        lean = zip143._digest_expected(case, 7)
        native = zip143._native_expected(case)
        return ({"case": case["id"], "actual": deepcopy(lean), "expected": lean},
                {"case": case["id"], "observation": deepcopy(native), "expected": native})


class PortableZip143Coverage(unittest.TestCase):
    def setUp(self):
        source = Path(__file__).resolve().parents[1] / zip143.fixed.PORTABLE_VECTOR
        self.vectors = json.loads(source.read_bytes())

    def test_portable_modes_cannot_be_removed_or_relabeled(self):
        omitted = deepcopy(self.vectors)
        omitted.pop(next(i for i, row in enumerate(omitted) if len(row) == 7 and row[3] == 0x82))
        with self.assertRaisesRegex(zip143.fixed.ReferenceError, "inventory is incomplete"):
            zip143.fixed.portable_vector_rows(omitted)
        next(row for row in self.vectors if len(row) == 7 and row[3] == 0x81)[3] = 0x83
        with self.assertRaisesRegex(zip143.fixed.ReferenceError, "duplicate portable mode"):
            zip143.fixed.portable_vector_rows(self.vectors)

    def test_portable_single_must_have_a_real_selected_output(self):
        for row in self.vectors[2:]:
            row[2] = 3  # same signing context throughout, but no matching output
        with self.assertRaisesRegex(zip143.fixed.ReferenceError, "nonzero in-range input and output"):
            zip143.fixed.portable_vector_rows(self.vectors)

    def test_portable_boundary_checks_length_not_labels_or_row_count(self):
        row = next(row for row in self.vectors[2:] if len(row[1]) == 2 * 253)
        row[1] = row[1][:-2]
        with self.assertRaisesRegex(zip143.fixed.ReferenceError, "duplicate portable mode/script-length"):
            zip143.fixed.portable_vector_rows(self.vectors)


if __name__ == "__main__":
    unittest.main()
