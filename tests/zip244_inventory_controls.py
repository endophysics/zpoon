#!/usr/bin/env python3
"""Focused anti-false-pass controls for the reviewed ZIP 244 inventory."""
from __future__ import annotations

from contextlib import redirect_stderr
from copy import deepcopy
from io import StringIO
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import historical_v5_digests as historical
import qualification
import zip244_cases as fixed
import zip244_inventory as inventory
import zip244_signed_values as signed
from zip244_observations import Lane, binding, reconcile_plan


class Zip244InventoryControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        fixtures = fixed.qualification_cases(ROOT)
        extra, blocks, pairs, wrong_blocks = historical._source_cases(ROOT, fixtures)
        cls.cases = fixtures + extra + blocks
        cls.pairs = pairs
        cls.wrong_blocks = wrong_blocks

    def baseline(self) -> tuple[list[dict], list[tuple[str, str, bool]], list[tuple[dict, tuple[str, str]]]]:
        return deepcopy(self.cases), deepcopy(self.pairs), deepcopy(self.wrong_blocks)

    def assert_rejected(self, cases: list[dict], pairs: list[tuple[str, str, bool]] | None = None,
                        wrong_blocks: list[tuple[dict, tuple[str, str]]] | None = None) -> None:
        with self.assertRaises(inventory.InventoryError):
            inventory.validate(ROOT, cases, self.pairs if pairs is None else pairs,
                               self.wrong_blocks if wrong_blocks is None else wrong_blocks)

    def test_exact_independent_inventory_accepts_the_canonical_cases(self) -> None:
        cases, pairs, wrong_blocks = self.baseline()
        report = inventory.validate(ROOT, cases, pairs, wrong_blocks)
        counts = {"applicableFrozenCells": 60, "inapplicableFrozenCells": 30,
                  "invalidSingleCells": 6, "noncanonicalCompactCells": 8,
                  "sourceBindings": 4, "distinguishingPairs": 46}
        self.assertEqual({key: report[key] for key in counts}, counts)
        controls = inventory.exercise_controls(ROOT, cases, pairs, wrong_blocks)
        self.assertEqual({"frozen-slot-omission", "preserved-id-duplicate-literal", "label-preserved-context-substitution",
                          "shielded-context-subfamily-omission", "distinguishing-pair-omission",
                          "distinguishing-pair-reversal", "noncanonical-compact-omission"},
                         {control["id"] for control in controls})
        self.assertTrue(all(control["outcome"] == "rejected" and control["diagnostic"] for control in controls))

    def test_omitted_frozen_slot_is_rejected(self) -> None:
        cases, pairs, wrong_blocks = self.baseline()
        self.assert_rejected([case for case in cases if case["id"] != "zip244-literal-00-txid"], pairs, wrong_blocks)

    def test_preserved_id_duplicate_literal_is_rejected(self) -> None:
        cases, pairs, wrong_blocks = self.baseline()
        recipient = next(case for case in cases if case["id"] == "zip244-literal-00-txid")
        donor = next(case for case in cases if case["id"] == "zip244-literal-01-txid")
        recipient["literal"] = deepcopy(donor["literal"])
        recipient["expected"] = deepcopy(donor["expected"])
        recipient["request"].update({key: deepcopy(value) for key, value in donor["request"].items()
                                      if key not in {"id", "job"}})
        self.assert_rejected(cases, pairs, wrong_blocks)

    def test_inapplicable_frozen_cell_cannot_be_promoted(self) -> None:
        cases, pairs, wrong_blocks = self.baseline()
        case = next(case for case in cases if case["id"] == "zip244-literal-00-txid")
        case["literal"]["slot"] = "sighash-single"
        self.assert_rejected(cases, pairs, wrong_blocks)

    def test_missing_invalid_single_cell_is_rejected(self) -> None:
        cases, pairs, wrong_blocks = self.baseline()
        self.assert_rejected([case for case in cases if case["id"] != "zip244-literal-07-invalid-single"], pairs, wrong_blocks)

    def test_missing_noncanonical_compact_cell_is_rejected(self) -> None:
        cases, pairs, wrong_blocks = self.baseline()
        self.assert_rejected([case for case in cases
                              if case["id"] != "zip244-noncanonical-compact-orchard-proof-length"],
                             pairs, wrong_blocks)

    def test_label_preserved_context_substitution_is_rejected(self) -> None:
        cases, pairs, wrong_blocks = self.baseline()
        recipient = next(case for case in cases if case["id"] == "shielded-context-reordered")
        donor = next(case for case in cases if case["id"] == "shielded-context-duplicated")
        recipient["request"]["signing"] = deepcopy(donor["request"]["signing"])
        self.assert_rejected(cases, pairs, wrong_blocks)

    def test_missing_shielded_context_subfamily_is_rejected(self) -> None:
        cases, pairs, wrong_blocks = self.baseline()
        deleted = {"shielded-context-reordered", "shielded-context-duplicated", "shielded-context-unselected-amount",
                   "shielded-context-unselected-script", "shielded-context-other-transaction"}
        self.assert_rejected([case for case in cases if case["id"] not in deleted], pairs, wrong_blocks)

    def test_omitted_or_reversed_distinguishing_pair_is_rejected(self) -> None:
        cases, pairs, wrong_blocks = self.baseline()
        target = ("context-base-129", "zip244-unselected-context-acp", True)
        with self.subTest("omitted"):
            self.assert_rejected(cases, [pair for pair in pairs if pair != target], wrong_blocks)
        with self.subTest("reversed"):
            reversed_pairs = list(pairs)
            reversed_pairs[reversed_pairs.index(target)] = (target[1], target[0], target[2])
            self.assert_rejected(cases, reversed_pairs, wrong_blocks)

    def test_pinned_single_cannot_bless_an_earlier_lean_refusal(self) -> None:
        poison = deepcopy(next(case for case in self.cases
                               if case["id"] == "zip244-literal-00-invalid-single"))
        poison["leanRefusal"] = ("wire", "malformed")
        with self.assertRaisesRegex(ValueError, "fixture cannot set a Lean refusal"):
            historical._reference(poison)

    def test_context_refusals_do_not_credit_other_boundaries(self) -> None:
        boundaries = {
            "zip244-literal-00-invalid-single": "single-output",
            "zip244-invalid-hash-tag-000": "hash-type",
            "zip244-hash-type-json-boolean": "hash-type",
            "zip244-invalid-input-index-past-last": "input-index",
            "zip244-invalid-previous-output-count": "context-length",
            "transparent-refused-coinbase": "coinbase-target",
            "transparent-refused-no-inputs": "coinbase-target",
        }
        cases = {case["id"]: case for case in self.cases}
        for identifier, code in boundaries.items():
            case = cases[identifier]
            expected = historical._reference(case)
            self.assertEqual(expected, ("context", code))
            request = case["request"]
            good = {"request": request, "provider": "lean-staged",
                    "status": "refused", "kind": "context", "code": code, "layers": []}
            historical.compare_lean(request, good, expected)
            for kind, wrong in (("wire", "malformed"), ("resource", "decode-budget"),
                                ("context", "signing-context"), ("transport", "primitive-process")):
                with self.subTest(case=identifier, wrong=(kind, wrong)):
                    with self.assertRaisesRegex(ValueError, r"\.lean\.(kind|code): JSON value differs"):
                        historical.compare_lean(request, {**good, "kind": kind, "code": wrong}, expected)

    def run_gate(self, *, fixture_patch=None, comparator_patch=None, native_patch=None, refusal_patch=None) -> dict:
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "receipt"
            argv = ["qualification.py", "--root", str(ROOT), "--output", str(output), "v5-zip244-digests",
                    "--zebra-zip244", str(Path(directory) / "unreached-zebra"),
                    "--blake-backend", str(Path(directory) / "unreached-backend")]
            patches = []
            if fixture_patch is not None:
                patches.append(patch.object(fixed, "qualification_cases", return_value=fixture_patch))
            if comparator_patch is not None:
                patches.append(patch.object(historical, "compare_lean", comparator_patch))
            if native_patch is not None:
                patches.append(patch.object(historical, "compare_native", native_patch))
            if refusal_patch is not None:
                patches.append(patch.object(historical, "_reject_fixture_refusal_override", refusal_patch))
            with patch.object(sys, "argv", argv), redirect_stderr(StringIO()) as diagnostic:
                for item in patches:
                    item.start()
                try:
                    self.assertEqual(qualification.main(), 1)
                finally:
                    for item in reversed(patches):
                        item.stop()
            receipt = json.loads((output / "receipt.json").read_text())
            self.assertIn(receipt["failure"], diagnostic.getvalue())
            return receipt

    def test_generator_omission_fails_through_the_ordinary_gate_runner(self) -> None:
        fixtures = [case for case in fixed.qualification_cases(ROOT) if case["id"] != "zip244-literal-00-txid"]
        receipt = self.run_gate(fixture_patch=fixtures)
        self.assertEqual((receipt["gate"], receipt["status"]), ("v5-zip244-digests", "failed"))
        self.assertIn("frozen ZIP244 cell inventory differs", receipt["failure"])
        progress = receipt["progress"]
        self.assertEqual((progress["phase"], progress["lastEstablished"]), ("inventory", "generated"))
        self.assertTrue(progress["generated"])
        self.assertEqual((progress["lanes"], receipt["cases"]), ({}, []))

    def test_comparator_omission_fails_through_the_ordinary_gate_runner(self) -> None:
        receipt = self.run_gate(comparator_patch=lambda request, observed, expected: None)
        self.assertEqual((receipt["gate"], receipt["status"]), ("v5-zip244-digests", "failed"))
        self.assertIn("lean-comparator-digest-binding", receipt["failure"])

    def test_refusal_policy_bypass_fails_through_the_ordinary_gate_runner(self) -> None:
        receipt = self.run_gate(refusal_patch=lambda case: None)
        self.assertEqual((receipt["gate"], receipt["status"], receipt["executions"]),
                         ("v5-zip244-digests", "failed", 0))
        self.assertIn("zip244-refusal-policy-override: expected refusal", receipt["failure"])

    def test_native_comparator_omission_fails_through_the_ordinary_gate_runner(self) -> None:
        receipt = self.run_gate(native_patch=lambda *args: None)
        self.assertEqual((receipt["gate"], receipt["status"], receipt["executions"]),
                         ("v5-zip244-digests", "failed", 0))
        self.assertIn("native-comparator-digest-binding: comparator accepted", receipt["failure"])

    def test_native_applicability_suppression_fails_through_the_ordinary_gate_runner(self) -> None:
        fixtures = fixed.qualification_cases(ROOT)
        removed = 0
        for case in fixtures:
            if ("literal" not in case and case["family"] not in {"zip244-invalid-single", "zip244-signing-modes",
                                                                "zip244-signed-previous-outputs"}
                    and case["native"]["expectation"] != "inapplicable"):
                case["native"] = {"expectation": "inapplicable"}
                removed += 1
        self.assertEqual(removed, 281)
        receipt = self.run_gate(fixture_patch=fixtures)
        self.assertEqual((receipt["gate"], receipt["status"], receipt["executions"]),
                         ("v5-zip244-digests", "failed", 0))
        self.assertRegex(receipt["failure"], "native applicability|typed native")

    def test_individual_native_applicability_cannot_be_suppressed(self) -> None:
        typed = inventory.validate(ROOT, self.cases, self.pairs, self.wrong_blocks)["typedNativeCases"]
        tested = set()
        for case in self.cases:
            if case["native"]["expectation"] == "inapplicable":
                continue
            identifier = case["id"]
            answer = historical._reference(case)
            self.assertTrue(historical._native_requirement(case, answer, typed).applicable)
            with self.subTest(case=identifier):
                suppressed = {**case, "native": {"expectation": "inapplicable"}}
                with self.assertRaisesRegex(ValueError, "native applicability"):
                    historical._native_requirement(suppressed, answer, typed)
            tested.add(identifier)
        required_signed = {case["id"] for case in self.cases if case["id"] in signed.SIGNED_VALUE_CASE_IDS
                           and signed.native_policy_details(case, historical._reference(case)).applicable}
        self.assertEqual(len(tested - required_signed), 359)
        self.assertTrue(required_signed <= tested)

    def test_post_validation_cull_fails_before_subprocess_dispatch(self) -> None:
        requests = [case["request"] for case in self.cases
                    if case["id"] in {"zip244-invalid-hash-tag-000", "zip244-invalid-hash-tag-004"}]
        lane = Lane("lean-zip244-exact", "lean-staged", (row["id"] for row in requests), requests)
        with tempfile.TemporaryDirectory() as output, patch.object(historical, "run_process") as process:
            with self.assertRaisesRegex(ValueError, "dispatch differs.*zip244-invalid-hash-tag-004"):
                historical._jsonl(ROOT, Path(output), "lean-zip244-exact", ["unreached"],
                                  requests[:1], [], [], lane=lane)
            process.assert_not_called()
        self.assertEqual(lane.progress()["counts"]["attempted"], 0)

    def test_generated_lane_lineage_binds_jobs_source_context_and_exclusions(self) -> None:
        cases = {case["id"]: case["request"] for case in self.cases}
        shared = cases["zip244-mode-nonzero-sighash-all"]
        raw_only = cases["zip244-hash-type-json-boolean"]
        requests = [shared, raw_only]
        generated = tuple(binding(request, "lean-staged") for request in requests)
        applicable = {shared["id"]: True, raw_only["id"]: False}

        def verify(lean, native, declared):
            reconcile_plan(generated, [Lane("lean", "lean-staged", declared, lean)],
                           Lane("zebra", "zebra-production", [shared["id"]], native), declared)

        verify(requests, [shared], applicable)
        for field in ("job", "sourceHex", "signing"):
            altered = deepcopy(shared)
            if field == "job":
                altered["job"] += 1
            elif field == "sourceHex":
                altered["sourceHex"] = altered["sourceHex"][:-2] + (
                    "01" if altered["sourceHex"][-2:] == "00" else "00")
            else:
                altered["signing"]["previousOutputs"][0]["value"] += 1
            with self.subTest(field=field):
                with self.assertRaisesRegex(ValueError, "generated-to-Lean request bindings differ"):
                    verify([altered, raw_only], [shared], applicable)
                with self.assertRaisesRegex(ValueError, "generated-to-native request bindings or eligibility differ"):
                    verify(requests, [altered], applicable)
                lane = Lane("lean", "lean-staged", applicable, requests)
                with self.assertRaisesRegex(ValueError, "dispatch differs.*substituted"):
                    lane.check_dispatch([altered, raw_only])
        with self.assertRaisesRegex(ValueError, "native eligibility does not cover all generated identities"):
            verify(requests, [shared], {shared["id"]: True})
        with self.assertRaisesRegex(ValueError, "generated-to-native request bindings or eligibility differ"):
            verify(requests, requests, applicable)

    def test_launched_failure_retains_raw_output_without_association(self) -> None:
        request = next(case["request"] for case in self.cases if case["id"] == "zip244-literal-00-txid")
        lane = Lane("exit-after-dispatch", "lean-staged", [request["id"]], [request])
        with tempfile.TemporaryDirectory() as output:
            commands, artifacts = [], []
            with self.assertRaisesRegex(ValueError, "exited 7"):
                historical._jsonl(ROOT, Path(output), lane.label,
                                  [sys.executable, "-c", "print('{}'); raise SystemExit(7)"],
                                  [request], commands, artifacts, lane=lane)
            progress = lane.progress()
            self.assertEqual(progress["lastEstablished"], "dispatched")
            self.assertEqual(progress["rawOutput"], {"stdout": commands[0]["stdout"], "lines": 1})
            self.assertEqual({name: progress["counts"][name] for name in
                              ("attempted", "dispatched", "returned", "independentlyCompared")},
                             {"attempted": 1, "dispatched": 1, "returned": 0, "independentlyCompared": 0})

    def test_native_response_omission_substitution_and_comparison_skip_are_distinct(self) -> None:
        cases = [case for case in self.cases if case["id"] in {
            "zip244-literal-00-txid", "zip244-literal-01-txid"}]
        requests = [case["request"] for case in cases]
        def launched_lane() -> Lane:
            lane = Lane("zebra-zip244", "zebra-production", (row["id"] for row in requests), requests)
            lane.check_dispatch(requests)
            lane.record_execution({"path": "unit-control.stdout.log"}, len(requests))
            return lane

        expected = [historical._reference(case) for case in cases]
        responses = [{**{key: answer[key] for key in ("request", "status", "classification", "source", "digest")},
                      "provider": "zebra-production"} for answer in expected]
        for bad in (responses[:1], [responses[0], responses[0]]):
            lane = launched_lane()
            with self.assertRaisesRegex(ValueError, "returned observations.*applicable plan.*zip244-literal-01-txid"):
                lane.record_return(bad)
            progress = lane.progress()
            self.assertEqual(progress["lastEstablished"], "partially-associated")
            self.assertEqual((progress["counts"]["rawOutput"], progress["counts"]["returned"],
                              progress["counts"]["independentlyCompared"]), (2, 1, 0))
        lane = launched_lane()
        lane.record_return(responses)
        with self.assertRaisesRegex(ValueError, "comparator produced no comparison binding"):
            lane.record_comparison(None)
        first = historical.compare_native(requests[0], responses[0], expected[0], None)
        lane.record_comparison(first)
        with self.assertRaisesRegex(ValueError, "omitted completed comparisons.*zip244-literal-01-txid"):
            lane.finish()
        progress = lane.progress()
        self.assertEqual(progress["lastEstablished"], "partially-compared")
        self.assertEqual((progress["counts"]["returned"], progress["counts"]["independentlyCompared"]), (2, 1))
        second = historical.compare_native(requests[1], responses[1], expected[1], None)
        lane.record_comparison(second)
        result = lane.finish()
        self.assertEqual(result["dispatched"], result["independentlyCompared"])


if __name__ == "__main__":
    unittest.main()
