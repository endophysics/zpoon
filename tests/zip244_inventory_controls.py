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
        self.assertEqual({"schemaVersion": 1, "inventory": "zip244-independent-source-bound-v1",
                          "applicableFrozenCells": 60, "inapplicableFrozenCells": 30,
                          "invalidSingleCells": 6, "noncanonicalCompactCells": 8,
                          "sourceBindings": 4, "distinguishingPairs": 46}, report)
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

    def run_gate(self, *, fixture_patch=None, comparator_patch=None) -> dict:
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

    def test_comparator_omission_fails_through_the_ordinary_gate_runner(self) -> None:
        receipt = self.run_gate(comparator_patch=lambda request, observed, expected: None)
        self.assertEqual((receipt["gate"], receipt["status"]), ("v5-zip244-digests", "failed"))
        self.assertIn("lean-comparator-digest-binding", receipt["failure"])


if __name__ == "__main__":
    unittest.main()
