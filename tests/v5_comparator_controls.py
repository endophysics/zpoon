#!/usr/bin/env python3
"""Focused controls for the V5 observation comparator itself."""
from __future__ import annotations

from copy import deepcopy

import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import historical_v5_bytes as comparator
import v5_cases

from qualification import QualificationError


class V5ComparatorControls(unittest.TestCase):
    def test_boolean_is_not_an_integer(self) -> None:
        with self.assertRaises(QualificationError):
            comparator._strict_equal({"value": True}, {"value": 1})

    def test_missing_or_extra_keys_are_not_equal(self) -> None:
        with self.assertRaises(QualificationError):
            comparator._strict_equal({"value": 1}, {"value": 1, "receipt": "missing"})

    def test_duplicate_json_key_is_refused_before_comparison(self) -> None:
        with self.assertRaises(ValueError):
            json.loads('{"id":"first","id":"second"}', object_pairs_hook=comparator._unique_object,
                       parse_constant=comparator._no_constant)

    def test_hex_receipts_reject_whitespace_and_uppercase(self) -> None:
        for value in ("0A", "00  "):
            with self.subTest(value=value), self.assertRaises(QualificationError):
                comparator._hex(value, "receipt")

    def test_native_reserialization_must_match_original_source_slice(self) -> None:
        projection = {
            "versionWord": 1, "groupId": 2, "branchId": 3, "lockTime": 4, "expiryHeight": 5,
            "inputs": [], "outputs": [], "sapling": None, "orchard": None,
        }
        case = {
            "id": "original", "raw": b"\x00", "input": {"sourceHex": "00", "start": 0, "limit": 1},
            "expected": {"source": {"stop": 1}, "nativeProjection": projection},
            "native": {"expectation": "success"},
        }
        response = {
            "id": "original", "status": "ok", "start": 0, "limit": 1, "stop": 1, "serialized": "01",
            "fields": comparator._native_expected_fields(projection),
        }
        with self.assertRaises(QualificationError):
            comparator._validate_native_batch([case], [response])

    def test_native_projection_adapter_preserves_full_field_spellings(self) -> None:
        projection = {
            "versionWord": 0x80000005,
            "groupId": 0x26A7270A,
            "branchId": 0xC2D6D0B4,
            "lockTime": 7,
            "expiryHeight": 8,
            "inputs": ["00"],
            "outputs": [{"value": -1, "scriptPubKey": "51"}],
            "sapling": None,
            "orchard": None,
        }
        self.assertEqual(comparator._native_expected_fields(projection), {
            "versionWord": 0x80000005,
            "groupId": 0x26A7270A,
            "branchId": 0xC2D6D0B4,
            "lockTime": 7,
            "expiryHeight": 8,
            "transparentInputs": ["00"],
            "transparentOutputs": [{"value": -1, "scriptPubKey": "51"}],
            "sapling": None,
            "orchard": None,
        })

    @staticmethod
    def _two_v5_case(*, identical: bool = False) -> dict:
        first = v5_cases._v5_bytes(
            branch_id=0xC2D6D0B4, lock_time=7, expiry_height=0,
            inputs=[], outputs=[], spends=[], sapling_outputs=[],
        )
        second = first if identical else v5_cases._v5_bytes(
            branch_id=0xC2D6D0B4, lock_time=8, expiry_height=0,
            inputs=[], outputs=[], spends=[], sapling_outputs=[],
        )
        return v5_cases._mixed_case(
            "two-v5-comparator-control", b"\xaa" * 7, [first, second], 0,
            {"kind": "focused-comparator-control"}, comparison_controls=True,
        )

    @staticmethod
    def _block_observation(case: dict) -> dict:
        raw = case["raw"]
        transactions = [
            {**record, "v5": v5_cases.parse_v5(raw, *record["location"])
             if record["classification"] == "v5" else None}
            for record in case["blockTransactions"]
        ]
        return {
            "id": case["id"], "status": "ok", "start": 0, "limit": len(raw), "stop": len(raw),
            "serialized": raw.hex(), "view": {"transactions": transactions},
        }

    def test_block_comparator_binds_each_v5_occurrence(self) -> None:
        case = self._two_v5_case()
        observed = self._block_observation(case)
        comparator._validate_block_batch([case], [observed])
        controls = comparator._block_association_controls([case], [observed])
        diagnostics = {control["id"]: control["diagnostic"] for control in controls}
        self.assertEqual(set(diagnostics), {
            "v5-occurrence-copied-view",
            "v5-occurrence-substituted-payload-corrected-coordinates",
            "v5-occurrence-swapped-views",
            "v5-occurrence-missing-index",
            "v5-occurrence-duplicated-index",
            "v5-occurrence-enclosing-raw-byte",
        })
        self.assertIn("transactions[1].v5.start", diagnostics["v5-occurrence-copied-view"])
        self.assertIn("v5.source.wireHex",
                      diagnostics["v5-occurrence-substituted-payload-corrected-coordinates"])

    def test_identical_v5_bytes_remain_distinct_block_occurrences(self) -> None:
        case = self._two_v5_case(identical=True)
        first, second = case["v5Occurrences"]
        self.assertEqual(first["wireHex"], second["wireHex"])
        self.assertNotEqual(first["index"], second["index"])
        self.assertNotEqual(first["location"], second["location"])
        comparator._validate_block_batch([case], [self._block_observation(case)])

    def test_mixed_fixtures_require_multiple_v5_occurrences(self) -> None:
        fixtures = v5_cases.cases(ROOT)
        rich = next(case for case in fixtures if case["id"] == "v5-mixed-v1-effective-v2-v3-v4-two-v5")
        self.assertEqual(
            [record["classification"] for record in rich["blockTransactions"]],
            ["v1", "effective-v2", "v3", "v5", "v4", "v5"],
        )
        self.assertEqual(len(rich["v5Occurrences"]), 2)
        self.assertTrue(rich["v5Occurrences"][0]["source"]["sapling"]["spends"])
        self.assertFalse(rich["v5Occurrences"][1]["source"]["sapling"]["spends"])
        without_multiple_v5 = [case for case in fixtures if len(case.get("v5Occurrences", [])) < 2]
        with self.assertRaisesRegex(ValueError, "multiple-V5"):
            v5_cases._validate_cases(deepcopy(without_multiple_v5))


if __name__ == "__main__":
    unittest.main()
