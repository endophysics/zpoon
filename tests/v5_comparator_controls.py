#!/usr/bin/env python3
"""Focused controls for the V5 observation comparator itself."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import historical_v5_bytes as comparator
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


if __name__ == "__main__":
    unittest.main()
