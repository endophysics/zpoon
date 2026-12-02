#!/usr/bin/env python3
"""Focused checks for the independent V5 ZIP-244 Python reference."""
from __future__ import annotations

from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import historical_v5_digests
import zip244_cases
import zip244_reference as reference
import zip244_signed_values as signed_values


class Zip244ReferenceTests(unittest.TestCase):
    def test_all_frozen_literals_use_the_pinned_source(self) -> None:
        rows = zip244_cases.literal_cases(ROOT)
        self.assertEqual(len(rows), 60)
        self.assertEqual(zip244_cases.pin_metadata()["positiveLiteralCount"], len(rows))
        for row in rows:
            with self.subTest(identifier=row["id"]):
                result = reference.evaluate(row["request"])
                self.assertEqual(result["digest"], row["literal"]["digest"])
                self.assertEqual(result["classification"], row["expected"]["classification"])
                self.assertEqual(result["tree"]["stage"], row["expected"]["domain"]["rootStage"])

    def test_all_pinned_missing_single_cases_are_context_refusals(self) -> None:
        rows = zip244_cases.invalid_single_cases(ROOT)
        self.assertEqual(len(rows), 6)
        for row in rows:
            with self.subTest(identifier=row["id"]):
                with self.assertRaises(reference.ContextError) as raised:
                    reference.evaluate(row["request"])
                self.assertEqual((raised.exception.kind, raised.exception.code), ("context", "single-missing-output"))

    def test_compact_size_reader_accepts_exact_width_boundaries(self) -> None:
        cases = (
            (252, b"\xfc"),
            (253, b"\xfd\xfd\x00"),
            (65_535, b"\xfd\xff\xff"),
            (65_536, b"\xfe\x00\x00\x01\x00"),
            (4_294_967_295, b"\xfe\xff\xff\xff\xff"),
            (4_294_967_296, b"\xff\x00\x00\x00\x00\x01\x00\x00\x00"),
        )
        for value, wire in cases:
            with self.subTest(value=value):
                reader = reference._Reader(wire, 0, len(wire))
                self.assertEqual(reader.compact("boundary"), (value, wire))
                self.assertEqual(reader.at, len(wire))

    def test_zero_overlong_compact_reproductions_are_source_refusals(self) -> None:
        canonical = bytes.fromhex("050000800a27a726b4d0d6c240302010d4c3b2a10000000000")
        self.assertEqual(canonical[20], 0)
        for encoding in (b"\xfd\x00\x00", b"\xfe\x00\x00\x00\x00",
                         b"\xff\x00\x00\x00\x00\x00\x00\x00\x00"):
            with self.subTest(encoding=encoding.hex()):
                source = canonical[:20] + encoding + canonical[21:]
                request = {"id": f"zero-overlong-{encoding[0]:02x}", "job": 0, "occurrence": 0,
                           "request": None, "sourceHex": source.hex(), "start": 0, "limit": len(source),
                           "operation": "txid", "signing": None}
                with self.assertRaises(reference.ReferenceError) as raised:
                    reference.evaluate(request)
                self.assertEqual((raised.exception.kind, raised.exception.code),
                                 ("source", "noncanonical-compact"))

    def test_truncated_extended_compact_prefix_is_a_source_refusal(self) -> None:
        source = bytes.fromhex("050000800a27a726b4d0d6c240302010d4c3b2a1fd")
        request = {"id": "truncated-compact-prefix", "job": 0, "occurrence": 0, "request": None,
                   "sourceHex": source.hex(), "start": 0, "limit": len(source),
                   "operation": "txid", "signing": None}
        with self.assertRaises(reference.ReferenceError) as raised:
            reference.evaluate(request)
        self.assertEqual((raised.exception.kind, raised.exception.code), ("source", "truncated"))

    def test_noncanonical_compact_cases_cover_all_v5_fields_and_live_operations(self) -> None:
        rows = zip244_cases.noncanonical_compact_cases(ROOT)
        self.assertEqual({row["metadata"]["compactField"] for row in rows}, {
            "transparent-input-count", "transparent-output-count",
            "transparent-input-script-length", "transparent-output-script-length",
            "sapling-spend-count", "sapling-output-count",
            "orchard-action-count", "orchard-proof-length",
        })
        self.assertEqual({row["request"]["operation"] for row in rows},
                         {"txid", "authorization", "signature"})
        for row in rows:
            with self.subTest(identifier=row["id"]):
                with self.assertRaises(reference.ReferenceError) as raised:
                    reference.evaluate(row["request"])
                self.assertEqual((raised.exception.kind, raised.exception.code),
                                 ("source", "noncanonical-compact"))
                self.assertEqual(row["expectedRefusal"],
                                 {"kind": "source", "code": "noncanonical-compact"})
                self.assertEqual(historical_v5_digests._reference(row), ("wire", "malformed"))
                self.assertEqual(row["metadata"]["leanProbeRefusal"],
                                 {"kind": "wire", "code": "malformed"})
                self.assertEqual(row["native"], {"expectation": "inapplicable"})

    def test_orchard_proof_length_remains_an_opaque_raw_source_field(self) -> None:
        row = next(row for row in zip244_cases.source_corpus(ROOT)
                   if row["metadata"]["v5Case"] == "v5-orchard-proof-below-zero")
        result = reference.evaluate(row["request"])
        self.assertEqual(result["source"]["wireHex"], row["request"]["sourceHex"])
        self.assertEqual(result["tree"]["stage"], "v5TxId")


    def test_effect_tree_has_only_named_nested_digest_nodes(self) -> None:
        row = next(row for row in zip244_cases.literal_cases(ROOT)
                   if row["literal"]["slot"] == "txid")
        tree = reference.evaluate(row["request"])["tree"]

        def check(node: dict) -> None:
            self.assertEqual(set(node), {"stage", "personalization", "input", "digest", "children"})
            self.assertEqual(len(node["personalization"]), 32)
            self.assertEqual(len(node["digest"]), 64)
            for child in node["children"]:
                check(child)

        check(tree)

    def test_invalid_tag_fixture_sweeps_exactly_250_byte_values(self) -> None:
        rows = zip244_cases.hash_type_cases(ROOT)
        invalid = [row for row in rows if row["family"] == "zip244-invalid-hash-tags"]
        self.assertEqual(len(invalid), 250)
        self.assertEqual({row["metadata"]["hashType"] for row in invalid},
                         set(range(256)) - {1, 2, 3, 0x81, 0x82, 0x83})

    def test_signature_tree_distinguishes_s2_from_effect_transparent(self) -> None:
        rows = zip244_cases.literal_cases(ROOT)
        ordinary = next(row for row in rows if row["literal"]["slot"] == "sighash-all"
                        and row["expected"]["classification"] == "ordinary")
        coinbase = next(row for row in rows if row["literal"]["slot"] == "sighash-shielded"
                        and row["expected"]["classification"] == "coinbase")
        self.assertEqual(reference.evaluate(ordinary["request"])["tree"]["children"][1]["stage"],
                         "v5TransparentSignature")
        self.assertEqual(reference.evaluate(coinbase["request"])["tree"]["children"][1]["stage"], "v5Transparent")

    def test_named_qualification_groups_carry_explicit_native_status(self) -> None:
        rows = zip244_cases.qualification_cases(ROOT)
        families = {row["family"] for row in rows}
        self.assertTrue({"zip244-frozen-literal", "zip244-invalid-single", "zip244-invalid-hash-tags",
                         "zip244-invalid-context", "zip244-signing-modes", "zip244-previous-output-framing",
                         "zip244-script-distinction", "zip244-shielded-source-shapes",
                         "zip244-ciphertext-boundaries", "zip244-auth-exclusions", "zip244-auth-framing",
                         "zip244-context-substitution", "zip244-source-occurrence", "zip244-trailing-source",
                         "zip244-noncanonical-compact", "zip244-native-domain"} <= families)
        native = {row["native"]["expectation"] for row in rows}
        self.assertEqual(native, {"success", "refused", "inapplicable"})



    def test_signed_previous_outputs_cover_exact_i64_messages_and_native_domain(self) -> None:
        rows = signed_values.signed_value_cases(ROOT)
        by_id = {row["id"]: row for row in rows}
        report = signed_values.validate_signed_value_cases(ROOT, by_id)
        self.assertEqual(tuple(by_id), signed_values.SIGNED_VALUE_CASE_IDS)
        self.assertEqual(len(rows), 31)
        self.assertEqual(sum("expected" in row for row in rows), 21)
        self.assertEqual(sum("expectedRefusal" in row for row in rows), 10)
        native = {name: sum(row["native"]["expectation"] == name for row in rows)
                  for name in ("success", "refused", "inapplicable")}
        self.assertEqual(native, {"success": 9, "refused": 12, "inapplicable": 10})
        selected = by_id["zip244-signed-all-selected-min"]
        self.assertEqual(report[selected["id"]]["aggregate"],
                         ((41).to_bytes(8, "little", signed=True)
                          + signed_values.MIN_I64.to_bytes(8, "little", signed=True)).hex())
        self.assertTrue(report[selected["id"]]["selected"].endswith("000000000000008002525300000000"))
        for identifier in ("zip244-signed-all-unselected-below-min",
                           "zip244-signed-acp-unselected-above-max"):
            self.assertEqual(by_id[identifier]["expectedRefusal"],
                             {"kind": "context", "code": "previous-output-value"})

    def test_signed_validator_accepts_r3_job_normalization_but_not_noninteger_jobs(self) -> None:
        rows = signed_values.signed_value_cases(ROOT)
        by_id = {row["id"]: row for row in rows}
        for job, row in enumerate(by_id.values()):
            row["request"]["job"] = job
        signed_values.validate_signed_value_cases(ROOT, by_id)
        by_id = {row["id"]: row for row in signed_values.signed_value_cases(ROOT)}
        by_id["zip244-signed-all-selected-min"]["request"]["job"] = True
        with self.assertRaisesRegex(signed_values.SignedValueError, r"selected-min\.request\.job"):
            signed_values.validate_signed_value_cases(ROOT, by_id)

    def test_signed_negative_fixture_rejects_reference_range_narrowing(self) -> None:
        case = next(row for row in signed_values.signed_value_cases(ROOT)
                    if row["id"] == "zip244-signed-all-selected-negative-one")
        expected = case["expected"]["digest"]
        with patch.object(reference, "MIN_I64", 0):
            with self.assertRaisesRegex(reference.ContextError, "context:previous-output-value"):
                reference.evaluate(case["request"])
        self.assertEqual(case["expected"]["digest"], expected)

    def test_signed_malformed_json_translation_and_native_exclusion_are_input_derived(self) -> None:
        rows = {row["id"]: row for row in signed_values.signed_value_cases(ROOT)}
        for identifier in ("zip244-signed-json-boolean", "zip244-signed-json-fraction"):
            with self.subTest(identifier=identifier):
                with self.assertRaises(reference.ContextError) as raised:
                    reference.evaluate(rows[identifier]["request"])
                refusal = raised.exception.kind, raised.exception.code
                self.assertEqual(refusal, ("context", "previous-output-value"))
                self.assertEqual(signed_values.lean_refusal(rows[identifier], refusal),
                                 ("protocol", "malformed-request"))
                self.assertEqual(signed_values.native_policy(rows[identifier], refusal),
                                 {"expectation": "inapplicable"})

    def test_signed_acp_unselected_values_are_equal_only_after_actual_comparison(self) -> None:
        rows = {row["id"]: row for row in signed_values.signed_value_cases(ROOT)}
        actual = {identifier: reference.evaluate(rows[identifier]["request"])
                  for pair in signed_values.SIGNED_VALUE_PAIRS for identifier in pair[:2]}
        signed_values.validate_actual_cases(actual)
        changed = signed_values.SIGNED_VALUE_PAIRS[0][1]
        actual[changed] = {**actual[changed], "digest": "00" * 32}
        with self.assertRaisesRegex(signed_values.SignedValueError, "ACP signed-value equality"):
            signed_values.validate_actual_cases(actual)

    def test_signed_obligation_registry_rejects_id_preserved_value_and_ordinal_substitutions(self) -> None:
        rows = signed_values.signed_value_cases(ROOT)
        by_id = {row["id"]: row for row in rows}
        selected_min = deepcopy(by_id["zip244-signed-all-selected-min"])
        selected_min["request"]["signing"]["previousOutputs"][1]["value"] = 0
        answer = reference.evaluate(selected_min["request"])
        selected_min["expected"] = {
            "classification": answer["classification"],
            "domain": {"rootStage": answer["tree"]["stage"], "personalization": answer["tree"]["personalization"]},
            "digest": answer["digest"],
        }
        with self.assertRaisesRegex(signed_values.SignedValueError, r"selected-min\.request\.signing"):
            signed_values.validate_signed_value_cases(ROOT,
                                                      {**by_id, selected_min["id"]: selected_min})

        selected_min = deepcopy(by_id["zip244-signed-all-selected-min"])
        unselected_min = by_id["zip244-signed-all-unselected-min"]
        selected_min["request"]["signing"] = deepcopy(unselected_min["request"]["signing"])
        selected_min["metadata"] = deepcopy(unselected_min["metadata"])
        answer = reference.evaluate(selected_min["request"])
        selected_min["expected"] = {
            "classification": answer["classification"],
            "domain": {"rootStage": answer["tree"]["stage"], "personalization": answer["tree"]["personalization"]},
            "digest": answer["digest"],
        }
        with self.assertRaisesRegex(signed_values.SignedValueError, r"selected-min\.request\.signing"):
            signed_values.validate_signed_value_cases(ROOT,
                                                      {**by_id, selected_min["id"]: selected_min})
if __name__ == "__main__":
    unittest.main()
