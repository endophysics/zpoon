#!/usr/bin/env python3
"""Focused checks for the independent V5 ZIP-244 Python reference."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import zip244_cases
import zip244_reference as reference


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
                         "zip244-script-distinction", "zip244-shielded-use-sites",
                         "zip244-ciphertext-boundaries", "zip244-auth-exclusions", "zip244-auth-framing",
                         "zip244-context-substitution", "zip244-source-occurrence", "zip244-trailing-source",
                         "zip244-native-domain"} <= families)
        native = {row["native"]["expectation"] for row in rows}
        self.assertEqual(native, {"success", "refused", "inapplicable"})


if __name__ == "__main__":
    unittest.main()
