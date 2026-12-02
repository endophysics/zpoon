#!/usr/bin/env python3
"""Semantic completeness controls for the ZIP 244 reviewed obligation registry."""
from __future__ import annotations
from contextlib import contextmanager
from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import historical_v5_digests as historical
import v5_cases as authored
import zip244_cases as fixed
import zip244_inventory as inventory
import zip244_reference as reference
import zip244_signed_values as signed
import zip244_source_obligations as source_obligations


class Zip244SemanticObligations(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        fixtures = fixed.qualification_cases(ROOT)
        extra, blocks, pairs, wrong_blocks = historical._source_cases(ROOT, fixtures)
        cls.cases = fixtures + extra + blocks
        cls.pairs = pairs
        cls.wrong_blocks = wrong_blocks

    def baseline(self) -> tuple[list[dict], list[tuple[str, str, bool]], list[tuple[dict, tuple[str, str]]]]:
        return deepcopy(self.cases), deepcopy(self.pairs), deepcopy(self.wrong_blocks)

    def assert_rejected(self, cases: list[dict], wrong_blocks: list[tuple[dict, tuple[str, str]]] | None = None) -> str:
        with self.assertRaises(inventory.InventoryError) as raised:
            inventory.validate(ROOT, cases, self.pairs,
                               self.wrong_blocks if wrong_blocks is None else wrong_blocks)
        return str(raised.exception)

    @staticmethod
    def _clear_authored_caches() -> None:
        fixed._v5_fixture_cases.cache_clear()
        inventory._authored_v5_cases.cache_clear()
        source_obligations.clear_cache()

    @contextmanager
    def substituted_upstream_cases(self, substitute):
        """Regenerate fixtures against a fresh public v5_cases substitution."""
        original = authored.cases

        def generated(root: Path) -> list[dict]:
            rows = original(root)
            substitute(rows)
            return rows

        with patch.object(authored, "cases", side_effect=generated):
            self._clear_authored_caches()
            try:
                fixtures = fixed.qualification_cases(ROOT)
                extra, blocks, pairs, wrong_blocks = historical._source_cases(ROOT, fixtures)
                yield fixtures + extra + blocks, pairs, wrong_blocks
            finally:
                self._clear_authored_caches()

    @contextmanager
    def upstream_spend_only_equals_empty(self):
        """Execute the generator with its ``spend_only = empty`` substitution."""
        assemble = authored._v5_bytes
        empty: bytes | None = None

        def spend_only_is_empty(**kwargs) -> bytes:
            nonlocal empty
            built = assemble(**kwargs)
            if (kwargs["lock_time"], kwargs["expiry_height"], len(kwargs["inputs"]), len(kwargs["outputs"]),
                    len(kwargs["spends"]), len(kwargs["sapling_outputs"])) == (0x10203040, 0xA1B2C3D4, 0, 0, 0, 0):
                empty = built
            if (kwargs["lock_time"], kwargs["expiry_height"], len(kwargs["inputs"]), len(kwargs["outputs"]),
                    len(kwargs["spends"]), len(kwargs["sapling_outputs"]), kwargs.get("sapling_balance", 0)) == (
                        0x11223344, 0x55667788, 0, 0, 1, 0, -37):
                if empty is None:
                    raise AssertionError("upstream empty source was not assembled before spend-only")
                return empty
            return built

        with patch.object(authored, "_v5_bytes", side_effect=spend_only_is_empty):
            with self.substituted_upstream_cases(lambda rows: None) as generated:
                yield generated

    @staticmethod
    def _row(rows: list[dict], identifier: str) -> dict:
        return next(row for row in rows if row["id"] == identifier)

    @staticmethod
    def _replace_source(recipient: dict, donor: dict) -> None:
        recipient["raw"] = donor["raw"]
        recipient["input"] = deepcopy(donor["input"])

    @staticmethod
    def _replace_sapling_balance(row: dict, value: int) -> None:
        source = bytearray(row["raw"])
        start, limit = row["input"]["start"], row["input"]["limit"]
        field = authored.parse_v5(bytes(source), start, limit)["sapling"]["valueBalance"]["location"]
        source[slice(*field)] = value.to_bytes(8, "little", signed=True)
        row["raw"] = bytes(source)
        row["input"]["sourceHex"] = row["raw"].hex()

    @staticmethod
    def replace_expected(case: dict) -> None:
        answer = reference.evaluate(case["request"])
        case["expected"] = {
            "classification": answer["classification"],
            "domain": {"rootStage": answer["tree"]["stage"],
                       "personalization": answer["tree"]["personalization"]},
            "digest": answer["digest"],
        }

    def test_exact_independent_semantic_obligations_accept(self) -> None:
        cases, pairs, wrong_blocks = self.baseline()
        report = inventory.validate(ROOT, cases, pairs, wrong_blocks)
        required = inventory.required_case_ids(ROOT) | inventory.required_wrong_block_ids()
        self.assertEqual(report["requiredCases"], sorted(required))
        self.assertEqual(len(report["requiredCases"]), 469 + len(signed.SIGNED_VALUE_CASE_IDS))
        self.assertEqual((len(source_obligations.RAW_KEYS), len(source_obligations.TYPED_NATIVE_KEYS)), (23, 21))
        self.assertEqual(set(report["shieldedShapeEvidence"]), set(inventory.SHIELDED_SHAPE_EVIDENCE_IDS))
        self.assertEqual(set(report["typedNativeCases"]), set(inventory.TYPED_NATIVE_CASE_IDS))
        self.assertEqual(set(report["signedPreviousOutputs"]), set(signed.SIGNED_VALUE_CASE_IDS))
        self.assertEqual(report["shieldedShapeEvidence"]["zip244-shielded-no-inputs"]["transparentOutputs"], 0)
        self.assertEqual(report["shieldedShapeEvidence"]["outputs-only-shielded"]["transparentOutputs"], 1)
        shape_families = {case["family"] for case in cases if case["id"] in inventory.SHIELDED_SHAPE_EVIDENCE_IDS}
        self.assertEqual(shape_families, {"zip244-shielded-source-shapes"})

    def test_fresh_upstream_generator_preserves_independent_obligations(self) -> None:
        with self.substituted_upstream_cases(lambda rows: None) as (cases, pairs, wrong_blocks):
            report = inventory.validate(ROOT, cases, pairs, wrong_blocks)
        self.assertEqual(report["requiredCases"],
                         sorted(inventory.required_case_ids(ROOT) | inventory.required_wrong_block_ids()))

    def test_upstream_spend_only_equals_empty_is_rejected_before_dispatch(self) -> None:
        with self.upstream_spend_only_equals_empty() as (cases, pairs, wrong_blocks):
            with self.assertRaises(inventory.InventoryError) as raised:
                inventory.validate(ROOT, cases, pairs, wrong_blocks)
        self.assertIn("v5-presence-sapling-spend-only: decoded pool presence/counts differ", str(raised.exception))

    def test_typed_native_source_qualification_precedes_eligibility(self) -> None:
        with self.upstream_spend_only_equals_empty() as (cases, _, _):
            by_id = {case["id"]: case for case in cases}
            with self.assertRaises(inventory.InventoryError) as raised:
                inventory._validate_typed_native_cells(ROOT, by_id)
        self.assertIn("v5-presence-sapling-spend-only: decoded pool presence/counts differ", str(raised.exception))

    def test_upstream_equalized_sapling_proof_order_is_rejected(self) -> None:
        def equalize_selected_ordinals(rows: list[dict]) -> None:
            self._replace_source(self._row(rows, "v5-sapling-proof-order-swap"),
                                 self._row(rows, "v5-asymmetric-multi"))

        with self.substituted_upstream_cases(equalize_selected_ordinals) as (cases, pairs, wrong_blocks):
            with self.assertRaises(inventory.InventoryError) as raised:
                inventory.validate(ROOT, cases, pairs, wrong_blocks)
        self.assertIn("v5-sapling-proof-order-swap: selected Sapling proof ordinal swap differs",
                      str(raised.exception))

    def test_upstream_sapling_scalar_boundary_mutation_is_rejected(self) -> None:
        def erase_int64_boundary(rows: list[dict]) -> None:
            self._replace_sapling_balance(self._row(rows, "v5-scalars-sapling-int64-min"), -37)

        with self.substituted_upstream_cases(erase_int64_boundary) as (cases, pairs, wrong_blocks):
            with self.assertRaises(inventory.InventoryError) as raised:
                inventory.validate(ROOT, cases, pairs, wrong_blocks)
        self.assertIn("v5-scalars-sapling-int64-min: decoded Sapling value balance differs",
                      str(raised.exception))

    def test_upstream_bounded_surrounding_mutation_is_rejected(self) -> None:
        def replace_bounded_surroundings(rows: list[dict]) -> None:
            target = self._row(rows, "v5-nonzero-start-bounded-prefix")
            start, limit = target["input"]["start"], target["input"]["limit"]
            selected = target["raw"][start:limit]
            target["raw"] = b"\xaa" * start + selected + b"\xe1\xe2\xe3\xe4\xe5"
            target["input"]["sourceHex"] = target["raw"].hex()

        with self.substituted_upstream_cases(replace_bounded_surroundings) as (cases, pairs, wrong_blocks):
            with self.assertRaises(inventory.InventoryError) as raised:
                inventory.validate(ROOT, cases, pairs, wrong_blocks)
        self.assertIn("v5-nonzero-start-bounded-prefix: bounded source/surrounding relation differs",
                      str(raised.exception))

    def test_259_row_reproduction_fails_at_semantic_inventory_boundary(self) -> None:
        fixtures = [
            case for case in fixed.qualification_cases(ROOT)
            if not (case["family"] == "zip244-invalid-hash-tags" and case["id"] != "zip244-invalid-hash-tag-000")
            and not (case["family"] == "zip244-ciphertext-boundaries" and case["id"] != "zip244-sapling-ciphertext-051")
            and case["id"] != "zip244-previous-script-compact-253"
        ]
        extra, blocks, pairs, wrong_blocks = historical._source_cases(ROOT, fixtures)
        with self.assertRaisesRegex(inventory.InventoryError, "missing semantic cells") as raised:
            inventory.validate(ROOT, fixtures + extra + blocks, pairs, wrong_blocks)
        message = str(raised.exception)
        self.assertIn("zip244-invalid-hash-tag-004", message)
        self.assertIn("zip244-sapling-ciphertext-052", message)
        self.assertIn("zip244-previous-script-compact-253", message)

    def test_every_curated_cell_is_required_even_when_its_family_remains(self) -> None:
        cases, _, wrong_blocks = self.baseline()
        for identifier in sorted(inventory.required_case_ids(ROOT)):
            with self.subTest(identifier=identifier):
                missing = inventory.missing_required_cases(
                    ROOT, [case for case in cases if case["id"] != identifier], wrong_blocks)
                self.assertEqual(missing, {identifier})
        for identifier in sorted(inventory.required_wrong_block_ids()):
            with self.subTest(identifier=identifier):
                missing = inventory.missing_required_cases(
                    ROOT, cases, [(request, reason) for request, reason in wrong_blocks if request["id"] != identifier])
                self.assertEqual(missing, {identifier})

    def test_original_id_cannot_hide_a_duplicate_request(self) -> None:
        cases, _, wrong_blocks = self.baseline()
        recipient = next(case for case in cases if case["id"] == "zip244-invalid-hash-tag-004")
        donor = next(case for case in cases if case["id"] == "zip244-invalid-hash-tag-005")
        recipient["request"].update({key: deepcopy(value) for key, value in donor["request"].items()
                                     if key not in {"id", "job"}})
        self.assertIn("hashType", self.assert_rejected(cases, wrong_blocks))

    def test_tag_ciphertext_offset_and_decoded_width_must_match_the_cell(self) -> None:
        cases, _, wrong_blocks = self.baseline()
        tag = next(case for case in cases if case["id"] == "zip244-invalid-hash-tag-004")
        tag["metadata"]["hashType"] = 5
        with self.subTest("tag"):
            self.assertIn("invalid hash tag", self.assert_rejected(cases, wrong_blocks))

        cases, _, wrong_blocks = self.baseline()
        ciphertext = next(case for case in cases if case["id"] == "zip244-sapling-ciphertext-051")
        ciphertext["metadata"]["changedOffset"] += 1
        with self.subTest("ciphertext-offset"):
            self.assertIn("ciphertext", self.assert_rejected(cases, wrong_blocks))

        cases, _, wrong_blocks = self.baseline()
        framing = next(case for case in cases if case["id"] == "zip244-previous-script-compact-253")
        framing["metadata"]["scriptPubKeyLength"] = 252
        with self.subTest("decoded-width"):
            self.assertIn("previous-output framing", self.assert_rejected(cases, wrong_blocks))

    def test_label_preserved_empty_source_substitutions_are_rejected(self) -> None:
        for identifier in inventory.SHIELDED_SHAPE_EVIDENCE_IDS:
            if identifier == "zip244-shielded-no-inputs":
                continue
            cases, _, wrong_blocks = self.baseline()
            recipient = next(case for case in cases if case["id"] == identifier)
            donor = next(case for case in cases if case["id"] == "zip244-shielded-no-inputs")
            for field in ("sourceHex", "start", "limit", "signing"):
                recipient["request"][field] = deepcopy(donor["request"][field])
            self.replace_expected(recipient)
            with self.subTest(identifier=identifier):
                self.assertIn("shielded", self.assert_rejected(cases, wrong_blocks))

    def test_same_length_and_wrong_class_shielded_substitutions_are_rejected(self) -> None:
        cases, _, wrong_blocks = self.baseline()
        empty = next(case for case in cases if case["id"] == "zip244-shielded-no-inputs")
        source = bytearray.fromhex(empty["request"]["sourceHex"])
        source[12] ^= 1
        self.assertEqual(len(source), len(bytes.fromhex(empty["request"]["sourceHex"])))
        empty["request"]["sourceHex"] = source.hex()
        self.replace_expected(empty)
        with self.subTest("same-length-empty"):
            self.assertIn("shielded", self.assert_rejected(cases, wrong_blocks))

        for identifier, donor_id in (("zip244-shielded-sapling-output-only", "zip244-shielded-orchard-action-binding"),
                                     ("zip244-shielded-orchard-action-binding", "zip244-shielded-sapling-output-only"),
                                     ("zip244-shielded-coinbase-1", "zip244-shielded-no-inputs")):
            cases, _, wrong_blocks = self.baseline()
            recipient = next(case for case in cases if case["id"] == identifier)
            donor = next(case for case in cases if case["id"] == donor_id)
            for field in ("sourceHex", "start", "limit"):
                recipient["request"][field] = deepcopy(donor["request"][field])
            self.replace_expected(recipient)
            with self.subTest(identifier=identifier, donor=donor_id):
                self.assertIn("shielded", self.assert_rejected(cases, wrong_blocks))

    def test_typed_native_declarations_are_independently_bound(self) -> None:
        cases, _, wrong_blocks = self.baseline()
        typed = next(case for case in cases if case["id"] == "zip244-native-domain-v5-scalars-unknown-branch")
        typed["native"] = {"expectation": "inapplicable"}
        self.assertIn("typed native", self.assert_rejected(cases, wrong_blocks))


if __name__ == "__main__":
    unittest.main()
