#!/usr/bin/env python3
"""Fast mock-free controls for the independent V6 source reader.

Run public synthetic controls with ``python3 tests/v6_original_reference_controls.py``.
Run immutable-original integration separately with
``python3 tests/v6_original_reference_controls.py --originals PATH``.
"""
from __future__ import annotations

from copy import deepcopy
import sys
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import v6_cases as fixtures
import v6_reference as reference

ORIGINALS: Path | None = None


def _strict_equal(left: object, right: object) -> bool:
    if type(left) is not type(right):
        return False
    if isinstance(left, dict):
        return set(left) == set(right) and all(_strict_equal(left[key], right[key]) for key in left)
    if isinstance(left, list):
        return len(left) == len(right) and all(_strict_equal(a, b) for a, b in zip(left, right, strict=True))
    return left == right


class V6SyntheticReferenceControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.rows = fixtures.cases()
        cls.by_id = {row["id"]: row for row in cls.rows}

    def test_frozen_ids_families_and_strict_requests(self) -> None:
        self.assertEqual(tuple(self.by_id), fixtures.CASE_IDS)
        self.assertEqual(set(fixtures.FAMILY_BY_ID), set(fixtures.CASE_IDS))
        for row in self.rows:
            with self.subTest(case=row["id"]):
                request = row["request"]
                expected_keys = {"id", "mode", "bytes", "start", "limit"}
                if "budget" in request:
                    expected_keys.add("budget")
                    self.assertEqual(set(request["budget"]), set(reference.BUDGET_KEYS))
                self.assertEqual(set(request), expected_keys)
                self.assertEqual(row["family"], fixtures.FAMILY_BY_ID[row["id"]])
                self.assertEqual(request["id"], row["id"])
                self.assertEqual(request["bytes"], request["bytes"].lower())

    def test_every_frozen_expectation_is_rederived_from_its_original_request(self) -> None:
        for row in self.rows:
            with self.subTest(case=row["id"]):
                self.assertTrue(_strict_equal(reference.observe(row["request"]), row["expected"]))

    def test_successes_bind_complete_physical_views_and_opaque_reconstruction(self) -> None:
        for row in self.rows:
            expected = row["expected"]
            if expected["status"] != "ok" or row["request"]["mode"] == "block":
                continue
            with self.subTest(case=row["id"]):
                view = expected["view"] if row["request"]["mode"] != "dispatch" else expected["view"]["v6"]
                if view is None:
                    continue
                raw = bytes.fromhex(row["request"]["bytes"])
                self.assertEqual(view["source"]["wireHex"], raw[view["start"]:view["stop"]].hex())
                self.assertEqual(view["source"]["location"], [view["start"], view["stop"]])
                self.assertEqual(view["materialized"]["orchard"]["actions"],
                                 [item["wireHex"] for item in view["orchard"]["actions"]])
                self.assertEqual(view["materialized"]["ironwood"]["actions"],
                                 [item["wireHex"] for item in view["ironwood"]["actions"]])
                for pool in ("orchard", "ironwood"):
                    component = view[pool]
                    self.assertEqual(component["location"][0], component["actionCount"]["location"][0])
                    self.assertEqual(component["location"][1], view[pool]["bindingSig"]["location"][1]
                                     if component["bindingSig"] else component["actionCount"]["location"][1])
                    if component["proof"] is not None:
                        self.assertEqual(component["proof"]["wireHex"], raw[slice(*component["proof"]["location"])].hex())

    def test_mandatory_zero_ironwood_count_and_present_zero_tail_remain_distinct(self) -> None:
        empty = self.by_id["v6-presence-empty"]["expected"]["view"]
        output = self.by_id["v6-present-zero-vs-absent"]["expected"]["view"]
        self.assertEqual(empty["ironwood"]["actionCount"]["wireHex"], "00")
        self.assertIsNone(empty["sapling"]["valueBalance"])
        self.assertEqual(output["sapling"]["valueBalance"]["value"], 0)
        self.assertIsNone(output["sapling"]["sharedAnchor"])
        self.assertNotEqual(empty["materialized"]["sapling"], output["materialized"]["sapling"])

    def test_pool_and_occurrence_swaps_are_detected_by_frozen_source_records(self) -> None:
        source = self.by_id["v6-asymmetric-all-fields"]["expected"]["view"]
        changed = deepcopy(source)
        changed["orchard"], changed["ironwood"] = changed["ironwood"], changed["orchard"]
        self.assertFalse(_strict_equal(source, changed))
        mixed = self.by_id["v6-mixed-repeated-identical-v6"]["expected"]["view"]["transactions"]
        v6 = [row for row in mixed if row["classification"] == "v6"]
        self.assertEqual([row["index"] for row in v6], [1, 3])
        self.assertEqual(v6[0]["wireHex"], v6[1]["wireHex"])
        self.assertNotEqual(v6[0]["location"], v6[1]["location"])
        copied = deepcopy(mixed)
        copied[3]["v6"] = deepcopy(copied[1]["v6"])
        self.assertFalse(_strict_equal(mixed, copied))

    def test_same_shape_pools_retain_distinct_rich_signed_payloads(self) -> None:
        view = self.by_id["v6-pool-equal-width-distinct"]["expected"]["view"]
        orchard, ironwood = view["orchard"], view["ironwood"]
        self.assertEqual(orchard["actionCount"]["value"], ironwood["actionCount"]["value"])
        self.assertEqual(orchard["proofLength"]["value"], ironwood["proofLength"]["value"])
        self.assertGreater(orchard["valueBalance"]["value"], 0)
        self.assertLess(ironwood["valueBalance"]["value"], 0)
        self.assertNotEqual(orchard["valueBalance"]["value"], ironwood["valueBalance"]["value"])
        for field in ("anchor", "proof", "bindingSig"):
            with self.subTest(field=field):
                self.assertNotEqual(orchard[field]["wireHex"], ironwood[field]["wireHex"])
        self.assertNotEqual(orchard["actions"][0]["wireHex"], ironwood["actions"][0]["wireHex"])
        self.assertNotEqual(orchard["actions"][0]["spendAuthSig"]["wireHex"],
                            ironwood["actions"][0]["spendAuthSig"]["wireHex"])

    def test_all_format_and_late_v6_blocks_bind_every_occurrence(self) -> None:
        all_formats = self.by_id["v6-mixed-all-formats-two-v6"]["expected"]["view"]
        self.assertEqual([row["classification"] for row in all_formats["transactions"]],
                         ["v1", "effective-v2", "v3", "v4", "v5", "v6", "v6"])
        self.assertIsInstance(all_formats["count"], dict)
        self.assertEqual(all_formats["count"]["value"], 7)
        for row in all_formats["transactions"]:
            if row["v6"] is not None:
                self.assertEqual(row["v6"]["source"]["location"], row["location"])
                self.assertEqual(row["v6"]["limit"], row["location"][1])
        late = self.by_id["v6-mixed-late-empty-v6"]["expected"]["view"]["transactions"]
        self.assertEqual(late[-1]["classification"], "v6")
        self.assertEqual(late[-1]["v6"]["orchard"]["actionCount"]["value"], 0)
        self.assertEqual(late[-1]["v6"]["ironwood"]["actionCount"]["value"], 0)

    def test_deliberate_envelope_compactsize_and_truncation_controls_have_individual_codes(self) -> None:
        self.assertEqual(self.by_id["v6-dispatch-truncated-group"]["expected"]["code"], "groupTruncated")
        self.assertEqual(self.by_id["v6-dispatch-unflagged-raw6"]["expected"]["view"]["classification"], "effective-v2")
        self.assertEqual(self.by_id["v6-noncanonical-ironwood-count"]["expected"]["code"], "nonCanonical")
        self.assertEqual(self.by_id["v6-huge-ironwood-count"]["expected"]["code"], "truncated")
        self.assertEqual(self.by_id["v6-missing-ironwood-count"]["expected"]["code"], "truncated")
        for identifier in (item for item in fixtures.CASE_IDS if item.startswith("v6-truncated-")):
            with self.subTest(case=identifier):
                self.assertEqual(self.by_id[identifier]["expected"]["status"], "refused")
                self.assertEqual(self.by_id[identifier]["expected"]["code"], "truncated")

    def test_budget_dimensions_are_independent(self) -> None:
        fitting = self.by_id["v6-budget-fitting"]["expected"]
        self.assertEqual(fitting["status"], "ok")
        for identifier in ("v6-budget-orchard-actions", "v6-budget-ironwood-actions",
                           "v6-budget-orchard-proof", "v6-budget-ironwood-proof"):
            with self.subTest(case=identifier):
                expected = self.by_id[identifier]["expected"]
                self.assertEqual((expected["kind"], expected["code"]), ("resource", "budget"))

    def test_r3_refusal_precedence_matrix_is_physically_first(self) -> None:
        cells = {"complete-fitting": ("ok", None, None),
                 "complete-over-budget": ("refused", "resource", "budget"),
                 "truncated-fitting": ("refused", "wire", "truncated"),
                 "truncated-over-budget": ("refused", "wire", "truncated")}
        for site, matrix in fixtures.PRECEDENCE_MATRIX.items():
            with self.subTest(site=site):
                self.assertEqual(set(matrix), set(cells))
                for state, identifier in matrix.items():
                    expected = self.by_id[identifier]["expected"]
                    status, kind, code = cells[state]
                    self.assertEqual(expected["status"], status)
                    if kind is not None:
                        self.assertEqual((expected["kind"], expected["code"]), (kind, code))
        huge = self.by_id["v6-huge-ironwood-count"]["request"]
        self.assertEqual(huge["budget"], {key: 0 for key in reference.BUDGET_KEYS})
        for identifier in ("v6-precedence-envelope-flagged-missing-group",
                           "v6-precedence-envelope-flagged-partial-group"):
            expected = self.by_id[identifier]["expected"]
            self.assertEqual((expected["kind"], expected["code"]), ("wire", "groupTruncated"))
        complete = self.by_id["v6-precedence-envelope-flagged-complete-group"]["expected"]
        self.assertEqual((complete["kind"], complete["code"]), ("wire", "unsupported"))
        block_request = self.by_id["v6-precedence-block-count-empty-transactions"]["request"]
        block = self.by_id["v6-precedence-block-count-empty-transactions"]["expected"]
        self.assertEqual(bytes.fromhex(block_request["bytes"]),
                         reference.source_header()[:reference.HEADER_FIXED_BYTES] + b"\x00\x01")
        self.assertEqual(block["limit"], reference.HEADER_FIXED_BYTES + 2)
        self.assertEqual((block["kind"], block["code"]), ("wire", "truncated"))
        self.assertNotIn("index", block)

    def test_r5_boundary_and_compactsize_witnesses_are_content_distinct(self) -> None:
        audit = fixtures.request_audit(self.rows)
        self.assertEqual(audit["boundaryWitnesses"], audit["distinctBoundaryRequests"])
        self.assertEqual(audit["intentionalAliases"], [
            ["v6-poison-coinbase-sapling-spend", "v6-sapling-spend-only"],
            ["v6-present-zero-vs-absent", "v6-sapling-output-only"],
        ])
        rich = self.by_id["v6-asymmetric-all-fields"]["expected"]["view"]
        for pool in ("orchard", "ironwood"):
            component = rich[pool]
            limits = {
                "action-body": component["actions"][0]["location"][1] - 1,
                "tail": component["anchor"]["location"][1] - 1,
                "proof-length": component["proofLength"]["location"][1] - 1,
                "proof-payload": component["proof"]["location"][1] - 1,
                "action-signature": component["actions"][0]["spendAuthSig"]["location"][1] - 1,
                "binding-signature": component["bindingSig"]["location"][1] - 1,
            }
            self.assertEqual(len(set(limits.values())), len(limits))
            for field, limit in limits.items():
                identifier = f"v6-truncated-{pool}-{field}"
                with self.subTest(case=identifier):
                    self.assertEqual(self.by_id[identifier]["request"]["limit"], limit)
                    self.assertEqual(self.by_id[identifier]["expected"]["code"], "truncated")
        sapling = rich["sapling"]
        sapling_limits = {
            "spend-effect": sapling["spends"][0]["location"][1] - 1,
            "tail-balance": sapling["valueBalance"]["location"][1] - 1,
            "tail-anchor": sapling["sharedAnchor"]["location"][1] - 1,
            "tail-spend-proof": sapling["spends"][0]["proof"]["location"][1] - 1,
            "tail-spend-auth-signature": sapling["spends"][0]["spendAuthSig"]["location"][1] - 1,
            "tail-output-proof": sapling["outputs"][0]["proof"]["location"][1] - 1,
            "tail-binding-signature": sapling["bindingSig"]["location"][1] - 1,
        }
        for field, limit in sapling_limits.items():
            identifier = f"v6-truncated-sapling-{field}"
            with self.subTest(case=identifier):
                self.assertEqual(self.by_id[identifier]["request"]["limit"], limit)
                self.assertEqual(self.by_id[identifier]["expected"]["code"], "truncated")
        output_only = self.by_id["v6-sapling-output-only"]["expected"]["view"]["sapling"]
        self.assertEqual(self.by_id["v6-truncated-sapling-output-only-proof"]["request"]["limit"],
                         output_only["outputs"][0]["proof"]["location"][1] - 1)
        self.assertEqual(self.by_id["v6-truncated-sapling-output-only-tail"]["request"]["limit"],
                         output_only["bindingSig"]["location"][1] - 1)
        action_width = self.by_id["v6-action-count-252-253"]["expected"]["view"]
        self.assertEqual((action_width["orchard"]["actionCount"]["value"],
                          action_width["ironwood"]["actionCount"]["value"]), (252, 253))
        self.assertEqual((action_width["orchard"]["actionCount"]["wireHex"],
                          action_width["ironwood"]["actionCount"]["wireHex"]), ("fc", "fdfd00"))
        proof_width = self.by_id["v6-proof-length-65535-65536"]["expected"]["view"]
        self.assertEqual((proof_width["orchard"]["proofLength"]["value"],
                          proof_width["ironwood"]["proofLength"]["value"]), (65535, 65536))
        self.assertEqual((proof_width["orchard"]["proofLength"]["wireHex"],
                          proof_width["ironwood"]["proofLength"]["wireHex"]), ("fdffff", "fe00000100"))
        for identifier in ("v6-noncanonical-orchard-count-fe", "v6-noncanonical-ironwood-count-ff",
                           "v6-noncanonical-orchard-proof-length-fe", "v6-noncanonical-ironwood-proof-length-ff"):
            with self.subTest(case=identifier):
                self.assertEqual(self.by_id[identifier]["expected"]["code"], "nonCanonical")
        proof_width_252 = self.by_id["v6-proof-length-252-253"]["expected"]["view"]
        self.assertEqual((proof_width_252["orchard"]["proofLength"]["wireHex"],
                          proof_width_252["ironwood"]["proofLength"]["wireHex"]), ("fc", "fdfd00"))
        nonminimal = {
            "v6-noncanonical-orchard-count-fe": ("orchard-action-count", "fe01000000"),
            "v6-noncanonical-ironwood-count-ff": ("ironwood-action-count", "ff0100000000000000"),
            "v6-noncanonical-orchard-proof-length-fe": ("orchard-proof-length", "fe01000000"),
            "v6-noncanonical-ironwood-proof-length-ff": ("ironwood-proof-length", "ff0100000000000000"),
        }
        for identifier, (position, wire) in nonminimal.items():
            with self.subTest(case=identifier):
                self.assertEqual(self.by_id[identifier]["provenance"],
                                 {"kind": "noncanonical-compactsize", "position": position, "wire": wire})


class V6OriginalReferenceControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        if ORIGINALS is None:
            raise unittest.SkipTest("supply --originals for immutable V6 integration")
    def test_retained_originals_have_frozen_manifest_index_block_and_slice_bindings(self) -> None:
        assert ORIGINALS is not None
        rows = fixtures.retained_cases(ORIGINALS)
        self.assertEqual([row["id"] for row in rows], [row[0] for row in reference.RETAINED.values()])
        self.assertEqual({row["provenance"]["height"] for row in rows}, {420, 424, 425, 429})
        for row in rows:
            with self.subTest(case=row["id"]):
                self.assertEqual(row["expected"]["status"], "ok")
                self.assertEqual(row["expected"]["view"]["source"]["location"], row["provenance"]["transactionLocation"])
                self.assertTrue(_strict_equal(reference.observe(row["request"]), row["expected"]))

    def test_native_cases_remain_original_or_single_explicit_original_byte_edits(self) -> None:
        assert ORIGINALS is not None
        rows = fixtures.native_cases(fixtures.retained_cases(ORIGINALS))
        self.assertEqual(tuple(row["id"] for row in rows), fixtures.NATIVE_CASE_IDS)
        for row in rows:
            with self.subTest(case=row["id"]):
                self.assertIn(row["sourceMode"], {"original", "wrapper-original-suffix", "original-edit"})
                self.assertEqual(set(row["request"]), {"id", "mode", "bytes", "start", "limit"})


def _main() -> None:
    global ORIGINALS
    arguments = sys.argv[1:]
    if arguments[:1] == ["--originals"]:
        if len(arguments) < 2:
            raise SystemExit("--originals requires a corpus path")
        ORIGINALS = Path(arguments[1]).resolve()
        del arguments[:2]
    sys.argv[1:] = arguments
    unittest.main()


if __name__ == "__main__":
    _main()
