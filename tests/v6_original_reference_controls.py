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
