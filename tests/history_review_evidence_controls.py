#!/usr/bin/env python3
"""Adversarial controls for the History review evidence consumers."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

from history_mmr_component import expected_run, validate
from history_review_evidence import CASE_PREFIX, STAGE_CASES, load_json, validate_cases, validate_timestamp_mutant


ROOT = Path(__file__).resolve().parents[1]
SNAPSHOT = (0, "snapshots", 5)  # Synthetic V1, eleven leaves.
ROOT_FIELD = (*SNAPSHOT, "root")
PEAKS = (*SNAPSHOT, "peaks")
ENTRY = (*PEAKS, 0, "entry")


def framed(rows):
    return "\n".join(CASE_PREFIX + json.dumps(row) for row in rows)


def at(value, path):
    for key in path:
        value = value[key]
    return value


class TimestampObservationControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        def fixture(minimum_time):
            return [expected_run(version, public, minimum_time=minimum_time)
                    for version in (1, 2, 3) for public in (False, True)]

        cls.healthy = fixture(False)
        cls.mutant = fixture(True)

    def test_full_scope_healthy_and_minimum_timestamp_positives(self):
        validate(self.healthy)
        report = validate_timestamp_mutant(ROOT, self.mutant)
        self.assertEqual((report["expectedFirstTime"], report["observedFirstTime"]), (100, 93))
        self.assertEqual(report["expectedRoot"], at(self.healthy, ROOT_FIELD))
        self.assertEqual(report["observedRoot"], at(self.mutant, ROOT_FIELD))
        self.assertNotEqual(report["expectedRoot"], report["observedRoot"])
        with self.assertRaises(ValueError):
            validate_timestamp_mutant(ROOT, self.healthy)
        with self.assertRaises(ValueError):
            validate(self.mutant)

    def test_poison_inventory(self):
        absent = object()
        peaks = at(self.mutant, PEAKS)
        entry = at(self.mutant, ENTRY)
        detached = self.mutant[0]["snapshots"][4]["root"]
        requests = self.mutant[5]["requests"]
        for name, path, replacement in (
            ("null root", ROOT_FIELD, None),
            ("missing root", ROOT_FIELD, absent),
            ("nonhex root", ROOT_FIELD, "zz" * 32),
            ("short root", ROOT_FIELD, "00" * 31),
            ("long root", ROOT_FIELD, "00" * 33),
            ("unbound zero root", ROOT_FIELD, "00" * 32),
            ("detached valid root", ROOT_FIELD, detached),
            ("cache truncated at separating metadata", ENTRY, entry[:90]),
            ("missing entry", (*PEAKS, 1, "entry"), absent),
            ("wrong entry width", ENTRY, entry + "00"),
            ("wrong entry type", ENTRY, list(bytes.fromhex(entry))),
            ("wrong same-width entry", ENTRY, "01" + entry[2:]),
            ("wrong peak order", PEAKS, peaks[::-1]),
            ("single peak instead of three", PEAKS, peaks[:1]),
            ("duplicate peak", PEAKS, [peaks[0], peaks[0], peaks[2]]),
            ("absent branch", (0, "branch"), absent),
            ("wrong branch", (0, "branch"), self.mutant[1]["branch"]),
            ("version coerced to bool", (0, "version"), True),
            ("publicCache coerced to int", (0, "publicCache"), 0),
            ("leaf count coerced to float", (*SNAPSHOT, "leafCount"), 11.0),
            ("duplicate checkpoint", (0, "snapshots", 4), at(self.mutant, SNAPSHOT)),
            ("omitted checkpoint", (0, "snapshots"), self.mutant[0]["snapshots"][:-1]),
            ("missing context", (0,), absent),
            ("duplicate context", (0,), self.mutant[1]),
            ("missing cache control", (1, "cacheControls"), self.mutant[1]["cacheControls"][:-1]),
            ("capacity root not bound", (5, "capacity", "cache", "root"), detached),
            ("wrong right bag", (5, "rightBag"), detached),
            ("request loss", (5, "requests"), requests[:-1]),
            ("request duplication at unchanged count", (5, "requests", 1), requests[0]),
            ("request message changed", (5, "requests", 0, 0, "input"), "00"),
        ):
            with self.subTest(name=name):
                observed = deepcopy(self.mutant)
                parent = at(observed, path[:-1])
                if replacement is absent:
                    del parent[path[-1]]
                else:
                    parent[path[-1]] = replacement
                with self.assertRaises(ValueError):
                    validate_timestamp_mutant(ROOT, observed)

    def test_review_reproduction_truncated_payload(self):
        for digest in (None, "00" * 32):
            payload = [{"snapshots": [{"leafCount": 11, "root": digest, "peaks": [
                {"index": 14, "entry": (bytes(41) + (93).to_bytes(4, "little")).hex()},
                {"index": 17}, {"index": 18},
            ]}]}]
            with self.subTest(root=digest), self.assertRaises(ValueError):
                validate_timestamp_mutant(ROOT, payload)


class CaseInventoryControls(unittest.TestCase):
    def test_exact_inventory_handles_unrelated_diagnostics(self):
        self.assertEqual(validate_cases("compiler diagnostic\n" + framed(STAGE_CASES[::-1]), STAGE_CASES),
                         STAGE_CASES)

    def test_every_individual_omission_and_substitution(self):
        for index, row in enumerate(STAGE_CASES):
            with self.subTest(case=row["id"]):
                other = STAGE_CASES[(index + 1) % len(STAGE_CASES)]
                remaining = STAGE_CASES[:index] + STAGE_CASES[index + 1:]
                for bad in (remaining, [*remaining, other], [*remaining, dict(other, id=row["id"])],
                            [*remaining, dict(row, id="not-a-case")]):
                    with self.assertRaises(ValueError):
                        validate_cases(framed(bad), STAGE_CASES)

    def test_whole_family_cannot_disappear_or_be_replaced_by_markers(self):
        for stdout in ("", "history-case\n", CASE_PREFIX + "\n", "\n".join(r["id"] for r in STAGE_CASES)):
            with self.subTest(stdout=stdout), self.assertRaises(ValueError):
                validate_cases(stdout, STAGE_CASES)

    def test_different_echo_and_same_error_is_not_the_named_case(self):
        rows = deepcopy(STAGE_CASES)
        role = next(row for row in rows if row["id"] == "wrong-role")
        role["exchanges"][0][0]["request"]["stage"] = "historyRoot"
        with self.assertRaises(ValueError):
            validate_cases(framed(rows), STAGE_CASES)

    def test_duplicate_keys_and_numeric_coercions_are_not_evidence(self):
        with self.assertRaises(ValueError):
            load_json('[{"peaks":[{"entry":"00","entry":"11"}]}]')
        self.assertRaises(ValueError, load_json, '[NaN]')
        cases = [{"id": "shape", "index": 1, "verified": True}]
        for payload in ('{"id":"shape","id":"shape","index":1,"verified":true}',
                        '{"id":"shape","index":1.0,"verified":true}',
                        '{"id":"shape","index":true,"verified":true}',
                        '{"id":"shape","index":1,"verified":1}',
                        '[{"id":"shape","index":1,"verified":true}]'):
            with self.subTest(payload=payload), self.assertRaises(ValueError):
                validate_cases(CASE_PREFIX + payload, cases)


if __name__ == "__main__":
    unittest.main()
