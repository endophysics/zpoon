#!/usr/bin/env python3
"""Static controls for the cross-pool accounting evidence consumer."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from cross_pool_accounting_evidence import (
    MUTATION_IDS,
    PROJECTION_SCHEMA,
    SOURCE_SCHEMA,
    _evidence_controls,
    _mutations,
    _projection_mutations,
    _validate_projection,
    _validate_source,
    reference_cases,
    reference_projection_cases,
)


class CrossPoolAccountingEvidenceControls(unittest.TestCase):
    def test_source_inventory_is_complete_and_separating(self):
        cases = reference_cases()
        document = {"schema": SOURCE_SCHEMA, "cases": cases}
        self.assertEqual(_validate_source(document), cases)
        self.assertEqual(cases["complete-contribution-inventory"]["flows"][3],
                         {"release": 7, "deposit": 0, "delta": -7})
        self.assertEqual(cases["complete-contribution-inventory"]["flows"][4],
                         {"release": 0, "deposit": 6, "delta": 6})

    def test_source_consumer_rejects_omission_and_same_count_substitution(self):
        document = {"schema": SOURCE_SCHEMA, "cases": deepcopy(reference_cases())}
        controls = _evidence_controls(document)
        self.assertEqual(controls, {
            "omission": "cross-pool source case inventory differs",
            "same-count-substitution": "cross-pool source case inventory differs",
        })

    def test_projection_inventory_keeps_pool_association_and_gross_flows(self):
        cases = reference_projection_cases()
        document = {"schema": PROJECTION_SCHEMA, "cases": cases}
        self.assertEqual(_validate_projection(document), cases)
        modern = cases["projection-modern-distinct"]
        self.assertEqual(modern["orchard"], {"release": 7, "deposit": 0, "delta": -7})
        self.assertEqual(modern["ironwood"], {"release": 0, "deposit": 6, "delta": 6})
        self.assertEqual(cases["projection-ironwood-not-orchard"]["orchard_delta"], -7)
        legacy = cases["projection-legacy-nonzero"]
        self.assertEqual(legacy["transparent"], {"release": 30, "deposit": 22, "delta": -8})
        self.assertEqual(legacy["sprout"], {"release": 8, "deposit": 5, "delta": -3})
        self.assertEqual(legacy["sapling"], {"release": 0, "deposit": 2, "delta": 2})
        self.assertEqual(cases["projection-ironwood-not-orchard"]["ironwood_delta"], 6)

    def test_mutation_inventory_covers_each_separating_arithmetic_role(self):
        mutations = {**_mutations(), **_projection_mutations()}
        self.assertEqual(tuple(mutations), MUTATION_IDS)
        self.assertIn("coupled-drop-ironwood", mutations)
        self.assertIn("coupled-double-ironwood", mutations)
        self.assertIn("coupled-sign-erases-intermediate", mutations)
        self.assertIn("coupled-gross-erases-stage", mutations)
        self.assertIn("execution-erases-signed-prefix", mutations)
        self.assertIn("installed-omits-individual-bound", mutations)
        self.assertIn("installed-doubles-deferred", mutations)
        self.assertIn("issued-drops-frozen-sprout", mutations)
        self.assertIn("issued-counts-reserve", mutations)


if __name__ == "__main__":
    unittest.main()
