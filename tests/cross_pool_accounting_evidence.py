#!/usr/bin/env python3
"""Static controls for the cross-pool accounting evidence consumer."""
from contextlib import contextmanager
from copy import deepcopy
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

import cross_pool_accounting_evidence as accounting
from qualification import ProcessDeadline, ProcessSupervisionError, QualificationError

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

    def test_source_witnesses_reject_wrong_sign_schedule_and_fee_stage(self):
        cases = reference_cases()
        gross = cases["gross-sprout-invalid"]
        self.assertEqual((gross["release_sum"], gross["deposit_sum"], gross["net_delta"]), (200, 199, -1))
        deferred = cases["deferred-predebit-unresolved"]
        self.assertEqual((deferred["previous_deferred"], deferred["contribution"], deferred["disbursement"],
                          deferred["net_change"], deferred["predebit_amount"], deferred["installed_after"]),
                         (9, 1, 10, -9, -1, 0))
        for case, field, altered in (
            ("gross-sprout-invalid", "net_delta", 1),
            ("gross-sprout-invalid", "flows", list(reversed(gross["flows"]))),
            ("deferred-predebit-unresolved", "contribution", 11),
            ("deferred-predebit-unresolved", "installed_after", 10),
            ("checked-add-boundary", "stage", "fee-bound"),
        ):
            with self.subTest(case=case, field=field):
                candidate = deepcopy(cases)
                candidate[case][field] = altered
                with self.assertRaisesRegex(QualificationError, rf"{case}\.{field}"):
                    _validate_source({"schema": SOURCE_SCHEMA, "cases": candidate})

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


@contextmanager
def _isolated_fixture(_root, work, _edits, receipt):
    """Stub compilation, not the evidence classifier or the JSON reader."""
    candidate = work / "mock-lean"
    binary = candidate / ".lake/build/bin" / accounting.SOURCE_TARGET
    binary.parent.mkdir(parents=True)
    binary.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
    binary.chmod(0o755)
    diff = work / "mock.diff"
    diff.write_text("Test-only process boundary\n", encoding="utf-8")
    receipt["patch"] = accounting.identity(diff)
    yield candidate


class ArithmeticMutationClassifier(unittest.TestCase):
    name = "source-only-drop-ironwood"
    target_case = "ironwood-source-execution"
    positive = "complete-contribution-inventory"

    def intended_document(self):
        cases = reference_cases()
        cases[self.target_case].update(source_correct=False, source_value_out=0, outcome="rejected")
        return {"schema": SOURCE_SCHEMA, "cases": cases}

    def run_report(self, supplied, classification, diagnostic):
        def capture(_root, output, label, _argv, _commands, **_options):
            if isinstance(supplied, Exception):
                raise supplied
            stdout = output / f"{label}.stdout.log"
            stdout.write_text(supplied if isinstance(supplied, str) else json.dumps(supplied), encoding="utf-8")
            return "", str(stdout), 0

        with TemporaryDirectory() as directory, \
             patch.object(accounting, "isolated_lean", _isolated_fixture), \
             patch.object(accounting, "build_lean"), \
             patch.object(accounting, "run_process", side_effect=capture):
            path = Path(directory)

            def invoke():
                return accounting._run_mutation(path, path, self.name, "source-only", (),
                                                target=accounting.SOURCE_TARGET)

            if classification == "behavioral-kill":
                receipt, _, _ = invoke()
            else:
                with self.assertRaisesRegex(QualificationError, diagnostic) as error:
                    invoke()
                self.assertEqual(error.exception.classification, classification)
                receipt = json.loads((path / self.name / "receipt.json").read_bytes())
            self.assertEqual(receipt["outcome"], classification)
            self.assertRegex(receipt["diagnostic"], diagnostic)
            return receipt

    def test_mutation_refuses_incomplete_or_substituted_inventory(self):
        partial = {"schema": SOURCE_SCHEMA, "cases": {
            self.target_case: {"stage": "transaction-value-out", "source_correct": False}}}
        missing, substituted = self.intended_document(), self.intended_document()
        del missing["cases"][self.positive]
        substituted["cases"]["foreign-at-same-count"] = substituted["cases"].pop(self.positive)
        for label, document in (("partial", partial), ("missing positive", missing), ("substituted", substituted)):
            with self.subTest(label=label):
                self.run_report(document, "structural-evidence-failure", "case inventory differs")

    def test_mutation_refuses_wrong_schema_types_and_duplicate_keys(self):
        wrong_schema, wrong_type = self.intended_document(), self.intended_document()
        wrong_schema["schema"] = "foreign"
        wrong_type["cases"][self.target_case]["source_correct"] = 0
        duplicate = json.dumps(self.intended_document()).replace(
            f'"{self.target_case}":', f'"{self.target_case}": {{}}, "{self.target_case}":', 1)
        for document, diagnostic in ((wrong_schema, "schema differs"), (wrong_type, "source_correct"),
                                     (duplicate, "duplicate JSON key")):
            with self.subTest(diagnostic=diagnostic):
                self.run_report(document, "structural-evidence-failure", diagnostic)

    def test_mutation_refuses_reject_all_unrelated_change_and_wrong_stage(self):
        reject_all, unrelated, wrong_stage = (self.intended_document() for _ in range(3))
        for row in reject_all["cases"].values():
            row["outcome"] = "rejected"
        unrelated["cases"][self.target_case]["expected_value_out"] = 7
        wrong_stage["cases"][self.target_case]["stage"] = "different-stage"
        for document, diagnostic in ((reject_all, "unchanged positive.*outcome"),
                                     (unrelated, "expected_value_out"), (wrong_stage, "stage")):
            with self.subTest(diagnostic=diagnostic):
                self.run_report(document, "invalid-experiment", diagnostic)

    def test_mutation_separates_execution_failure_and_blocked_run(self):
        self.run_report(QualificationError("probe exited without the required report"),
                        "unrelated-execution-failure", "probe exited")
        self.run_report(ProcessDeadline("probe timed out"), "blocked", "timed out")
        self.run_report(ProcessSupervisionError("cannot enumerate children"), "blocked", "cannot enumerate children")

    def test_mutation_requires_precise_impact_and_unchanged_positive(self):
        receipt = self.run_report(self.intended_document(), "behavioral-kill", "exact impact")
        self.assertEqual((receipt["witness"], receipt["stage"]), (self.target_case, "transaction-value-out"))
        self.assertEqual(receipt["unaffectedPositive"], {
            "id": self.positive, "observation": reference_cases()[self.positive]})
        self.assertEqual(receipt["inventory"]["caseIds"], sorted(reference_cases()))
        self.assertEqual(receipt["semanticChanges"][self.target_case]["fields"]["source_value_out"],
                         {"before": 6, "after": 0})


if __name__ == "__main__":
    unittest.main()
