#!/usr/bin/env python3
"""Adversarial controls for the ordinary ZIP 229 original-byte gate."""
from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import historical_v6_bytes as gate
import v6_cases
import v6_reference
from integrity import read_contract
from observations import identity
from qualification import QualificationError


class V6OriginalRunnerControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.synthetic = v6_cases.cases()
        cls.mixed = next(case for case in cls.synthetic if case["id"] == gate.POISON_CASE)
        cls.multiple_v6 = gate.expected_case(cls.mixed["request"])

    @staticmethod
    def _with_duplicate_substitute(rows: list[dict], omitted: str, substitute: str) -> list[dict]:
        changed = [deepcopy(row) for row in rows if row["id"] != omitted]
        changed.append(deepcopy(next(row for row in rows if row["id"] == substitute)))
        return changed

    @staticmethod
    def _copy_inputs(destination: Path) -> None:
        for bound in gate.input_identities(ROOT, None, None):
            source = Path(bound["path"])
            target = destination / source.relative_to(ROOT)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)

    def test_case_inventory_rejects_all_omitted_pool_and_multiple_v6_substitutions(self) -> None:
        with self.assertRaisesRegex(QualificationError, r"V6 synthetic source cases inventory differs.*missing="):
            gate.prepare_cases([], [])

        with self.assertRaisesRegex(QualificationError, r"V6 immutable original cases inventory differs.*missing="):
            gate.prepare_cases(deepcopy(self.synthetic), [])

        for omitted, substitute in (
            ("v6-pool-equal-width-distinct", "v6-presence-empty"),
            ("v6-mixed-all-formats-two-v6", "v6-presence-empty"),
        ):
            changed = self._with_duplicate_substitute(self.synthetic, omitted, substitute)
            with self.subTest(omitted=omitted), self.assertRaisesRegex(
                    QualificationError, rf"missing=.*{omitted}.*duplicate=.*{substitute}"):
                gate.prepare_cases(changed, [])

    def test_native_inventory_rejects_omitted_or_duplicate_originals(self) -> None:
        originals = [{"id": identifier} for identifier in gate.RETAINED]
        omitted, substitute = "v6-retained-h424-dual", "v6-retained-h420-ironwood-only"
        missing = [row for row in originals if row["id"] != omitted]
        for rows, diagnostic in (
            (missing, rf"missing=.*{omitted}"),
            ([*missing, {"id": substitute}], rf"missing=.*{omitted}.*duplicate=.*{substitute}"),
        ):
            with self.subTest(rows=rows), self.assertRaisesRegex(
                    QualificationError, rf"V6 native original inputs inventory differs: .*{diagnostic}"):
                gate.native_plan(rows, cases=[])

        native_ids = [*gate.NATIVE_ORIGINALS, gate.NATIVE_PREFIX, gate.NATIVE_TRAILING, *gate.NATIVE_REFUSALS]
        for omitted in ("v6-native-transform-unknown-branch", "v6-native-transform-v6-unsupported-branch"):
            jobs = [{"id": identifier} for identifier in native_ids if identifier != omitted]
            with self.subTest(omitted=omitted), self.assertRaisesRegex(
                    QualificationError, rf"V6 native requests inventory differs: .*missing=.*{omitted}"):
                gate.native_plan(originals, cases=jobs)

    def test_genuine_multiple_v6_positive_precedes_all_poison_controls(self) -> None:
        source = v6_reference.observe(self.mixed["request"])
        self.assertEqual(source["status"], "ok")
        self.assertEqual(source["id"], gate.POISON_CASE)
        self.assertEqual(
            [row["v6"]["source"]["wireHex"] for row in self.multiple_v6["view"]["transactions"] if row["v6"] is not None],
            [row["v6"]["source"]["wireHex"] for row in source["view"]["transactions"] if row["v6"] is not None])

        expected = [deepcopy(self.multiple_v6)]
        observed = [deepcopy(self.multiple_v6)]
        gate.reconcile(expected, observed, gate.LEAN_RUN)
        controls = gate._consume_poisons(expected, observed)

        self.assertEqual([row["id"] for row in controls], [f"v6-{name}" for name in gate.POISONS])
        self.assertTrue(all(row["case"] == gate.POISON_CASE and row["executions"] == 1 for row in controls))

    def test_poison_consumer_rejects_missing_duplicate_or_wrong_target(self) -> None:
        expected = [deepcopy(self.multiple_v6)]
        observed = [deepcopy(self.multiple_v6)]
        actual = list(gate.challenge_observations(observed))
        duplicate_fault = next(row for row in actual if row[0] == "duplicate-index")
        fabricated = [("copied-view", duplicate_fault[1]), *actual[1:]]
        challenges = (
            (actual[:-1], r"V6 live observation poisons inventory differs.*missing=.*whole-record-substitution"),
            ([*actual[:-1], actual[0]], r"V6 live observation poisons inventory differs.*duplicate=.*copied-view"),
            (fabricated, r"copied-view: comparator rejected at wrong target"),
        )
        for replacement, diagnostic in challenges:
            with self.subTest(diagnostic=diagnostic), patch.object(gate, "challenge_observations", return_value=replacement), \
                    self.assertRaisesRegex(QualificationError, diagnostic):
                gate._consume_poisons(expected, observed)

    def test_reconcile_rejects_duplicate_ids_types_and_unexpected_records(self) -> None:
        expected = [deepcopy(self.multiple_v6)]
        unexpected = gate.expected_case(next(case for case in self.synthetic if case["id"] == "v6-mixed-repeated-identical-v6")["request"])
        for observed, diagnostic in (
            ([], r"missing=.*v6-mixed-all-formats-two-v6"),
            ([deepcopy(self.multiple_v6), deepcopy(self.multiple_v6)], r"duplicate=.*v6-mixed-all-formats-two-v6"),
            ([unexpected], r"missing=.*v6-mixed-all-formats-two-v6.*unexpected=.*v6-mixed-repeated-identical-v6"),
            ([{"id": 1}], r"malformed response IDs"),
        ):
            with self.subTest(diagnostic=diagnostic), self.assertRaisesRegex(QualificationError, diagnostic):
                gate.reconcile(expected, observed, gate.LEAN_RUN)

    def test_invoke_rejects_unbound_or_duplicate_json_process_evidence(self) -> None:
        executable = identity(Path(sys.executable).resolve(), executable=True)
        request = deepcopy(self.mixed["request"])

        def missing_launch(_root, _output, _label, _argv, _launches, *, timeout, stdin):
            self.assertEqual(timeout, 120)
            self.assertTrue(stdin.is_file())

        def duplicate_json(_root, output, label, argv, launches, *, timeout, stdin):
            self.assertEqual(timeout, 120)
            stdout, stderr = (output / f"{label}.{stream}.log" for stream in ("stdout", "stderr"))
            stdout.write_text('[{"id":"first","id":"second"}]\n', encoding="utf-8")
            stderr.touch()
            launches.append({"label": label, "command": argv, "exitCode": 0, "timedOut": False,
                            "stdin": identity(stdin), "stdout": identity(stdout), "stderr": identity(stderr)})

        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            with patch.object(gate, "run_process", missing_launch), self.assertRaisesRegex(
                    QualificationError, r"missing or duplicate invocation"):
                gate.invoke(ROOT, output, gate.LEAN_RUN, executable, [request], [], [])

        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            with patch.object(gate, "run_process", duplicate_json), self.assertRaisesRegex(
                    QualificationError, r"not strict JSON: duplicate JSON key"):
                gate.invoke(ROOT, output, gate.LEAN_RUN, executable, [request], [], [])

    def test_binding_consumer_rejects_stale_source_dependency_and_executable(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            copied_root = Path(work) / "inputs"
            self._copy_inputs(copied_root)
            executable = Path(work) / "v6-observer"
            shutil.copyfile(Path(sys.executable).resolve(), executable)
            executable.chmod(0o700)
            contract = read_contract(copied_root / "requirements/current-contract.json")["digest"]
            binding = gate.bind_inputs(copied_root, None, [executable], source="bound-source")
            gate.require_current_bindings(binding, contract=contract, source="bound-source")

            with self.assertRaisesRegex(QualificationError, r"selected contract or source closure differs"):
                gate.require_current_bindings(binding, contract=contract, source="stale-source")

            dependency = copied_root / "toolchains.lock.toml"
            dependency.write_bytes(dependency.read_bytes() + b"\n# stale dependency control\n")
            with self.assertRaisesRegex(QualificationError, r"bound inputs identity changed"):
                gate.require_current_bindings(binding, contract=contract, source="bound-source")

            binding = gate.bind_inputs(copied_root, None, [executable], source="bound-source")
            executable.write_bytes(executable.read_bytes() + b"\0")
            with self.assertRaisesRegex(QualificationError, r"bound executables identity changed"):
                gate.require_current_bindings(binding, contract=contract, source="bound-source")

    def test_mutation_consumer_rejects_missing_or_fabricated_work(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            with self.assertRaisesRegex(QualificationError, r"V6 compiled mutations inventory differs.*missing="):
                gate.consume_mutations(ROOT, Path(work), [], [])

            compiler = identity(Path(sys.executable).resolve(), executable=True)
            witness = identity(ROOT / "lean/Tests/WireV6Mutations.lean")
            fabricated = [
                {"id": identifier, "class": category, "outcome": outcome, "executions": 1,
                 "witness": witness, "compiler": compiler, "independentWitnesses": list(expected_checks),
                 "commands": [], "diagnostics": []}
                for identifier, (category, outcome, expected_checks) in gate.MUTATIONS.items()
            ]
            with self.assertRaisesRegex(QualificationError, r"missing build and witness executions"):
                gate.consume_mutations(ROOT, Path(work), fabricated, [])


if __name__ == "__main__":
    unittest.main()
