#!/usr/bin/env python3
"""Adversarial ZIP 229 controls; build the V6 mutation targets before running."""
from __future__ import annotations

import difflib
import json
import os
from copy import deepcopy
from pathlib import Path
import shutil
import subprocess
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
from lean_artifacts import module_files, search_path
from lean_header import read_header
from observations import identity
from qualification import QualificationError
import v6_mutation_evidence as mutation_evidence
import v6_wire_mutations
import v6_writer_cases
from v5_wire_mutations import compilation_order, mutation_closure, seed_overlay


class V6OriginalRunnerControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.synthetic = v6_cases.cases()
        cls.mixed = next(case for case in cls.synthetic if case["id"] == gate.POISON_CASE)
        cls.multiple_v6 = gate.expected_case(cls.mixed["request"])
        cls.lake, cls.compiler = mutation_evidence.select_tools(ROOT / "lean")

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

    @staticmethod
    def _replace_artifact(artifacts: list[dict], before: dict, after: dict) -> None:
        artifacts[artifacts.index(before)] = after

    @staticmethod
    def _step(case: Path, label: str, command: list[str], exit_code: int, timeout: int,
              artifacts: list[dict], *, stdout: bytes = b"", stderr: bytes = b"") -> dict:
        stdout_path = case / f"{label}.stdout.log"
        stderr_path = case / f"{label}.stderr.log"
        stdout_path.write_bytes(stdout)
        stderr_path.write_bytes(stderr)
        row = {"label": label, "command": command, "exitCode": exit_code, "timedOut": False,
               "timeoutSeconds": timeout, "stdout": identity(stdout_path), "stderr": identity(stderr_path)}
        artifacts.extend((row["stdout"], row["stderr"]))
        return row

    @classmethod
    def _mutation_campaign(cls, output: Path) -> tuple[list[dict], list[dict], str, dict]:
        output = output.resolve()
        lake, compiler = cls.lake, cls.compiler
        witness_path = ROOT / "lean" / v6_wire_mutations.WITNESS
        witness = identity(witness_path)
        artifacts: list[dict] = []
        baseline = output / "baseline"
        baseline.mkdir(parents=True)
        baseline_commands = [
            cls._step(baseline, "unchanged-literals",
                      [lake, "build", *v6_wire_mutations.BASELINE_TARGETS], 0, 120, artifacts,
                      stdout=b"warning: deprecation note quotes `error: build failed`\n"
                             b"Build completed successfully (2 jobs).\n"),
            cls._step(baseline, "unchanged-literal-evaluation",
                      [compiler["path"], "--json", str(v6_wire_mutations.WITNESS)], 0, 30, artifacts),
        ]
        rows = [{
            "id": mutation_evidence.MUTATION_IDS[0], "class": "unchanged-positive", "outcome": "accepted",
            "executions": 1, "independentWitnesses": list(mutation_evidence.MUTATIONS[
                mutation_evidence.MUTATION_IDS[0]][2]), "witness": witness, "compiler": compiler,
            "compiledModules": len(v6_wire_mutations.BASELINE_TARGETS), "commands": baseline_commands,
            "diagnostics": [],
        }]
        lean = ROOT / "lean"
        # Synthetic diagnostic receipts still need real outputs of the selected mutants.
        build = lean / ".lake/build/lib/lean"
        for identifier, category, transforms, rebuild, checks in v6_wire_mutations.experiments():
            case = output / identifier
            source = case / "source"
            overlay = case / "oleans"
            source.mkdir(parents=True)
            overlay.mkdir()
            rebuild = mutation_closure(lean, rebuild, rebuild | {v6_wire_mutations.WITNESS}) - {
                v6_wire_mutations.WITNESS}
            order = compilation_order(lean, rebuild)
            seed_overlay(build, overlay, {relative.with_suffix(".olean") for relative in order})
            patch = []
            modules = []
            for relative in order:
                original = (lean / relative).read_text(encoding="utf-8")
                candidate = transforms[relative](original) if relative in transforms else original
                if relative in transforms:
                    patch.extend(difflib.unified_diff(original.splitlines(keepends=True),
                                                      candidate.splitlines(keepends=True),
                                                      f"a/lean/{relative}", f"b/lean/{relative}"))
                source_path = source / relative
                source_path.parent.mkdir(parents=True, exist_ok=True)
                source_path.write_text(candidate, encoding="utf-8")
                olean_path = (overlay / relative).with_suffix(".olean")
                olean_path.parent.mkdir(parents=True, exist_ok=True)
                subprocess.run([compiler["path"], "--json", "--root=" + str(source), "-o", str(olean_path),
                                str(source_path)], cwd=lean, env=os.environ | {"LEAN_PATH": search_path(lean, overlay)},
                               check=True, capture_output=True, timeout=35)
                companions = {suffix: identity(path) for suffix, path in module_files(olean_path).items()
                              if suffix != ".olean"} if read_header(candidate).is_module else {}
                module = {"module": relative.as_posix(), "source": identity(source_path),
                          "olean": identity(olean_path), "companions": companions}
                modules.append(module)
                artifacts.extend((module["source"], module["olean"], *companions.values()))
            patch_path = case / "mutation.diff"
            patch_path.write_text("".join(patch), encoding="utf-8")
            patch_identity = identity(patch_path)
            artifacts.append(patch_identity)
            commands = []
            for index, relative in enumerate(order):
                label = "build-" + relative.with_suffix("").as_posix().replace("/", "-")
                source_path = source / relative
                olean_path = (overlay / relative).with_suffix(".olean")
                commands.append(cls._step(
                    case, label,
                    [compiler["path"], "--json", "--root=" + str(source), "-o", str(olean_path), str(source_path)],
                    0, 35, artifacts,
                    stdout=(b'{"severity":"warning","data":"known optional build warning"}\n'
                            b'{"severity":"information","data":"known build information"}\n') if index == 0 else b""))
            messages = [
                json.dumps({"severity": "information", "data": "known optional compiler information"}),
                *(json.dumps({"severity": "error",
                              "data": f"Expression\n  {check}\ndid not evaluate to `true`"}) for check in checks),
            ]
            commands.append(cls._step(case, "literal-witness",
                                      [compiler["path"], "--json", str(v6_wire_mutations.WITNESS)],
                                      1, 20, artifacts, stdout=("\n".join(messages) + "\n").encode()))
            rows.append({
                "id": identifier, "class": category, "outcome": "semantic-mismatch", "executions": 1,
                "independentWitnesses": list(checks), "witness": witness, "compiler": compiler,
                "compiledModules": len(order), "rebuildModules": [path.as_posix() for path in sorted(rebuild)],
                "modules": modules, "patch": patch_identity, "commands": commands,
                "diagnostics": [f"Expression\n  {check}\ndid not evaluate to `true`" for check in checks],
            })
        return rows, artifacts, lake, compiler

    def _healthy_campaign(self, output: Path) -> tuple[list[dict], list[dict], str, dict]:
        rows, artifacts, lake, compiler = self._mutation_campaign(output)
        gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)
        return rows, artifacts, lake, compiler

    @staticmethod
    def _replace_bound_file(row: dict, key: str, artifacts: list[dict], content: bytes) -> None:
        old = row[key]
        path = Path(old["path"])
        path.write_bytes(content)
        row[key] = identity(path)
        V6OriginalRunnerControls._replace_artifact(artifacts, old, row[key])

    @staticmethod
    def _replace_witness_stdout(row: dict, artifacts: list[dict], content: bytes) -> None:
        V6OriginalRunnerControls._replace_bound_file(row["commands"][-1], "stdout", artifacts, content)

    @staticmethod
    def _mutant(rows: list[dict], identifier: str) -> dict:
        return next(row for row in rows if row["id"] == identifier)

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
        compiler = identity(Path(sys.executable).resolve(), executable=True)
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            with self.assertRaisesRegex(QualificationError, r"V6 compiled mutations inventory differs.*missing="):
                gate.consume_mutations(ROOT, output, [], [], lake="selected-lake", compiler=compiler)

            rows, artifacts, lake, compiler = self._mutation_campaign(output)
            rows[0]["commands"] = []
            with self.assertRaisesRegex(QualificationError, r"baseline command count differs"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_accepts_complete_hash_bound_evidence(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._mutation_campaign(output)
            gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_empty_hash_bound_witness(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._mutation_campaign(output)
            self._replace_witness_stdout(self._mutant(rows, "v6-missing-ironwood-count"), artifacts, b"")
            with self.assertRaisesRegex(QualificationError, r"empty semantic witness stdout"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_unrelated_hash_bound_witness_error(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._mutation_campaign(output)
            error = json.dumps({"severity": "error", "data": "unknown identifier `notTheWitness`"}).encode() + b"\n"
            self._replace_witness_stdout(self._mutant(rows, "v6-missing-ironwood-count"), artifacts, error)
            with self.assertRaisesRegex(QualificationError, r"witness diagnostic multiset differs"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_malformed_hash_bound_witness_json(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._mutation_campaign(output)
            self._replace_witness_stdout(self._mutant(rows, "v6-missing-ironwood-count"), artifacts, b"[]\n")
            with self.assertRaisesRegex(QualificationError, r"malformed diagnostic event"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_truncated_hash_bound_witness_json(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._mutation_campaign(output)
            self._replace_witness_stdout(self._mutant(rows, "v6-missing-ironwood-count"), artifacts,
                                         b'{"severity":"error",')
            with self.assertRaisesRegex(QualificationError, r"malformed diagnostic JSON line"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._mutation_campaign(output)
            mutant = self._mutant(rows, "v6-missing-ironwood-count")
            complete = Path(mutant["commands"][-1]["stdout"]["path"]).read_bytes()
            self._replace_witness_stdout(mutant, artifacts, complete.removesuffix(b"\n"))
            with self.assertRaisesRegex(QualificationError, r"unterminated diagnostic JSON line"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_contradictory_witness_stderr(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._mutation_campaign(output)
            step = self._mutant(rows, "v6-missing-ironwood-count")["commands"][-1]
            old = step["stderr"]
            path = Path(old["path"])
            path.write_bytes(b"compiler panic during elaboration\n")
            step["stderr"] = identity(path)
            self._replace_artifact(artifacts, old, step["stderr"])
            with self.assertRaisesRegex(QualificationError, r"unexpected witness stderr"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_extra_hash_bound_witness_error(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._mutation_campaign(output)
            mutant = self._mutant(rows, "v6-missing-ironwood-count")
            expected = mutant["diagnostics"][0]
            stdout = b"\n".join(json.dumps({"severity": "error", "data": message}).encode()
                                for message in (expected, expected)) + b"\n"
            self._replace_witness_stdout(mutant, artifacts, stdout)
            with self.assertRaisesRegex(QualificationError, r"witness diagnostic multiset differs"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_contradictory_claimed_witness_summary(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._mutation_campaign(output)
            self._mutant(rows, "v6-missing-ironwood-count")["diagnostics"] = []
            with self.assertRaisesRegex(QualificationError, r"claimed witness diagnostics differ"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_substituted_build_step(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._mutation_campaign(output)
            commands = self._mutant(rows, "v6-coupled-pool-substitution")["commands"]
            commands[0] = deepcopy(commands[1])
            with self.assertRaisesRegex(QualificationError, r"build-.* command differs"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_reordered_build_steps(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._mutation_campaign(output)
            commands = self._mutant(rows, "v6-coupled-pool-substitution")["commands"]
            commands[0], commands[1] = commands[1], commands[0]
            with self.assertRaisesRegex(QualificationError, r"build-.* command differs"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_duplicate_build_step(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._mutation_campaign(output)
            commands = self._mutant(rows, "v6-coupled-pool-substitution")["commands"]
            commands[1] = deepcopy(commands[0])
            with self.assertRaisesRegex(QualificationError, r"build-.* command differs"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_inconsistent_module_inventory(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._mutation_campaign(output)
            mutant = self._mutant(rows, "v6-coupled-field-order")
            mutant["rebuildModules"][-1] = mutant["rebuildModules"][0]
            with self.assertRaisesRegex(QualificationError, r"rebuilt module inventory differs"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_compiler_outside_selected_context(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work) / "mutations"
            output.mkdir()
            rows, artifacts, lake, compiler = self._mutation_campaign(output)
            foreign_path = Path(work) / "foreign-lean"
            shutil.copyfile(Path(compiler["path"]), foreign_path)
            foreign_path.chmod(0o700)
            foreign = identity(foreign_path, executable=True)
            for row in rows:
                row["compiler"] = foreign
                for command in row["commands"]:
                    if command["command"][0] == compiler["path"]:
                        command["command"][0] = foreign["path"]
            with self.assertRaisesRegex(QualificationError, r"wrong baseline context"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_nonempty_irrelevant_patch(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._mutation_campaign(output)
            mutant = self._mutant(rows, "v6-missing-ironwood-count")
            patch = Path(mutant["patch"]["path"])
            old = mutant["patch"]
            patch.write_text("--- a/irrelevant\n+++ b/irrelevant\n@@ -1 +1 @@\n-old\n+new\n", encoding="utf-8")
            mutant["patch"] = identity(patch)
            self._replace_artifact(artifacts, old, mutant["patch"])
            with self.assertRaisesRegex(QualificationError, r"production mutation patch differs"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_proof_build_omission(self) -> None:
        identifier = "v6-coupled-cross-pool-proof-budget-association"
        proof = mutation_evidence.REQUIRED_PROOF_ROOTS[identifier][0]
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._mutation_campaign(output)
            mutant = self._mutant(rows, identifier)
            rebuild_index = mutant["rebuildModules"].index(proof)
            command_index = next(index for index, module in enumerate(mutant["modules"])
                                 if module["module"] == proof)
            mutant["rebuildModules"].pop(rebuild_index)
            mutant["modules"].pop(command_index)
            mutant["commands"].pop(command_index)
            mutant["compiledModules"] -= 1
            with self.assertRaisesRegex(QualificationError, r"required proof-root build omitted"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_producer_plan_omitting_an_intermediate_proof(self) -> None:
        identifier = "v6-coupled-cross-pool-proof-budget-association"
        proof = Path("Zcash/Transaction/V6/LayoutProofs.lean")
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._mutation_campaign(output)
            mutant = self._mutant(rows, identifier)
            mutant["rebuildModules"].remove(proof.as_posix())
            command_index = next(index for index, module in enumerate(mutant["modules"])
                                 if module["module"] == proof.as_posix())
            module = mutant["modules"].pop(command_index)
            command = mutant["commands"].pop(command_index)
            mutant["compiledModules"] -= 1
            for file in (module["source"], module["olean"], command["stdout"], command["stderr"]):
                artifacts.remove(file)
            plan = tuple((name, category, edits, rebuild - {proof} if name == identifier else rebuild, checks)
                         for name, category, edits, rebuild, checks in v6_wire_mutations.experiments())
            with patch.object(v6_wire_mutations, "experiments", return_value=plan):
                with self.assertRaisesRegex(QualificationError, r"production rebuild closure differs"):
                    gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_error_in_successful_build_log(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._healthy_campaign(output)
            step = self._mutant(rows, "v6-missing-ironwood-count")["commands"][0]
            for log, diagnostic in (
                (b'{"severity":"error","data":"unknown identifier `missing`"}\n', "compiler error"),
                (b"error: unknown identifier `missing`\n", "malformed diagnostic JSON"),
                (b'{"severity":"warning",', "malformed diagnostic JSON"),
                (b'{"severity":"warning","data":"no final newline"}', "unterminated diagnostic JSON"),
            ):
                with self.subTest(log=log):
                    self._replace_bound_file(step, "stdout", artifacts, log)
                    with self.assertRaisesRegex(QualificationError, rf"build-.*: {diagnostic}"):
                        gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_fatal_build_stderr(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._healthy_campaign(output)
            step = self._mutant(rows, "v6-missing-ironwood-count")["commands"][0]
            self._replace_bound_file(step, "stderr", artifacts, b"compiler panic during successful build\n")
            with self.assertRaisesRegex(QualificationError, r"build-.*: unexpected build stderr"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_failed_baseline_build_log(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._healthy_campaign(output)
            for log in (b"error: build failed\n", b"error: build failed\nBuild completed successfully (2 jobs).\n"):
                with self.subTest(log=log):
                    self._replace_bound_file(rows[0]["commands"][0], "stdout", artifacts, log)
                    with self.assertRaisesRegex(QualificationError, r"baseline Lake build reports failure"):
                        gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def _compiled_proof_root(self, rows: list[dict]) -> dict:
        identifier = "v6-coupled-cross-pool-proof-budget-association"
        proof = mutation_evidence.REQUIRED_PROOF_ROOTS[identifier][0]
        return next(module for module in self._mutant(rows, identifier)["modules"] if module["module"] == proof)

    def test_mutation_consumer_rejects_empty_compiled_proof_root(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._healthy_campaign(output)
            self._replace_bound_file(self._compiled_proof_root(rows), "olean", artifacts, b"")
            with self.assertRaisesRegex(QualificationError, r"empty compiled overlay for .*V6ProjectionProofs"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_unloadable_compiled_proof_root(self) -> None:
        # A default search path with a readable pristine proof must not mask
        # the invalid rebound artifact.
        self.enterContext(patch.dict(os.environ, {"LEAN_PATH": str(ROOT / "lean/.lake/build/lib/lean")}))
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._healthy_campaign(output)
            module = self._compiled_proof_root(rows)
            original = Path(module["olean"]["path"]).read_bytes()
            for bad in (b"Not a Lean module\n", original[:32]):
                with self.subTest(bad=bad):
                    self._replace_bound_file(module, "olean", artifacts, bad)
                    with self.assertRaisesRegex(QualificationError,
                                                r"v6-coupled-cross-pool-proof-budget-association: "
                                                r"compiled overlay: compiled overlay import failed"):
                        gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_baseline_module_substitution(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._healthy_campaign(output)
            module = next(item for item in self._mutant(rows, "v6-missing-ironwood-count")["modules"]
                          if item["module"] == "Zcash/Transaction/V6/Exec.lean")
            baseline = module_files((ROOT / "lean/.lake/build/lib/lean" /
                                     module["module"]).with_suffix(".olean"))
            for suffix, previous in [(".olean", module["olean"]), *module["companions"].items()]:
                path = Path(previous["path"])
                path.write_bytes(baseline[suffix].read_bytes())
                rebound = identity(path)
                if suffix == ".olean":
                    module["olean"] = rebound
                else:
                    module["companions"][suffix] = rebound
                self._replace_artifact(artifacts, previous, rebound)
            with self.assertRaisesRegex(QualificationError,
                                        r"compiled artifact provenance differs|compiled overlay import failed"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_baseline_companion_substitution(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._healthy_campaign(output)
            mutant = self._mutant(rows, "v6-missing-ironwood-count")
            module = next(item for item in mutant["modules"] if item["module"] ==
                          "Zcash/Transaction/V6/Exec.lean")
            if not module["companions"]:
                self.skipTest("explicit module companions are not present in the selected source")
            suffix = ".ir"
            path = Path(module["companions"][suffix]["path"])
            baseline = module_files((ROOT / "lean/.lake/build/lib/lean" /
                                     module["module"]).with_suffix(".olean"))[suffix]
            before = module["companions"][suffix]
            path.write_bytes(baseline.read_bytes())
            module["companions"][suffix] = identity(path)
            self._replace_artifact(artifacts, before, module["companions"][suffix])
            with self.assertRaisesRegex(QualificationError,
                                        r"compiled artifact provenance differs|compiled overlay import failed"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_mutation_consumer_rejects_wrong_module_companion(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._healthy_campaign(output)
            modules = self._mutant(rows, "v6-coupled-pool-substitution")["modules"]
            target = next(item for item in modules if item["module"] == "Zcash/Transaction/V6/Exec.lean")
            other = next(item for item in modules if item["module"] == "Zcash/Transaction/V6/Spec.lean")
            if not target["companions"] or not other["companions"]:
                self.skipTest("explicit module companions are not present in the selected source")
            suffix = ".ir"
            before = target["companions"][suffix]
            path = Path(before["path"])
            path.write_bytes(Path(other["companions"][suffix]["path"]).read_bytes())
            target["companions"][suffix] = identity(path)
            self._replace_artifact(artifacts, before, target["companions"][suffix])
            with self.assertRaisesRegex(QualificationError,
                                        r"compiled artifact provenance differs|compiled overlay import failed"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_overlay_closure_and_sibling_invalidation(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            root = Path(work).resolve()
            source, base, overlay = root / "source", root / "base", root / "overlay"
            (source / "Zcash").mkdir(parents=True)
            base.mkdir()
            overlay.mkdir()
            (source / "Zcash/A.lean").write_text("module\npublic def a := 1\n")
            (source / "Zcash/B.lean").write_text("module\n/- import Ignored -/\npublic import Zcash.A\n")
            (source / "Zcash/C.lean").write_text("module\nmeta import Zcash.B\n")
            (source / "Zcash/D.lean").write_text("module\nimport Zcash.A\n")
            chain = [Path("Zcash") / name for name in ("A.lean", "B.lean", "C.lean")]
            selected = mutation_closure(source, {chain[0]}, {chain[-1]})
            self.assertEqual(selected, set(chain))
            self.assertEqual(compilation_order(source, selected), chain)
            for name in ("A.olean", "A.olean.private", "A.olean.server", "A.ir", "A.ir.sig", "A.ilean",
                         "AB.ir"):
                (base / name).write_text(name)
            seed_overlay(base, overlay, {Path("A.olean")})
            self.assertEqual([path.name for path in overlay.iterdir()], ["AB.ir"])
            self.assertTrue((overlay / "AB.ir").is_symlink())

    def test_mutation_consumer_rejects_missing_companion(self) -> None:
        with tempfile.TemporaryDirectory() as work:
            output = Path(work)
            rows, artifacts, lake, compiler = self._healthy_campaign(output)
            module = next(item for item in self._mutant(rows, "v6-missing-ironwood-count")["modules"]
                          if item["module"] == "Zcash/Transaction/V6/Exec.lean")
            if not module["companions"]:
                self.skipTest("explicit module companions are not present in the selected source")
            del module["companions"][".olean.private"]
            with self.assertRaisesRegex(QualificationError, r"companion inventory differs"):
                gate.consume_mutations(ROOT, output, rows, artifacts, lake=lake, compiler=compiler)

    def test_checked_writer_inventory_rejects_missing_case_and_changed_expected_bytes(self) -> None:
        rows = v6_writer_cases.cases()
        missing = [row for row in rows if row["id"] != "v6-writer-output-overflow"]
        with self.assertRaisesRegex(QualificationError, r"V6 checked writer cases inventory differs.*missing=.*output-overflow"):
            gate.prepare_writer_cases(missing)

        changed = deepcopy(rows)
        proof = next(row for row in changed if row["id"] == "v6-writer-ironwood-proof")
        serialized = proof["expected"]["serialized"]
        proof["expected"]["serialized"] = ("0" if serialized[0] != "0" else "1") + serialized[1:]
        with self.assertRaisesRegex(QualificationError, r"reviewed writer inputs or independent expected bytes differ"):
            gate.prepare_writer_cases(changed)


if __name__ == "__main__":
    unittest.main()
