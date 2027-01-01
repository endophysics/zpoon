"""Focused check selection, including real Git changes and subprocess results."""
from argparse import ArgumentParser
from contextlib import redirect_stderr, redirect_stdout
import io
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import dev_checks as dev


class FocusedChecks(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.git("init", "-q", "--template=")
        self.git("config", "user.name", "Focused test")
        self.git("config", "user.email", "test@example.invalid")
        self.leaf = "lean/Zcash/Types.lean"
        self.caller = "lean/Zcash/Caller.lean"
        self.public = "examples/public/PublicClient.lean"
        self.nu8 = "examples/downstream/NU8Validator.lean"
        self.historical = "examples/downstream/HistoricalValidator.lean"
        self.put(self.leaf, "module\npublic def value : Nat := 7\n")
        self.put(self.caller, "module\npublic import Zcash.Types\n")
        self.put(self.public, "module\nimport Zcash.Caller\n")
        self.put(self.nu8, "module\nimport Zcash.Types\n")
        self.put(self.historical, "module\nimport Zcash.Caller\n")
        self.put("examples/public/lakefile.toml", '[[lean_exe]]\nname = "client"\nroot = "PublicClient"\n')
        self.put("examples/downstream/lakefile.toml",
                 '[[lean_lib]]\nname = "NU8Validator"\n[[lean_lib]]\nname = "HistoricalValidator"\n')
        self.put("examples/downstream/NU8Consumer.lean", "module\nimport HistoricalValidator\nimport NU8Validator\n")
        self.put("lean/Tests.lean", "module\nimport Zcash.Caller\n")
        self.put("lean/Tests/HistoricalTransitionCases.lean", "module\nimport Zcash.Caller\n")
        self.put("lean/Tests/UnselectedQualification.lean", "module\nimport Zcash.Types\n")
        self.put("lean/Tests/PrivateHistory.lean", "module\nimport Zcash.Types\n")
        self.put("lean/Tests/SelectionDependencies.lean", "module\nimport Tests.PrivateHistory\n")
        self.put("lean/Zcash/Runtime/Historical/Main.lean", "module\n")
        self.put("tests/test_native_semantics.py", "")
        self.put("tests/test_historical_stream_reports.py", "")
        self.put("README.md", "Before\n")
        self.put("tests/test_example.py", "print('initial test result')\n")
        self.put("crates/validation-core/Cargo.toml", '[package]\nname = "validation-core"\n')
        self.put("crates/validation-core/src/lib.rs", "fn before() {}\n")
        self.put("crates/validation-runner/Cargo.toml", '[package]\nname = "validation-runner"\n'
                 '[dependencies]\nvalidation-core = { workspace = true }\n')
        self.put("Cargo.toml", '[workspace]\nmembers = ["crates/validation-core", "crates/validation-runner"]\n'
                 '[workspace.dependencies]\nvalidation-core = { path = "crates/validation-core" }\n')
        self.put("profiles/embedded.json", "{}\n")
        self.put("lean/Zcash/Profile.lean", 'module\ndef data := include_str "../../profiles/embedded.json"\n')
        self.put("lean/Zcash/ProfileCaller.lean", "module\nimport Zcash.Profile\n")
        self.git("update-index", "--add", "--", *dev.inventory(self.root))
        tree = self.git("write-tree")
        self.base = self.git("commit-tree", tree, "-m", "test base")
        self.git("update-ref", "HEAD", self.base)

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True).strip()

    def put(self, path, text):
        file = self.root / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text, encoding="utf-8")

    def plan(self, *paths):
        base, selected = dev.compare(self.root, self.base, list(paths))
        return dev.plan_changes(self.root, base, selected)

    def command(self, *args):
        parser = ArgumentParser()
        dev.arguments(parser)
        out = io.StringIO()
        with redirect_stdout(out), redirect_stderr(out):
            code = dev.command(self.root, parser.parse_args(["--base", self.base, *args]))
        return code, out.getvalue()

    def test_build_rejects_replayed_admission_not_ordinary_linter(self):
        (self.root / "lean").mkdir(exist_ok=True)
        def log(message, status=0):
            command = [sys.executable, "-c", "import sys; print(sys.argv[1]); sys.exit(int(sys.argv[2]))",
                       "warning: X.lean:5:4: " + message, str(status)]
            with redirect_stdout(io.StringIO()):
                dev._build_lean(self.root, command, {})
        log("This simp argument is unused:")
        with self.assertRaisesRegex(ValueError, "admitted proof"):
            log("declaration uses 'sorry'")
        with self.assertRaises(subprocess.CalledProcessError):
            log("unclassified", 1)

    def test_reverse_dependencies_and_selected_public_proofs(self):
        self.put(self.leaf, "module\npublic def value : Nat := 8\n")
        plan = self.plan()
        self.assertEqual(set(plan.modules["lean"]), {"Zcash.Types", "Zcash.Caller", "Tests.HistoricalTransitionCases"})
        self.assertEqual(set(plan.modules["examples/public"]), {"PublicClient"})
        self.assertEqual(set(plan.modules["examples/downstream"]), {"HistoricalValidator", "NU8Validator"})
        self.assertEqual(plan.tasks, {})

    def test_export_only_change_does_not_select_unrelated_client(self):
        self.put(self.caller, "module\nimport Zcash.Types\n")
        plan = self.plan()
        self.assertEqual(set(plan.modules["examples/downstream"]), {"HistoricalValidator"})
        self.assertNotIn("Zcash.Types", plan.modules["lean"])

    def test_rust_change_selects_local_consumers_without_bare_workspace_build(self):
        self.put("crates/validation-core/src/lib.rs", "fn after() {}\n")
        plan = self.plan()
        self.assertEqual({task[-1] for task in plan.tasks if task[0] == "cargo"}, {"validation-core", "validation-runner"})
        self.assertFalse(plan.lean)

    def test_vendored_rust_uses_its_callers_lockfile(self):
        parent = "crates/bonsai-native"
        vendor = parent + "/vendor/bonsai"
        self.put(parent + "/Cargo.toml", '[package]\nname = "bonsai-native"\n[workspace]\n'
                 '[dependencies]\nbonsai = { path = "vendor/bonsai" }\n')
        self.put(vendor + "/Cargo.toml", '[package]\nname = "bonsai"\n')
        leaf = vendor + "/src/lib.rs"
        self.put(leaf, "pub fn changed() {}\n")
        plan = self.plan(leaf)
        self.assertEqual({task[-1] for task in plan.tasks if task[0] == "cargo"}, {parent + "/Cargo.toml"})

    def test_native_ffi_selects_related_worker_and_controls(self):
        path = "crates/historical-native/eras/adapter.cpp"
        self.put(path, "int provider() { return 7; }\n")
        plan = self.plan()
        self.assertEqual(set(plan.modules["lean"]), {"Zcash.Runtime.Historical.Main"})
        self.assertEqual(set(plan.tasks), {("test", "tests/test_native_semantics.py"), ("test", dev.HISTORICAL_REPORT)})
        self.assertTrue(any("SDK/native linkage" in note for note in plan.notes))

    def test_outcome_regression_selected_through_its_public_import(self):
        self.put("lean/Tests/HistoricalOutcomes.lean", "module\nimport Zcash.Caller\n")
        self.put(self.leaf, "module\npublic def value : Nat := 8\n")
        self.assertIn("Tests.HistoricalOutcomes", self.plan(self.leaf).modules["lean"])

    def test_model_and_review_lock_do_not_launch_mutation_or_closure_campaigns(self):
        lock = "tools/ironwood/locks/Verifier.json"
        self.put(lock, "{}\n")
        self.put("requirements/model.json", "{}\n")
        plan = self.plan()
        self.assertTrue(plan.zebra)
        self.assertEqual(set(plan.tasks), {("catalog",), ("json", lock)})
        self.assertFalse(plan.lean)
        self.put(lock, "{")
        cwd, argv = dev.task_command(("json", lock))
        failed = subprocess.run(argv, cwd=self.root / cwd, capture_output=True, text=True)
        self.assertNotEqual(failed.returncode, 0)
        self.assertIn("JSONDecodeError", failed.stderr)

    def test_integration_audit_checks_private_imports_without_activating_qualification(self):
        self.put(self.leaf, "module\npublic def value : Nat := 8\n")
        base, selected = dev.compare(self.root, self.base, None)
        plan = dev.plan_changes(self.root, base, selected, dependency_audits=True)
        self.assertIn("Tests.SelectionDependencies", plan.modules["lean"])
        self.assertNotIn("Tests.UnselectedQualification", plan.modules["lean"])

    def test_embedded_input_invalidates_its_owner_and_callers(self):
        self.put("profiles/embedded.json", '{"updated":true}\n')
        plan = self.plan()
        self.assertEqual(set(plan.modules["lean"]), {"Zcash.Profile", "Zcash.ProfileCaller"})
        self.assertEqual(plan.embedded, {"lean/Zcash/Profile.lean": {"profiles/embedded.json"}})

    def test_docs_only_needs_no_tools_or_import_graph(self):
        self.put("README.md", "After\n")
        self.put(self.leaf, "module\nimport @broken\n")
        plan = self.plan("README.md")
        self.assertFalse(plan.lean)
        self.assertFalse(plan.tasks)
        self.assertIn("documentation/notice only; no executable work", plan.notes)

    def test_rename_checks_surviving_importers_and_rejects_stale_edges(self):
        renamed = "lean/Zcash/NewTypes.lean"
        (self.root / self.leaf).rename(self.root / renamed)
        with self.assertRaisesRegex(ValueError, "imports missing local module Zcash.Types"):
            self.plan()
        self.put(self.caller, "module\npublic import Zcash.NewTypes\n")
        self.put(self.nu8, "module\nimport Zcash.NewTypes\n")
        with self.assertRaisesRegex(ValueError, "Tests/PrivateHistory.lean imports missing"):
            self.plan()
        self.put("lean/Tests/PrivateHistory.lean", "module\nimport Zcash.NewTypes\n")
        self.put("lean/Tests/UnselectedQualification.lean", "module\nimport Zcash.NewTypes\n")
        plan = self.plan()
        self.assertEqual(plan.paths, {self.leaf, renamed, self.caller, self.nu8, "lean/Tests/PrivateHistory.lean",
                                      "lean/Tests/UnselectedQualification.lean"})
        self.assertEqual(set(plan.modules["lean"]), {"Zcash.NewTypes", "Zcash.Caller", "Tests.HistoricalTransitionCases",
                                                     "Tests.PrivateHistory", "Tests.UnselectedQualification"})
        self.assertIn("removed lean/Zcash/Types.lean; check surviving dependents only", plan.notes)

    def test_invalid_base_and_unclassified_input_fail_closed(self):
        with self.assertRaisesRegex(ValueError, "rev-parse.*not-a-base"):
            dev.compare(self.root, "not-a-base", None)
        self.put("future-input.dat", "changed\n")
        result, output = self.command("--plan")
        self.assertNotEqual(result, 0)
        self.assertIn("no focused selection rule for future-input.dat", output)

    def test_module_without_script_entrypoint_executes_the_selected_case(self):
        self.put("tests/test_example.py", "import unittest\nfrom pathlib import Path\n"
                 "class Check(unittest.TestCase):\n"
                 "    def test_run(self): Path('ran').write_text('collected')\n")
        result, output = self.command()
        self.assertEqual(result, 0, output)
        self.assertEqual((self.root / "ran").read_text(), "collected")

    def test_test_only_command_runs_and_propagates_a_real_failure(self):
        script = "tests/test_example.py"
        # A nonzero selected test must stop job execution, not just appear in the plan.
        self.put(script, "from pathlib import Path\nPath('ran').write_text('selected')\nraise SystemExit(17)\n")
        result, output = self.command()
        self.assertEqual((self.root / "ran").read_text(), "selected")
        self.assertNotEqual(result, 0)
        self.assertIn("exit status 17", output)
        self.assertNotIn("lake ", output)
        self.assertNotIn("zpoon.py check", output)
        self.assertNotIn("zpoon.py adversarial", output)

    def test_header_parse_error_is_not_a_pass(self):
        self.put(self.leaf, "module\nimport @broken\n")
        with self.assertRaisesRegex(ValueError, "Lean header in lean/Zcash/Types.lean"):
            self.plan()


if __name__ == "__main__":
    unittest.main()
