import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import public_consumer


def diagnostic(*, kind="lean.unknownIdentifier._namedError", line=4, column=7, text="changed wording"):
    return {"severity": "error", "kind": kind, "pos": {"line": line, "column": column}, "data": text}


def result(*rows, code=1):
    return subprocess.CompletedProcess([], code, "\n".join(map(json.dumps, rows)), "")


class BoundaryControls(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.consumer = Path(self.temporary.name)

    def check(self, results):
        with patch.object(public_consumer, "_run") as positive, patch.object(
                public_consumer.subprocess, "run", side_effect=results):
            public_consumer.check_visibility(self.consumer)
            positive.assert_called_once()

    def test_isolated_negative_references_ignore_wording(self):
        self.check([result(diagnostic(text="first wording")), result(diagnostic(text="different wording"))])

    def test_experimental_boundary_requires_third_negative(self):
        with patch.object(public_consumer, "_run"), patch.object(
                public_consumer.subprocess, "run",
                side_effect=[result(diagnostic()), result(diagnostic()), result(diagnostic())]) as run:
            public_consumer.check_visibility(self.consumer, experimental=True)
        self.assertEqual(run.call_count, 3)

    def test_unrelated_diagnostic_cannot_pass(self):
        for row in (diagnostic(kind="lean.parser.error"), diagnostic(line=2), diagnostic(column=0)):
            with self.subTest(row=row), self.assertRaises(ValueError):
                self.check([result(row)])

    def test_success_or_multiple_errors_cannot_pass(self):
        for reply in (result(code=0), result(diagnostic(), diagnostic())):
            with self.subTest(reply=reply), self.assertRaises(ValueError):
                self.check([reply])

    def test_failed_positive_import_is_not_a_negative_success(self):
        with patch.object(public_consumer, "_run", side_effect=subprocess.CalledProcessError(1, "lean")), \
             patch.object(public_consumer.subprocess, "run") as negative, \
             self.assertRaises(subprocess.CalledProcessError):
            public_consumer.check_visibility(self.consumer)
        negative.assert_not_called()

    def test_import_closure_rejects_second_import(self):
        package = self.consumer / "dependency"
        (package / "Zcash").mkdir(parents=True)
        (package / "Zcash/Good.lean").write_text("module\nimport Init\n")
        client = self.consumer / "Client.lean"
        client.write_text("module\nimport Zcash.Good\nimport Tests.Hidden\n")
        with self.assertRaisesRegex(ValueError, "Tests.Hidden"):
            public_consumer._closure(client, package)

        # A second bare module name is not another import in Lean 4.37.1.
        client.write_text("module\nimport Zcash.Good Tests.Hidden\n")
        with self.assertRaisesRegex(ValueError, "unsupported.*Tests.Hidden"):
            public_consumer._closure(client, package)

    def test_import_closure_rejects_transitive_test_module(self):
        package = self.consumer / "dependency"
        (package / "Zcash").mkdir(parents=True)
        (package / "Zcash/Good.lean").write_text("module\nimport Tests.Hidden\n")
        client = self.consumer / "Client.lean"
        client.write_text("module\nimport Zcash.Good\n")
        with self.assertRaisesRegex(ValueError, "Tests.Hidden"):
            public_consumer._closure(client, package)

    def test_header_variants_reject_forbidden_edges(self):
        package = self.consumer / "dependency"
        (package / "Zcash").mkdir(parents=True)
        client = self.consumer / "Client.lean"
        client.write_text("module\nimport Zcash.Good\n")
        for header in ("public meta import Zcash.Runtime.Hidden",
                       "import\n  Zcash.Runtime.Hidden",
                       "import /- reviewed -/ Zcash.Runtime.Hidden"):
            with self.subTest(header=header):
                (package / "Zcash/Good.lean").write_text("module\n" + header + "\n")
                with self.assertRaisesRegex(ValueError, "Zcash.Runtime.Hidden"):
                    public_consumer._closure(client, package)

    def test_deep_forbidden_edge_and_comment_handling(self):
        package = self.consumer / "dependency"
        (package / "Zcash").mkdir(parents=True)
        client = self.consumer / "Client.lean"
        client.write_text("module\nmeta import Zcash.Good\n")
        (package / "Zcash/Good.lean").write_text(
            "module\n/-\nimport Tests.False\n /-\nimport Zcash.Runtime.False\n -/\n-/\n"
            "public meta import Zcash.Deeper\n-- import Tests.False\n"
            "def text := \"import Tests.False\"\n")
        deeper = package / "Zcash/Deeper.lean"
        deeper.write_text("module\nimport Init\n")
        self.assertEqual(public_consumer._closure(client, package), ["Zcash.Deeper", "Zcash.Good"])
        nodes = public_consumer._scan(client, package)
        self.assertEqual(nodes["PublicClient"]["imports"][-1]["phase"], "meta")
        self.assertTrue(nodes["Zcash.Good"]["imports"][-1]["exported"])
        deeper.write_text("module\nimport Zcash.Meta.Hidden\n")
        with self.assertRaisesRegex(ValueError, "Zcash.Meta.Hidden"):
            public_consumer._closure(client, package)

    def test_missing_and_unsupported_sources_fail(self):
        package = self.consumer / "dependency"
        (package / "Zcash").mkdir(parents=True)
        client = self.consumer / "Client.lean"
        client.write_text("module\nimport Zcash.Missing\n")
        with self.assertRaisesRegex(ValueError, "missing source"):
            public_consumer._closure(client, package)
        client.write_text("module\nimport «Zcash».Good\n")
        with self.assertRaisesRegex(ValueError, "unsupported header"):
            public_consumer._closure(client, package)
        client.write_text("module\nmeta public import Zcash.Good\n")
        with self.assertRaisesRegex(ValueError, "unsupported header"):
            public_consumer._closure(client, package)

    def test_resolver_checks_each_transitive_edge_and_hash(self):
        package = self.consumer / "dependency"
        (package / "Zcash").mkdir(parents=True)
        client = self.consumer / "Client.lean"
        client.write_text("module\nprelude\nmeta import Zcash.Good\n")
        (package / "Zcash/Good.lean").write_text("module\nprelude\nimport Init\n")
        toolchain = self.consumer / "toolchain"
        project_artifact = package / ".lake/build/lib/lean/Zcash/Good.olean"
        core_artifact = toolchain / "lib/lean/Init.olean"
        for artifact in (project_artifact, core_artifact):
            artifact.parent.mkdir(parents=True, exist_ok=True)
            artifact.write_bytes(b"artifact")
        nodes = public_consumer._scan(client, package)

        def resolve(args, **kwargs):
            output = {"prefix": str(toolchain), "deps": {
                "PublicClient": [str(project_artifact)], "Zcash.Good": [str(core_artifact)]}}
            return subprocess.CompletedProcess(args, 0, json.dumps(output), "")

        with patch.object(public_consumer, "_sandbox", side_effect=lambda args: args), \
             patch.object(public_consumer.subprocess, "run", side_effect=resolve):
            bindings = public_consumer.check_resolved_imports(self.consumer, package, nodes, offline=True)
            self.assertEqual([(b["importer"], b["module"], b["phase"]) for b in bindings],
                             [("PublicClient", "Zcash.Good", "meta"),
                              ("Zcash.Good", "Init", "ordinary")])
            self.assertEqual(bindings[0]["artifact_sha256"], public_consumer._hash(project_artifact))
            project_artifact.unlink()
            with self.assertRaisesRegex(ValueError, "unexpected resolved artifact"):
                public_consumer.check_resolved_imports(self.consumer, package, nodes, offline=True)

    def test_resolver_refuses_changed_source(self):
        package = self.consumer / "dependency"
        (package / "Zcash").mkdir(parents=True)
        client = self.consumer / "Client.lean"
        client.write_text("module\nimport Zcash.Good\n")
        source = package / "Zcash/Good.lean"
        source.write_text("module\n")
        nodes = public_consumer._scan(client, package)
        client.write_text("module\nimport Zcash.Different\n")
        with patch.object(public_consumer.subprocess, "run") as run:
            with self.assertRaisesRegex(ValueError, "source changed"):
                public_consumer.check_resolved_imports(self.consumer, package, nodes, offline=False)
            run.assert_not_called()

    def test_inherited_package_inventory_and_pin(self):
        package = self.consumer / "dependency"
        (package / "ethlib").mkdir(parents=True)
        common = {"configFile": "lakefile.toml", "manifestFile": "lake-manifest.json"}
        direct = {**common, "name": "zcashLean", "type": "path", "dir": "../dependency",
                  "inherited": False, "copy": False}
        inherited = {**common, "name": "EthLib", "type": "path", "dir": "../dependency/ethlib",
                     "inherited": True, "copy": False}
        client = self.consumer / "client"
        client.mkdir()
        manifest = {"lakeDir": ".lake", "packagesDir": ".lake/packages",
                    "packages": [direct, inherited]}
        path = client / "lake-manifest.json"
        def check(entries):
            path.write_text(json.dumps({**manifest, "packages": entries}))
            return public_consumer.local_dependency(client, package)
        self.assertEqual(len(check([direct, inherited])), 64)
        (self.consumer / "alias").symlink_to(package / "ethlib", target_is_directory=True)
        for entries in ([direct], [direct, inherited, inherited],
                        [direct, {**inherited, "dir": "../alias"}],
                        [direct, {**inherited, "name": "Alias"}],
                        [direct, {**inherited, "dir": "../dependency"}],
                        [direct, {**inherited, "inherited": False}]):
            with self.subTest(entries=entries), self.assertRaises(ValueError):
                check(entries)
        git = {**common, "name": "zcashLean", "type": "git", "inherited": False,
               "url": "file:///repo", "rev": "a" * 40, "subDir": "lean"}
        path.write_text(json.dumps({**manifest, "packages": [git, inherited]}))
        public_consumer.local_dependency(client, package, git_url="file:///repo", revision="a" * 40)
        with self.assertRaises(ValueError):
            public_consumer.local_dependency(client, package, git_url="file:///repo", revision="b" * 40)

    def test_ethlib_transitive_source_and_artifact_are_bound(self):
        package = self.consumer / "dependency"
        source = package / "ethlib/EthLib/Hash.lean"
        source.parent.mkdir(parents=True)
        source.write_text("module\nprelude\nimport Init\n")
        client = self.consumer / "Client.lean"
        client.write_text("module\nprelude\npublic meta import EthLib.Hash\n")
        nodes = public_consumer._scan(client, package)
        self.assertEqual(nodes["PublicClient"]["imports"][0]["phase"], "meta")
        self.assertTrue(nodes["PublicClient"]["imports"][0]["exported"])
        toolchain = self.consumer / "toolchain"
        artifact = package / "ethlib/.lake/build/lib/lean/EthLib/Hash.olean"
        core = toolchain / "lib/lean/Init.olean"
        for path in (artifact, core):
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"artifact")
        def resolution(path):
            return subprocess.CompletedProcess([], 0, json.dumps({
                "prefix": str(toolchain),
                "deps": {"PublicClient": [str(path)], "EthLib.Hash": [str(core)]}}), "")
        with patch.object(public_consumer.subprocess, "run", return_value=resolution(artifact)):
            bindings = public_consumer.check_resolved_imports(self.consumer, package, nodes, offline=False)
            self.assertEqual(bindings[1]["artifact_root"], "EthLib")
        foreign = self.consumer / "foreign/EthLib/Hash.olean"
        foreign.parent.mkdir(parents=True)
        foreign.write_bytes(b"artifact")
        with patch.object(public_consumer.subprocess, "run", return_value=resolution(foreign)):
            with self.assertRaisesRegex(ValueError, "unexpected resolved artifact"):
                public_consumer.check_resolved_imports(self.consumer, package, nodes, offline=False)
        source.write_text("module\nprelude\nimport Tests.Hidden\n")
        with self.assertRaisesRegex(ValueError, "Tests.Hidden"):
            public_consumer._scan(client, package)

    def test_git_checkout_rejects_wrong_commit_and_dirty_tree(self):
        package = self.consumer / "checkout/lean"
        for head, dirty, valid in (("a" * 40, "", True), ("b" * 40, "", False),
                                   ("a" * 40, " M lean/Zcash.lean", False)):
            replies = [subprocess.CompletedProcess([], 0, head, ""),
                       subprocess.CompletedProcess([], 0, dirty, "")]
            with self.subTest(head=head, dirty=dirty), patch.object(
                    public_consumer.subprocess, "run", side_effect=replies):
                if valid:
                    public_consumer.check_git_checkout(package, "a" * 40)
                else:
                    with self.assertRaises(ValueError):
                        public_consumer.check_git_checkout(package, "a" * 40)

    def test_git_pin_must_be_full_commit(self):
        with self.assertRaises(ValueError):
            public_consumer.run_consumer(git_url="https://example.invalid/repo", revision="main")


if __name__ == "__main__":
    unittest.main()
