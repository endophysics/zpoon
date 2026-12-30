import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import public_consumer
import lean_artifacts
from grouphash import client as retained_client


def diagnostic(*, kind="lean.unknownIdentifier._namedError", line=4, column=7, text="changed wording"):
    return {"severity": "error", "kind": kind, "pos": {"line": line, "column": column}, "data": text}


def result(*rows, code=1):
    return subprocess.CompletedProcess([], code, "\n".join(map(json.dumps, rows)), "")


class BoundaryControls(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.consumer = Path(self.temporary.name).resolve()

    def check(self, results):
        with patch.object(public_consumer, "_run") as positive, patch.object(
                public_consumer.subprocess, "run", side_effect=results):
            public_consumer.check_visibility(self.consumer)
            positive.assert_called_once()

    def test_local_cli_refuses_mixed_valid_and_unknown_targets(self):
        root = public_consumer.ROOT
        result = subprocess.run(
            [sys.executable, "-B", "tools/zpoon.py", "consumer",
             "--target", "sha256_client", "--target", "not_a_client"],
            cwd=root, capture_output=True, text=True, timeout=5)
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn("not_a_client", result.stderr)
        self.assertNotIn("consumer binding", result.stdout)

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
        for name in ("Zcash.Meta.Hidden", "ZpoonIronwood.Invocation", "ZpoonPallas.Concrete"):
            deeper.write_text(f"module\nimport {name}\n")
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, re.escape(name)):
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

        with patch.object(public_consumer, "_sandbox", side_effect=lambda args, cwd: args), \
             patch.object(public_consumer.subprocess, "run", side_effect=resolve):
            bindings = public_consumer.check_resolved_imports(self.consumer, package, nodes, offline=True)
            self.assertEqual([(b["importer"], b["module"], b["phase"]) for b in bindings],
                             [("PublicClient", "Zcash.Good", "meta"),
                              ("Zcash.Good", "Init", "ordinary")])
            self.assertEqual(bindings[0]["artifact_sha256"], public_consumer._hash(project_artifact))
            project_artifact.unlink()
            with self.assertRaisesRegex(ValueError, "unexpected resolved artifact"):
                public_consumer.check_resolved_imports(self.consumer, package, nodes, offline=True)

    @unittest.skipUnless(os.name == "posix", "uses executable scripts and FIFOs")
    def test_child_resolvers_are_bounded_ordered_and_fail_closed(self):
        root = self.consumer.resolve()
        lake, lean = root / "lake", root / "lean"
        lake.write_text('#!/bin/sh\n[ "$1" = env ] || exit 1\nshift\nexec "$@"\n')
        lean.write_text(f"#!{sys.executable}\n" + r"""
import fcntl, os, signal, sys
from pathlib import Path
if sys.argv[1:] == ["--print-prefix"]:
    print(Path.cwd())
    sys.exit()
assert sys.argv[1] == "--deps"
signal.alarm(20)  # Deadlock guard, not a timing assertion.
name = Path(sys.argv[2]).stem
def event(sign):
    with open("events", "a+") as log:
        fcntl.flock(log, fcntl.LOCK_EX)
        print(sign + name, file=log, flush=True)
        log.seek(0)
        return sum(line.startswith("+") for line in log)
# Hold the first wave until all four enter. Finish M3 before M0.
number = event("+")
if number == 4:
    os.write(os.open("ready", os.O_WRONLY), b"xxxx")
if number <= 4:
    os.read(os.open("ready", os.O_RDONLY), 1)
if name == "M0":
    os.read(os.open("done", os.O_RDONLY), 1)
event("-")
if name == "M3":
    os.write(os.open("done", os.O_WRONLY), b"x")
    if os.getenv("FAIL_CHILD"):
        sys.exit(23)
print(Path.cwd() / "lib/lean" / (name + ".olean"))
""")
        for path in (lake, lean):
            path.chmod(0o700)
        for name in ("ready", "done"):
            os.mkfifo(root / name)
            self.addCleanup(os.close, os.open(root / name, os.O_RDWR))
        (root / "lib/lean").mkdir(parents=True)
        nodes = {}
        for i in range(9):
            name = f"M{i}"
            source = root / f"{name}.lean"
            source.write_text(f"module\nprelude\nimport {name}\n")
            (root / f"lib/lean/{name}.olean").write_text(name)
            nodes[name] = {"source": str(source), "source_sha256": public_consumer._hash(source),
                           "imports": [{"module": name}]}
        with patch.object(public_consumer, "LAKE", str(lake)), patch.dict(
                os.environ, PATH=str(root) + os.pathsep + os.environ["PATH"], FAIL_CHILD=""):
            bindings = public_consumer.check_resolved_imports(root, root / "pkg", nodes, offline=False)
            events = (root / "events").read_text().splitlines()
            self.assertLess(events.index("-M3"), events.index("-M0"))
            active = peak = 0
            for event in events:
                active += 1 if event.startswith("+") else -1
                peak = max(active, peak)
            self.assertEqual((peak, active), (4, 0))
            self.assertEqual([(b["importer"], Path(b["artifact"]).stem) for b in bindings],
                             [(name, name) for name in nodes])
            (root / "events").unlink()
            os.environ["FAIL_CHILD"] = "1"
            with self.assertRaises(subprocess.CalledProcessError) as failed:
                public_consumer.check_resolved_imports(root, root / "pkg", nodes, offline=False)
            self.assertIn("exit status 23", failed.exception.stderr)
            self.assertEqual(failed.exception.stdout, "")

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

    def test_single_direct_dependency_inventory_and_git_revision(self):
        package = self.consumer / "dependency"
        package.mkdir()
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            shutil.copy2(public_consumer.ROOT / "lean" / name, package)
        common = {"configFile": "lakefile.toml", "manifestFile": "lake-manifest.json", "scope": ""}
        direct = {**common, "name": "zcashLean", "type": "path", "dir": "../dependency",
                  "inherited": False, "copy": False}
        inherited = lean_artifacts.expected_git_packages(inherited=True)
        pinned = list(inherited.values())
        client = self.consumer / "client"
        client.mkdir()
        manifest = {"version": "1.3.0", "name": "zpoonPublicClient", "lakeDir": ".lake",
                    "packagesDir": ".lake/packages", "fixedToolchain": False}
        path = client / "lake-manifest.json"

        def write(entries):
            path.write_text(json.dumps({**manifest, "packages": entries}))

        write([direct, *pinned])
        self.assertEqual(public_consumer.local_dependency(client, package), public_consumer._hash(path))
        (self.consumer / "alias").symlink_to(package, target_is_directory=True)
        for entries in (pinned, [direct, *pinned, direct], [direct, *pinned[1:]], [direct],
                        [{**direct, "dir": "../alias"}, *pinned], [{**direct, "name": "Alias"}, *pinned],
                        [{**direct, "dir": ".."}, *pinned], [{**direct, "inherited": 0}, *pinned]):
            with self.subTest(entries=entries), self.assertRaises(ValueError):
                write(entries)
                public_consumer.local_dependency(client, package)

        mathlib = inherited["mathlib"]
        rest = [row for row in pinned if row["name"] != "mathlib"]
        for field, altered in (("rev", "a" * 40), ("inputRev", "master"), ("subDir", "lean"),
                               ("url", "file:///replacement"), ("configFile", "lakefile.toml"),
                               ("inherited", 1), ("inherited", False), ("type", "path")):
            write([direct, *rest, {**mathlib, field: altered}])
            with self.subTest(field=field, altered=altered), self.assertRaisesRegex(ValueError, "inherited"):
                public_consumer.local_dependency(client, package)
        write([direct, *pinned])
        overrides = client / ".lake/package-overrides.json"
        overrides.parent.mkdir()
        overrides.write_text("[]")
        with self.assertRaisesRegex(ValueError, "alternate client dependencies"):
            public_consumer.local_dependency(client, package)
        overrides.unlink()

        installed = client / ".lake/packages/zcashLean/lean"
        installed.parent.mkdir(parents=True)
        shutil.copytree(package, installed)
        git = {**common, "name": "zcashLean", "type": "git", "inherited": False,
               "url": "file:///repo", "rev": "a" * 40, "inputRev": "a" * 40, "subDir": "lean"}
        write([git, *pinned])
        self.assertEqual(public_consumer.local_dependency(
            client, installed, git_url="file:///repo", revision="a" * 40), public_consumer._hash(path))
        with self.assertRaises(ValueError):
            public_consumer.local_dependency(client, package, git_url="file:///repo", revision="a" * 40)
        with self.assertRaises(ValueError):
            public_consumer.local_dependency(client, installed, git_url="file:///repo", revision="b" * 40)
        for field, altered in (("inputRev", "main"), ("subDir", ".")):
            write([{**git, field: altered}, *pinned])
            with self.subTest(field=field), self.assertRaises(ValueError):
                public_consumer.local_dependency(client, installed, git_url="file:///repo", revision="a" * 40)

    def test_primitive_transitive_source_and_artifact_are_bound(self):
        package = self.consumer / "dependency"
        source = package / "Zcash/Primitives/Blake2b/Digest.lean"
        source.parent.mkdir(parents=True)
        source.write_text("module\nprelude\nimport Init\n")
        client = self.consumer / "Client.lean"
        client.write_text("module\nprelude\npublic meta import Zcash.Primitives.Blake2b.Digest\n")
        nodes = public_consumer._scan(client, package)
        self.assertEqual(nodes["PublicClient"]["imports"][0]["phase"], "meta")
        self.assertTrue(nodes["PublicClient"]["imports"][0]["exported"])
        toolchain = self.consumer / "toolchain"
        artifact = package / ".lake/build/lib/lean/Zcash/Primitives/Blake2b/Digest.olean"
        core = toolchain / "lib/lean/Init.olean"
        for path in (artifact, core):
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"artifact")
        def resolution(path):
            return subprocess.CompletedProcess([], 0, json.dumps({
                "prefix": str(toolchain),
                "deps": {"PublicClient": [str(path)], "Zcash.Primitives.Blake2b.Digest": [str(core)]}}), "")
        with patch.object(public_consumer.subprocess, "run", return_value=resolution(artifact)):
            bindings = public_consumer.check_resolved_imports(self.consumer, package, nodes, offline=False)
            self.assertEqual(bindings[0]["artifact_root"], "package")
        foreign = self.consumer / "foreign/Zcash/Primitives/Blake2b/Digest.olean"
        foreign.parent.mkdir(parents=True)
        foreign.write_bytes(b"artifact")
        with patch.object(public_consumer.subprocess, "run", return_value=resolution(foreign)):
            with self.assertRaisesRegex(ValueError, "unexpected resolved artifact"):
                public_consumer.check_resolved_imports(self.consumer, package, nodes, offline=False)
            foreign.unlink()
            foreign.symlink_to(artifact)
            with self.assertRaisesRegex(ValueError, "unexpected resolved artifact"):
                public_consumer.check_resolved_imports(self.consumer, package, nodes, offline=False)
        source.write_text("module\nprelude\nimport Tests.Hidden\n")
        with self.assertRaisesRegex(ValueError, "Tests.Hidden"):
            public_consumer._scan(client, package)

    @staticmethod
    def git(path, *args):
        return subprocess.run(["git", "-C", str(path), *args], check=True,
                              capture_output=True, text=True).stdout.strip()

    def checkout(self, path):
        path.mkdir(parents=True)
        (path / ".gitignore").write_text(".lake/\n")
        (path / ".gitattributes").write_text("*.lean text eol=lf\n")
        (path / "lean").mkdir()
        (path / "lean/Zcash.lean").write_text("module\n")
        self.git(path, "init", "-q")
        (path / ".git/info").mkdir(exist_ok=True)
        self.git(path, "add", ".")
        self.commit_fixture(path)
        return self.git(path, "rev-parse", "HEAD")

    def commit_fixture(self, path):
        self.git(path, "-c", "user.name=Client control", "-c", "user.email=client@example.invalid",
                 "-c", "commit.gpgSign=false", "-c", "core.hooksPath=/dev/null", "commit", "-qm", "fixture")

    def test_git_checkout_rejects_wrong_commit_and_dirty_tree(self):
        checkout = self.consumer / "checkout"
        head = self.checkout(checkout)
        package = checkout / "lean"
        (package / ".lake/build").mkdir(parents=True)
        (package / ".lake/build/artifact").write_text("ignored")
        public_consumer.check_git_checkout(package, head)
        with self.assertRaisesRegex(ValueError, "differs from the requested commit"):
            public_consumer.check_git_checkout(package, "b" * 40)
        for dirty in (package / "Zcash.lean", package / "Extra.lean"):
            dirty.write_text("unexpected source")
            with self.subTest(dirty=dirty), self.assertRaisesRegex(ValueError, "differs from the requested commit"):
                public_consumer.check_git_checkout(package, head)
            if dirty.name == "Zcash.lean":
                dirty.write_text("module\n")
            else:
                dirty.unlink()

    def test_git_pin_checks_raw_source_despite_clean_status(self):
        for case in ("assume-unchanged", "skip-worktree", "normalized", "ignored-source", "ignored-config",
                     "lake-override", "replaced-commit"):
            with self.subTest(case=case):
                checkout = self.consumer / case
                head = self.checkout(checkout)
                package = checkout / "lean"
                source = package / "Zcash.lean"
                if case in ("assume-unchanged", "skip-worktree"):
                    self.git(checkout, "update-index", "--" + case, "lean/Zcash.lean")
                    source.write_text("def changed := 9\n")
                elif case == "normalized":
                    source.write_bytes(b"module\r\n")
                    self.git(checkout, "add", "--", "lean/Zcash.lean")
                    selected = self.git(checkout, "rev-parse", f"{head}:lean/Zcash.lean")
                    self.assertEqual(self.git(checkout, "rev-parse", ":lean/Zcash.lean"), selected)
                    selected_bytes = subprocess.run(
                        ["git", "-C", str(checkout), "cat-file", "blob", selected],
                        check=True, capture_output=True).stdout
                    self.assertEqual(selected_bytes, b"module\n")
                    raw_bytes = source.read_bytes()
                    self.assertEqual(raw_bytes, b"module\r\n")
                    self.assertNotEqual(raw_bytes, selected_bytes)
                elif case == "replaced-commit":
                    source.write_text("def changed := 9\n")
                    self.git(checkout, "add", "lean/Zcash.lean")
                    self.commit_fixture(checkout)
                    replacement = self.git(checkout, "rev-parse", "HEAD")
                    self.git(checkout, "replace", head, replacement)
                    self.git(checkout, "checkout", "--detach", head)
                elif case == "lake-override":
                    (package / ".lake").mkdir()
                    (package / ".lake/package-overrides.json").write_text("{}")
                else:
                    extra = "Injected.lean" if case == "ignored-source" else "lakefile.lean"
                    with (checkout / ".git/info/exclude").open("a") as out:
                        out.write(f"\n{extra}\n")
                    (package / extra).write_text("module\n")
                self.assertEqual(self.git(checkout, "rev-parse", "HEAD"), head)
                self.assertEqual(self.git(checkout, "status", "--porcelain", "--untracked-files=all"), "")
                with self.assertRaises(ValueError):
                    public_consumer.check_git_checkout(package, head)

    def test_provisioning_rejects_hidden_source_in_origin_and_existing_stage(self):
        for case in ("assume-unchanged", "skip-worktree", "ignored"):
            with self.subTest(case=case):
                source, client = self.consumer / case / "source", self.consumer / case / "client"
                relative = Path(".lake/packages/mathlib")
                original, clone = source / relative, client / relative
                head = self.checkout(original)
                with patch.object(lean_artifacts, "expected_git_packages", return_value={"mathlib": {"rev": head}}), \
                     patch.object(lean_artifacts, "require_package"):
                    public_consumer.provision_dependencies(source, client)
                    self.assertEqual((clone / "lean/Zcash.lean").read_bytes(), b"module\n")
                    for repo in (clone, original):
                        if case == "ignored":
                            with (repo / ".git/info/exclude").open("a") as out:
                                out.write("\nInjected.lean\n")
                            changed = repo / "lean/Injected.lean"
                        else:
                            self.git(repo, "update-index", "--" + case, "lean/Zcash.lean")
                            changed = repo / "lean/Zcash.lean"
                        changed.write_text("def changed := 9\n")
                        self.assertEqual(self.git(repo, "status", "--porcelain"), "")
                        destination = client if repo == clone else client / "new"
                        with self.assertRaises(ValueError):
                            public_consumer.provision_dependencies(source, destination)
                        self.assertEqual(changed.read_text(), "def changed := 9\n")
                    self.assertFalse((client / "new" / relative).exists())
    def test_upstream_cache_provisioning_is_independent_and_pinned(self):
        source, client = self.consumer / "source", self.consumer / "client"
        alternate = self.consumer / "host-package-cache"
        original = alternate / "mathlib"
        head = self.checkout(original)
        (original / ".lake/build").mkdir(parents=True)
        (original / ".lake/build/artifact").write_text("cached")
        (original / ".lake/packages").mkdir()
        (original / ".lake/packages/foreign").write_text("nested")
        with patch.object(lean_artifacts, "expected_git_packages", return_value={"mathlib": {"rev": head}}), \
             patch.object(lean_artifacts, "require_package"):
            public_consumer.provision_dependencies(source, client, packages_dir=alternate)
            clone = client / ".lake/packages/mathlib"
            self.assertFalse((clone / ".lake/packages").exists())
            artifact = clone / ".lake/build/artifact"
            self.assertEqual(artifact.read_text(), "cached")
            artifact.write_text("changed")
            self.assertEqual((original / ".lake/build/artifact").read_text(), "cached")
            (clone / "lean/Zcash.lean").write_text("modified")
            with self.assertRaisesRegex(ValueError, "differs from the requested commit"):
                public_consumer.provision_dependencies(source, client, packages_dir=alternate)

    def test_vendored_edges_bind_to_pinned_upstream_artifacts(self):
        package = self.consumer / "dependency"
        (package / "Zcash").mkdir(parents=True)
        vendor = package / "vendor/CompElliptic"
        vendor.mkdir(parents=True)
        client = self.consumer / "Client.lean"
        client.write_text("module\nprelude\nimport Zcash.Primitives\n")
        (package / "Zcash/Primitives.lean").write_text("module\nprelude\nimport CompElliptic.Pasta\n")
        (vendor / "Pasta.lean").write_text("module\nprelude\nimport Mathlib.Algebra\n")
        nodes = public_consumer._scan(client, package)
        with self.assertRaisesRegex(ValueError, "CompElliptic.Pasta"):
            public_consumer._check_focused(nodes, ("Zcash.Primitives",))
        toolchain = self.consumer / "toolchain"
        library = package / ".lake/build/lib/lean"
        upstream = self.consumer / ".lake/packages/mathlib/.lake/build/lib/lean"
        module = library / "Zcash/Primitives.olean"
        port = library / "CompElliptic/Pasta.olean"
        for artifact in (module, port, upstream / "Mathlib/Algebra.olean", toolchain / "lib/lean/Mathlib/Algebra.olean"):
            artifact.parent.mkdir(parents=True, exist_ok=True)
            artifact.write_text(str(artifact))

        def resolver(artifact):
            return subprocess.CompletedProcess([], 0, json.dumps({
                "prefix": str(toolchain), "deps": {"PublicClient": [str(module)],
                    "Zcash.Primitives": [str(port)], "CompElliptic.Pasta": [str(artifact)]}}), "")

        with patch.object(public_consumer.subprocess, "run", return_value=resolver(upstream / "Mathlib/Algebra.olean")):
            rows = public_consumer.check_resolved_imports(self.consumer, package, nodes, offline=False)
            self.assertEqual(next(row for row in rows if row["module"] == "Mathlib.Algebra")["artifact_root"], "mathlib")
        with patch.object(public_consumer.subprocess, "run", return_value=resolver(toolchain / "lib/lean/Mathlib/Algebra.olean")):
            with self.assertRaisesRegex(ValueError, "CompElliptic.Pasta -> Mathlib.Algebra"):
                public_consumer.check_resolved_imports(self.consumer, package, nodes, offline=False)

    def test_focused_client_cannot_reach_ironwood_through_allowed_prefix(self):
        package = self.consumer / "dependency"
        client = self.consumer / "FocusedClient.lean"
        client.write_text("module\nimport Zcash.Primitives.Hash\n")
        hash_module = package / "Zcash/Primitives/Hash.lean"
        hash_module.parent.mkdir(parents=True)
        for name in ("Zcash.Primitives.Ironwood", "Zcash.Pools.Orchard.Statement.Ironwood"):
            with self.subTest(name=name):
                ironwood = package.joinpath(*name.split(".")).with_suffix(".lean")
                ironwood.parent.mkdir(parents=True, exist_ok=True)
                ironwood.write_text("import Init\n")
                hash_module.write_text(f"module\nmeta import {name}\n")
                closure = public_consumer._scan(client, package, client_module="FocusedClient")
                with self.assertRaisesRegex(ValueError, re.escape(name)):
                    public_consumer._check_focused(closure, public_consumer._LEAF_BOUNDARY)

    def test_ironwood_client_requires_explicit_git_selection_and_job(self):
        job = self.consumer / "job.json"
        job.touch()
        selected = ("ironwood_client",)
        git = {"git_url": "file:///repo", "revision": "a" * 40}
        with self.assertRaisesRegex(ValueError, "requires --git-url"):
            public_consumer.run_consumer(targets=selected, ironwood_job=job)
        with self.assertRaisesRegex(ValueError, "requires --git-url"):
            public_consumer.run_consumer(targets=selected, **git)
        with self.assertRaisesRegex(ValueError, "requires explicit --target"):
            public_consumer.run_consumer(ironwood_job=job, **git)
        self.assertNotIn("ironwood_client", public_consumer._select_targets(
            (), git_url=git["git_url"], ironwood_job=None))

    def test_equihash_client_is_explicit_and_needs_both_original_headers(self):
        headers = tuple(self.consumer / f"{n}.raw" for n in (200, 48))
        headers[0].touch()
        selected = ("equihash_client",)
        with self.assertRaisesRegex(ValueError, "original .*header files"):
            public_consumer.run_consumer(targets=selected, equihash_headers=headers)
        headers[1].touch()
        with self.assertRaisesRegex(ValueError, "requires --target equihash_client"):
            public_consumer.run_consumer(equihash_headers=headers)
        self.assertNotIn("equihash_client", public_consumer.local_targets(
            public_consumer.ROOT / "examples/public"))

    def test_selected_ironwood_client_scans_its_real_nu8_bridge(self):
        repo = public_consumer.ROOT
        example = repo / "examples/public/IronwoodClient.lean"
        job = self.consumer / "job.json"
        job.touch()
        targets = public_consumer._select_targets(
            ("ironwood_client",), git_url="file:///repo", ironwood_job=job)
        target, = targets
        closure = public_consumer.scan_target(example, repo / "lean", target)
        self.assertIn("Zcash.Experimental.NU8.Authorization.Shielded.Ironwood.Knowledge", closure)

    def test_v7_proof_client_requires_explicit_selection_and_exact_bridge(self):
        repo = public_consumer.ROOT
        example = repo / "examples/downstream/V7Lifecycle.lean"
        self.assertNotIn("V7Lifecycle", public_consumer._select_targets(
            (), git_url="file:///repo", ironwood_job=None))
        target, = public_consumer._select_targets(
            ("V7Lifecycle",), git_url="file:///repo", ironwood_job=None)
        closure = public_consumer.scan_target(example, repo / "lean", target)
        self.assertIn("Zcash.Experimental.NU8.Acceptance.Lifecycle", closure)
        client = self.consumer / example.name
        client.write_text("import Zcash.Experimental.NU8.Acceptance.Source\n" + example.read_text())
        with self.assertRaisesRegex(ValueError, "unexpected legacy proof client import"):
            public_consumer.scan_target(client, repo / "lean", target)

    def test_nu8_pedersen_proof_client_is_explicit(self):
        target = "NU8ProtocolPedersen"
        options = {"git_url": None, "ironwood_job": None}
        self.assertNotIn(target, public_consumer._select_targets((), **options))
        selected, = public_consumer._select_targets((target,), **options)
        repo = public_consumer.ROOT
        example = repo / "examples/downstream/NU8ProtocolPedersen.lean"
        public_consumer.scan_target(example, repo / "lean", selected)
        client = self.consumer / example.name
        client.write_text(example.read_text().replace(
            "module\n", "module\nimport Zcash.Experimental.NU8.Acceptance.Source\n", 1))
        with self.assertRaises(ValueError):
            public_consumer.scan_target(client, repo / "lean", selected)

    def test_nu8_script_opt_in_rejects_an_experimental_meta_edge_or_second_bridge(self):
        target = "NU8ScriptLocal"
        bridge = "Zcash.Experimental.NU8.Acceptance.ScriptLocalSource"
        leaves = ("Zcash.Validation.Historical.ScriptHashes", "Zcash.Validation.Historical.ScriptEcdsa")
        other = "Zcash.Experimental.NU8.Acceptance.Other"
        root = self.consumer / "dependency"
        for name in (bridge, other, *leaves):
            path = root.joinpath(*name.split(".")).with_suffix(".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("module\n")
        example = self.consumer / f"{target}.lean"
        imports = "\n".join(f"meta import {name}" for name in leaves)
        original = f"module\nimport {bridge}\n{imports}\n"
        example.write_text(original)
        self.assertIn(bridge, public_consumer.scan_target(example, root, target))
        for changed in (original + f"import {other}\n", original.replace(f"import {bridge}", f"meta import {bridge}")):
            with self.subTest(changed=changed):
                example.write_text(changed)
                with self.assertRaisesRegex(ValueError, "single ordinary Script bridge"):
                    public_consumer.scan_target(example, root, target)
        example.write_text(original)
        with self.assertRaisesRegex(ValueError, "stable client imported experimental modules"):
            public_consumer.scan_target(example, root, "public_client")

    def test_nu8_local_sapling_client_admits_only_its_two_ordinary_bridges(self):
        target = "nu8_local_sapling_client"
        primary = "Zcash.Experimental.NU8.Acceptance.SaplingLocal"
        lifecycle = "Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Local"
        stable = "Zcash.Stable"
        extra = "Zcash.Experimental.NU8.Acceptance.Other"
        root = self.consumer / "dependency"
        modules = {name: root.joinpath(*name.split(".")).with_suffix(".lean")
                   for name in (primary, lifecycle, stable, extra)}
        for path in modules.values():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("module\n")
        modules[primary].write_text(f"module\nimport {stable}\n")
        example = self.consumer / "NU8LocalSaplingClient.lean"
        ordinary = f"module\nimport {primary}\nimport {lifecycle}\n"
        example.write_text(ordinary)
        nodes = public_consumer.scan_target(example, root, target)
        self.assertIn(lifecycle, nodes)
        with self.assertRaisesRegex(ValueError, "stable client imported experimental modules"):
            public_consumer.scan_target(example, root, "public_client")
        for changed in (ordinary + f"import {extra}\n", ordinary.replace(f"import {lifecycle}", f"meta import {lifecycle}")):
            with self.subTest(changed=changed):
                example.write_text(changed)
                with self.assertRaisesRegex(ValueError, "ordinary public imports"):
                    public_consumer.scan_target(example, root, target)
        example.write_text(ordinary)
        modules[stable].write_text(f"module\nimport {lifecycle}\n")
        with self.assertRaisesRegex(ValueError, "outside its experimental bridge"):
            public_consumer.scan_target(example, root, target)

    def test_runtime_workspace_is_explicit_and_links_only_redjubjub(self):
        runtime = ("NU8RedJubjubRuntime", "NU8EquihashRuntime", "NU8PedersenRuntime")
        options = {"git_url": None, "ironwood_job": None}
        selected = public_consumer._select_targets(runtime[::-1], **options)
        self.assertEqual(selected, list(runtime))
        self.assertTrue(set(runtime).isdisjoint(public_consumer._select_targets((), **options)))
        self.assertTrue(set(runtime).isdisjoint(public_consumer.local_targets(
            public_consumer.ROOT / "examples/public")))
        config = tomllib.loads(public_consumer._client_config('path = "../dependency"', selected))
        self.assertEqual(config["lean_exe"], [{"name": runtime[0], "root": runtime[0]}])
        self.assertEqual(config["lean_lib"], [{"name": target} for target in runtime[1:]])
        with self.assertRaisesRegex(ValueError, "unknown public or composition client target"):
            public_consumer._select_targets((*runtime, "NU8PedersenRuntimeOffPath"), **options)

    def test_redjubjub_runtime_requires_both_phases_in_exact_order(self):
        target = "NU8RedJubjubRuntime"
        pure = "Zcash.Experimental.NU8.Acceptance.RedJubjub"
        bridge = "Zcash.Runtime.NU8RedJubjubPublication"
        self.runtime_publication_header(target, bridge, (
            (f"meta import {pure}\n", ""),
            (f"import {pure}\nmeta import {pure}", f"meta import {pure}\nimport {pure}"),
            (f"meta import {bridge}", f"public meta import {bridge}"),
            (f"\nimport {bridge}", f"\nimport {bridge}\nimport Tests.RedJubjub"),
        ))

    def test_pedersen_runtime_requires_only_its_two_ordinary_bridges_and_one_meta_import(self):
        target = "NU8PedersenRuntime"
        bridge = "Zcash.Runtime.NU8PedersenPublication"
        local = "Zcash.Runtime.NU8LocalSaplingPublication"
        self.runtime_publication_header(target, bridge, (
            (f"import {local}\n", ""),
            (f"import {local}", f"meta import {local}"),
            (f"import {local}", f"import {local}\nimport all Zcash.Validation.Historical.SaplingTreeStaged"),
            (f"meta import {bridge}", f"meta import {bridge}\nimport Zcash.Runtime.NU8RedJubjubPublication"),
            ("module\n", "module\nprelude\n"),
        ))

    def runtime_publication_header(self, target, bridge, mutations):
        repo = public_consumer.ROOT
        example = repo / "examples/downstream" / f"{target}.lean"
        closure = public_consumer.scan_target(example, repo / "lean", target)
        self.assertIn(bridge, closure)
        with self.assertRaisesRegex(ValueError, "non-public dependency"):
            public_consumer.scan_target(example, repo / "lean", "public_client")
        client = self.consumer / example.name
        original = example.read_text()
        for old, new in mutations:
            with self.subTest(import_form=new):
                client.write_text(original.replace(old, new, 1))
                with self.assertRaisesRegex(ValueError, "exact declared publication imports"):
                    public_consumer.scan_target(client, repo / "lean", target)

    def test_equihash_publication_requires_its_explicit_ordinary_bridge(self):
        self.publication_bridge("NU8EquihashRuntime", "Zcash.Runtime.NU8EquihashPublication")

    def test_worker_publication_requires_its_explicit_ordinary_bridge(self):
        self.publication_bridge("NU8WorkerPublication", "Zcash.Runtime.NU8PublicationExperiment")
        sapling = "Zcash.Runtime.NU8LocalSaplingSelected"
        action = "Zcash.Runtime.NU8LocalActionSelected"
        self.runtime_publication_header("NU8LocalPublication", action, (
            (f"import {sapling}\n", ""),
            (f"import {action}\n", ""),
            (f"import {action}", f"meta import {action}"),
            (f"import {action}", f"import {action}\nimport Zcash.Runtime.NU8Selection"),
            (f"import {sapling}", f"import all {sapling}"),
        ))

    def publication_bridge(self, target, bridge):
        repo = public_consumer.ROOT
        example = repo / "examples/downstream" / f"{target}.lean"
        options = {"git_url": None, "ironwood_job": None}
        self.assertNotIn(target, public_consumer._select_targets((), **options))
        selected, = public_consumer._select_targets((target,), **options)
        closure = public_consumer.scan_target(example, repo / "lean", selected)
        self.assertIn(bridge, closure)
        with self.assertRaisesRegex(ValueError, "non-public dependency"):
            public_consumer.scan_target(example, repo / "lean", "public_client")
        client = self.consumer / example.name
        original = example.read_text()
        for modified in (f"import all {bridge}", f"meta import {bridge}", f"public import {bridge}",
                         f"import {bridge}\nimport Init"):
            with self.subTest(import_form=modified):
                client.write_text(original.replace(f"import {bridge}", modified, 1))
                with self.assertRaisesRegex(ValueError, "single ordinary publication import"):
                    public_consumer.scan_target(client, repo / "lean", selected)

    def test_ordinary_client_cannot_access_nu8_ironwood_bridge(self):
        repo = public_consumer.ROOT
        example = repo / "examples/public/PublicClient.lean"
        client = self.consumer / example.name
        client.write_text(example.read_text().replace(
            "module\n", "module\nimport Zcash.Experimental.NU8.Acceptance.Ironwood\n", 1))
        with self.assertRaisesRegex(ValueError, "stable client imported experimental modules: public_client"):
            public_consumer.scan_target(client, repo / "lean", "public_client")

    def test_ironwood_client_cannot_enter_experimental_graph_through_second_root(self):
        repo = public_consumer.ROOT
        example = repo / "examples/public/IronwoodClient.lean"
        client = self.consumer / example.name
        # Source is already in the allowed transitive closure. The independent
        # edge, not its presence in the closure, is the boundary violation.
        client.write_text(example.read_text().replace(
            "import Zcash.Experimental.NU8.Acceptance.Ironwood\n",
            "import Zcash.Experimental.NU8.Acceptance.Ironwood\n"
            "import Zcash.Experimental.NU8.Acceptance.Source\n", 1))
        with self.assertRaisesRegex(ValueError, r"IronwoodClient -> Zcash\.Experimental\.NU8\.Acceptance\.Source"):
            public_consumer.scan_target(client, repo / "lean", "ironwood_client")

    def test_linked_ironwood_requires_formal_accept_not_just_successful_exit(self):
        startup = subprocess.CompletedProcess([], 0, "ok: linked Pallas/Ironwood startup\n")
        for answer in ("", "formalReject\n", "formalAccept\nformalAccept\n"):
            checked = subprocess.CompletedProcess([], 0, answer)
            with self.subTest(answer=answer), patch.object(public_consumer, "_run", side_effect=[startup, checked]), \
                 self.assertRaisesRegex(ValueError, "unexpected linked Ironwood check response"):
                public_consumer._run_ironwood(self.consumer / "bin", self.consumer / "job", self.consumer)

    def test_sapling_proof_run_requires_original_block_and_excludes_default_lane(self):
        target = "sapling_proof_client"
        block = self.consumer / "original.raw"
        with self.assertRaisesRegex(ValueError, "requires .*--sapling-proof-block"):
            public_consumer.run_consumer(targets=(target,))
        with self.assertRaisesRegex(ValueError, "missing original Sapling proof block"):
            public_consumer.run_consumer(targets=(target,), sapling_proof_block=block)
        block.write_bytes(b"fixture path check")
        with self.assertRaisesRegex(ValueError, "requires .*--target sapling_proof_client"):
            public_consumer.run_consumer(sapling_proof_block=block)
        self.assertNotIn(target, public_consumer._select_targets((), git_url=None, ironwood_job=None))

    def test_umbrella_cannot_acquire_an_indirect_certificate_dependency(self):
        package = self.consumer / "dependency"
        (package / "Zcash").mkdir(parents=True)
        (package / "Zcash.lean").write_text("module\npublic import Zcash.Pure\n")
        pure = package / "Zcash/Pure.lean"
        pure.write_text("module\n")
        public_consumer._check_ordinary_umbrella(package)
        cert = "Zcash.Pools.Sapling.Circuit.HistoricalSetupCertificate"
        source = package.joinpath(*cert.split(".")).with_suffix(".lean")
        source.parent.mkdir(parents=True)
        source.write_text("module\n")
        pure.write_text(f"module\nimport {cert}\n")
        with self.assertRaisesRegex(ValueError, "ordinary import Zcash reaches an opt-in"):
            public_consumer._check_ordinary_umbrella(package)

    def test_certificate_execution_requires_every_original_role_input(self):
        target = "sapling_setup_certificate_client"
        files = tuple(self.consumer / name for name in public_consumer._CERTIFICATE_FILES)
        for file in files[:-1]:
            file.touch()
        with self.assertRaisesRegex(ValueError, "expected both original .* and the original phase1 m1"):
            public_consumer.run_consumer(targets=(target,), sapling_cert_files=files)
        files[-1].touch()
        with self.assertRaisesRegex(ValueError, "positive timeout"):
            public_consumer.run_consumer(targets=(target,), sapling_cert_files=files, sapling_cert_timeout=0)
        self.assertNotIn(target, public_consumer._select_targets((), git_url=None, ironwood_job=None))

    def test_accelerated_certificate_requires_explicit_native_link_artifacts(self):
        files = tuple(self.consumer / name for name in public_consumer._CERTIFICATE_FILES)
        for file in files:
            file.touch()
        linked = tuple(self.consumer / name for name in public_consumer._CERTIFICATE_LINK_FILES)
        accelerated = "sapling_setup_certificate_accelerated"
        with self.assertRaisesRegex(ValueError, "required only for the accelerated"):
            public_consumer.run_consumer(targets=(accelerated,), sapling_cert_files=files)
        with self.assertRaisesRegex(ValueError, "requires a native pairing object and archive"):
            public_consumer.run_consumer(targets=(accelerated,), sapling_cert_files=files, sapling_cert_link=linked)
        with self.assertRaisesRegex(ValueError, "required only for the accelerated"):
            public_consumer.run_consumer(targets=("sapling_setup_certificate_client",),
                                         sapling_cert_files=files, sapling_cert_link=linked)

    def test_historical_worker_is_reachable_only_through_the_advertised_publication_import(self):
        target = "IronwoodLocalPublication"
        bridge = "Zcash.Runtime.Historical.LocalPublication"
        worker = "Zcash.Runtime.Historical.BranchRuntime"
        package = self.consumer / "dependency"
        source = self.consumer / f"{target}.lean"
        module = package.joinpath(*bridge.split(".")).with_suffix(".lean")
        module.parent.mkdir(parents=True)
        module.write_text(f"import {worker}\n")
        package.joinpath(*worker.split(".")).with_suffix(".lean").write_text("module\n")
        source.write_text(f"import {bridge}\n")
        self.assertIn(worker, public_consumer.scan_target(source, package, target))
        with self.assertRaisesRegex(ValueError, "non-public dependency"):
            public_consumer.scan_target(source, package, "public_client")
        for imported, reason in ((f"import {worker}", "non-public dependency"),
                                 (f"import {bridge}\nimport {worker}", "non-public dependency"),
                                 (f"import all {bridge}", "modified Lean import without module"),
                                 (f"module\nimport {bridge}", "ordinary public imports")):
            source.write_text(imported + "\n")
            with self.subTest(imported=imported), self.assertRaisesRegex(ValueError, reason):
                public_consumer.scan_target(source, package, target)

    def test_documented_sapling_lifecycle_consumer_uses_the_local_bridge(self):
        repo = public_consumer.ROOT
        target = "NU8SaplingLifecycle"
        source = repo / "examples/downstream/NU8SaplingLifecycle.lean"
        closure = public_consumer.scan_target(source, repo / "lean", target)
        self.assertIn("Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Local", closure)
        client = self.consumer / source.name
        client.write_text(source.read_text().replace("SaplingLifecycle.Local", "SaplingLifecycle", 1))
        with self.assertRaisesRegex(ValueError, "single public proof import"):
            public_consumer.scan_target(client, repo / "lean", target)

    def test_legacy_ironwood_local_client_requires_ordinary_legacy_header(self):
        target = "IronwoodLocalAcceptanceClient"
        imported = "Zcash.Chain.Historical.Ironwood.LocalAcceptance"
        package = self.consumer / "dependency"
        module = package.joinpath(*imported.split(".")).with_suffix(".lean")
        module.parent.mkdir(parents=True)
        module.write_text("import Init\n")
        source = self.consumer / f"{target}.lean"
        source.write_text(f"import {imported}\n")
        self.assertIn(imported, public_consumer.scan_target(source, package, target))
        source.write_text(f"module\nimport {imported}\n")
        with self.assertRaisesRegex(ValueError, "ordinary public imports"):
            public_consumer.scan_target(source, package, target)

    def test_ironwood_local_does_not_accept_comparison_success(self):
        with patch.object(public_consumer, "_run", side_effect=[
                subprocess.CompletedProcess([], 0, "ok: linked Pallas/Ironwood startup\n"),
                subprocess.CompletedProcess([], 0, "formalAccept\n")]):
            with self.assertRaisesRegex(ValueError, "unexpected linked Ironwood local check response"):
                public_consumer._run_ironwood(self.consumer / "bin", self.consumer / "job", self.consumer, local=True)

    def test_workspace_symlink_cannot_hide_inside_the_checkout_parent(self):
        masked = self.consumer / "code"
        masked.mkdir()
        (masked / "project").mkdir()
        disguised = self.consumer / "disguised"
        disguised.symlink_to(masked, target_is_directory=True)
        with patch.object(public_consumer, "ROOT", masked / "project"):
            with self.assertRaisesRegex(ValueError, "outside"):
                public_consumer.run_consumer(workspace_dir=disguised)

    def test_unavailable_sandbox_cannot_fall_back_to_online_execution(self):
        with patch.object(public_consumer.shutil, "which", return_value=None):
            with self.assertRaisesRegex(RuntimeError, "offline consumer isolation requires"):
                public_consumer.run_consumer(workspace_dir=self.consumer)

    @unittest.skipUnless(os.environ.get("ZPOON_TEST_SANDBOX") == "1", "requires host sandbox privileges")
    def test_isolation_probe_checks_real_checkout_and_network_denials(self):
        (self.consumer / "lean-toolchain").write_text(public_consumer.TOOLCHAIN + "\n")
        expected = "sandbox-exec" if sys.platform == "darwin" else "bwrap"
        self.assertEqual(public_consumer._verify_network_isolation(self.consumer), expected)
        with patch.object(public_consumer, "_sandbox", side_effect=lambda args, cwd: args):
            with self.assertRaises(subprocess.CalledProcessError):
                public_consumer._verify_network_isolation(self.consumer)

    def test_linked_client_must_be_a_native_binary(self):
        if sys.platform not in ("darwin", "linux"):
            self.skipTest("checks native Darwin/Linux executables")
        self.assertTrue(public_consumer._native_executable(Path(sys.executable).resolve()))
        script = self.consumer / "foreign-program"
        script.write_text("#!/bin/sh\nexit 0\n")
        script.chmod(0o755)
        with self.assertRaisesRegex(ValueError, "non-native client executable"):
            public_consumer._native_executable(script)

    def test_git_pin_must_be_full_commit(self):
        with self.assertRaises(ValueError):
            public_consumer.run_consumer(git_url="https://example.invalid/repo", revision="main")


class RetainedGroupHashClientTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        self.package = self.root / "lean"
        (self.package / "Zcash").mkdir(parents=True)
        self.example = self.root / "examples/public"
        self.example.mkdir(parents=True)
        selected = public_consumer.ROOT
        shutil.copyfile(selected / "toolchains.lock.toml", self.root / "toolchains.lock.toml")
        for name in ("lakefile.toml", "lean-toolchain", "lake-manifest.json"):
            shutil.copyfile(selected / "lean" / name, self.package / name)
        shutil.copyfile(selected / "examples/public/lean-toolchain", self.example / "lean-toolchain")
        pin = tomllib.loads((self.root / "toolchains.lock.toml").read_text())["lean"]
        self.version = f"Lean (version {pin['release'][1:]}, other-host, commit {pin['source_commit']}, Release)"

    def receipt(self, location="author", *, relative=False, legacy=False, unscoped=False):
        client_dir = self.root / location / "client"
        package_dir = client_dir.with_name("dependency")
        core_dir = self.root / location / "distribution/lib/lean"
        source = self.example / "GroupHashClient.lean"
        body = "import Zcash.Split\nimport Mathlib.Edge\n"
        if legacy:
            body += "import Zcash.Legacy\n"
            (self.package / "Zcash/Legacy.lean").write_text("prelude\n")
        else:
            body = "module\n" + body + "meta import Zcash.Split\n"
        if unscoped:
            body += "import Aesop.Edge\n"
        source.write_text(body)
        (self.package / "Zcash/Split.lean").write_text("module\nprelude\n")
        nodes = public_consumer._scan(source, self.package, client_module="GroupHashClient")
        sources = {}
        for module, node in nodes.items():
            path = client_dir / source.name if module == "GroupHashClient" else (
                package_dir / Path(node["source"]).relative_to(self.package))
            sources[module] = node | {"source": str(path)}
        roots = {"package": package_dir, "mathlib": client_dir / ".lake/packages/mathlib",
                 "aesop": client_dir / ".lake/packages/aesop"}
        bindings = []
        for importer in sorted(nodes):
            for edge in nodes[importer]["imports"]:
                module = edge["module"]
                prefix = module.partition(".")[0]
                owner = {"Zcash": "package", "Mathlib": "mathlib", "Aesop": "aesop"}.get(prefix, "toolchain")
                root = core_dir if owner == "toolchain" else roots[owner] / ".lake/build/lib/lean"
                artifact = root.joinpath(*module.split(".")).with_suffix(".olean")
                regions = () if module in {"Zcash.Legacy", "Aesop.Edge"} else (
                    "olean.private", "olean.server", "ir", "ir.sig")
                bindings.append({"importer": importer, **edge, "artifact": str(artifact), "artifact_root": owner,
                                 "artifact_sha256": "ab" * 32,
                                 "available_regions": [{"path": str(artifact.with_suffix("." + suffix)),
                                                        "sha256": "de" * 32} for suffix in regions]})
        dependency = {"type": "path", "name": "zcashLean", "scope": "", "inherited": False, "copy": False,
                      "dir": "../dependency" if relative else str(package_dir),
                      "configFile": "lakefile.toml", "manifestFile": "lake-manifest.json"}
        manifest = {"version": "1.3.0", "name": "zpoonPublicClient", "lakeDir": ".lake",
                    "packagesDir": ".lake/packages", "fixedToolchain": False,
                    "packages": [dependency, *lean_artifacts.expected_git_packages(inherited=True).values()]}
        config = ('name = "zpoonPublicClient"\n\n[[require]]\nname = "zcashLean"\n'
                  f'path = {json.dumps(str(package_dir))}\n\n[[lean_exe]]\n'
                  'name = "grouphash_client"\nroot = "GroupHashClient"\n')
        return {"schema": "zpoon.public-consumer.closure.v3", "client": "GroupHashClient",
                "target": "grouphash_client", "package": str(package_dir), "toolchain": public_consumer.TOOLCHAIN,
                "toolchain_version": self.version, "sources": sources, "bindings": bindings, "manifest": manifest,
                "package_inputs": {name: hashlib.sha256((self.package / name).read_bytes()).hexdigest()
                                   for name in ("lakefile.toml", "lean-toolchain", "lake-manifest.json")},
                "inputs": {"lakefile.toml": hashlib.sha256(config.encode()).hexdigest(),
                           "lean-toolchain": hashlib.sha256((self.example / "lean-toolchain").read_bytes()).hexdigest(),
                           "lake-manifest.json": hashlib.sha256(json.dumps(manifest, indent=3).encode()).hexdigest()},
                "executable": str(client_dir / ".lake/build/bin/grouphash_client"), "executable_sha256": "34" * 32}

    def validate(self, receipt):
        return retained_client.validate(receipt, root=self.root, compiler_version=self.version)

    def test_selected_receipt_is_portable_and_discloses_unavailable_bytes(self):
        for location, relative in (("original", False), ("relocated abroad", True)):
            with self.subTest(location=location):
                record = self.receipt(location, relative=relative)
                report = self.validate(record)
                self.assertEqual(report["artifactCoverage"], "complete recorded availability")
                self.assertEqual(report["artifactLoading"], "not verified")
                self.assertEqual(report["manifestSelection"], "checked")
                self.assertIn("unverified", report["inputHashes"]["client"]["lake-manifest.json"])
                self.assertNotEqual(record["package_inputs"]["lake-manifest.json"], record["inputs"]["lake-manifest.json"])

    def test_foreign_inherited_mathlib_selection_is_not_a_manifest_hash_check(self):
        for field, altered in (("rev", "0" * 40), ("inputRev", "0" * 40), ("url", "file:///foreign"),
                               ("subDir", "lean"), ("inherited", 1), ("inherited", False), ("type", "path")):
            with self.subTest(field=field, altered=altered):
                record = self.receipt()
                entries = record["manifest"]["packages"]
                next(entry for entry in entries if entry["name"] == "mathlib")[field] = altered
                record["inputs"]["lake-manifest.json"] = hashlib.sha256(
                    json.dumps(record["manifest"], indent=3).encode()).hexdigest()
                with self.assertRaisesRegex(ValueError, "unexpected inherited client dependency inventory"):
                    self.validate(record)

    def test_manifest_requires_exact_unique_inventory_and_selected_root_role(self):
        for change, category in (("missing", "dependency names"), ("duplicate", "duplicate .* dependency inventory"),
                                 ("extra", "dependency names"), ("root", "foreign client dependency"),
                                 ("kind", "foreign client dependency"), ("copy", "foreign client dependency"),
                                 ("flag", "foreign client dependency"), ("schema", "unexpected client dependency inventory")):
            with self.subTest(change=change):
                record = self.receipt()
                manifest = record["manifest"]
                root, *inherited = manifest["packages"]
                if change == "missing":
                    manifest["packages"].pop()
                elif change == "duplicate":
                    manifest["packages"].append(inherited[0])
                elif change == "extra":
                    manifest["packages"].append(inherited[0] | {"name": "Other"})
                elif change == "root":
                    root["dir"] = "../../foreign/dependency"
                elif change == "kind":
                    root["type"] = "git"
                elif change == "copy":
                    root["copy"] = 0
                elif change == "flag":
                    root["inherited"] = 0
                else:
                    manifest["version"] = "1.2.0"
                with self.assertRaisesRegex(ValueError, category):
                    self.validate(record)

    def test_client_and_package_inputs_are_checked_in_their_own_roles(self):
        for role, name, category in (
                ("package_inputs", "lakefile.toml", "client package inputs"),
                ("package_inputs", "lean-toolchain", "client package inputs"),
                ("package_inputs", "lake-manifest.json", "client package inputs"),
                ("inputs", "lakefile.toml", "client lakefile.toml input"),
                ("inputs", "lean-toolchain", "client lean-toolchain input"),
                ("inputs", "lake-manifest.json", "client lake-manifest.json input digest")):
            with self.subTest(role=role, name=name):
                record = self.receipt()
                record[role][name] = "malformed" if role == "inputs" and name == "lake-manifest.json" else "0" * 64
                with self.assertRaisesRegex(ValueError, category):
                    self.validate(record)
        record = self.receipt()
        record["inputs"] = record["package_inputs"]
        with self.assertRaisesRegex(ValueError, "client lakefile.toml input"):
            self.validate(record)
        record = self.receipt()
        del record["inputs"]["lake-manifest.json"]
        with self.assertRaisesRegex(ValueError, "client input inventory"):
            self.validate(record)
        record = self.receipt()
        del record["schema"]
        with self.assertRaisesRegex(ValueError, "client schema"):
            self.validate(record)

    def test_all_occurrences_of_a_required_companion_are_checked(self):
        for module in ("Zcash.Split", "Init", "Mathlib.Edge"):
            for suffix in (".olean.private", ".olean.server", ".ir", ".ir.sig", ""):
                with self.subTest(module=module, suffix=suffix):
                    record = self.receipt()
                    for binding in record["bindings"]:
                        if binding["module"] == module:
                            binding["available_regions"] = [part for part in binding["available_regions"]
                                                            if not part["path"].endswith(suffix)]
                    with self.assertRaisesRegex(ValueError, "client required artifact regions"):
                        self.validate(record)

    def test_genuine_legacy_absence_and_unscoped_external_availability(self):
        legacy = self.validate(self.receipt(legacy=True))
        self.assertEqual(legacy["artifactCoverage"], "complete recorded availability")
        partial = self.validate(self.receipt(unscoped=True))
        self.assertEqual(partial["artifactCoverage"], "partial recorded availability")
        self.assertEqual(partial["unscopedArtifactModules"], ["Aesop.Edge"])

    def test_repeated_edges_and_artifact_source_roles_cannot_drift(self):
        for field, category in (("artifact_sha256", "client artifact identity"),
                                ("available_regions", "client region inventory"),
                                ("artifact", "client artifact path"),
                                ("companion", "client artifact region path"),
                                ("source", "public source/import mismatch"),
                                ("phase", "public import binding")):
            with self.subTest(field=field):
                record = self.receipt()
                edge = next(row for row in record["bindings"]
                            if row["module"] == "Zcash.Split" and row["phase"] == "meta")
                if field == "available_regions":
                    edge[field][0]["sha256"] = "90" * 32
                elif field == "source":
                    record["sources"]["Zcash.Split"]["source"] = "/foreign/Zcash/Split.lean"
                elif field == "artifact":
                    edge[field] = "/foreign/Zcash/Split.olean"
                elif field == "companion":
                    edge["available_regions"][0]["path"] = "/foreign/Zcash/Split.olean.private"
                elif field == "phase":
                    edge[field] = "ordinary"
                else:
                    edge[field] = "90" * 32
                with self.assertRaisesRegex(ValueError, category):
                    self.validate(record)


if __name__ == "__main__":
    unittest.main()
