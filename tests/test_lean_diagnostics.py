import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import lean_diagnostics as diag


class DiagnosticControls(unittest.TestCase):
    def test_public_exception_requires_the_named_declaration_and_binding(self):
        path = "Zcash/Chain/Historical/AcceptanceProofs.lean"
        source = ("namespace Zcash.Chain.Historical\n"
                  "theorem acceptedStep_nsm_recurrence\n"
                  "    (preparation : True) : True := trivial\n"
                  "theorem another\n"
                  "    (preparation : True) : True := trivial\n")
        message = "Variable name `preparation` is not explicitly referenced."
        args = path, source, "linter.unusedVariables"
        self.assertIn("source association", diag.exception(*args, 2, 5, message))
        self.assertIsNone(diag.exception(*args, 4, 5, message))
        self.assertIsNone(diag.exception(*args, 2, 6, message))

    def test_deprecated_import_exception_does_not_allow_an_ordinary_import(self):
        scope = "Tests/Lifecycle.lean"
        module = "Mathlib.Tactic.SwapVar"
        kind = "deprecated-import:" + module
        generated = f"module\n-- BEGIN generated private audit imports (tools/module_audits.py)\nimport all {module}\n"
        ordinary = generated.replace("import all", "import")
        self.assertIn("private artifact", diag.exception(scope, generated, kind, 2, 0, ""))
        self.assertIsNone(diag.exception(scope, ordinary, kind, 2, 0, ""))
        self.assertIsNone(diag.exception(scope, generated, "deprecated-import:Other", 2, 0, ""))
        self.assertIsNone(diag.exception("Tests/Other.lean", generated, kind, 2, 0, ""))

    def test_same_count_diagnostic_from_a_different_occurrence_does_not_match(self):
        text = "𝑥 warning warning"
        cli = {"severity": "warning", "pos": {"line": 1, "column": 2}, "data": "This simp argument is unused:"}
        editor = {"severity": 2, "range": {"start": {"line": 0, "character": 3}}, "message": cli["data"]}
        compiler = diag.warning_keys([cli], text)
        self.assertEqual(compiler, diag.warning_keys([editor], text, server=True))
        editor["range"]["start"]["character"] = 11
        self.assertNotEqual(compiler, diag.warning_keys([editor], text, server=True))

    def test_stale_notification_cannot_poison_or_satisfy_version_two(self):
        uri = "file:///workspace/Control.lean"
        events = []

        def note(method, params, outgoing=False, **fields):
            events.append({"kind": "request" if "id" in fields else "notification",
                           "direction": "clientToServer" if outgoing else "serverToClient",
                           "msg": {"method": method, "params": params, **fields}})

        def end_version(version):
            note("$/lean/fileProgress", {"textDocument": {"uri": uri, "version": version}, "processing": []})
            note("textDocument/waitForDiagnostics", {"uri": uri, "version": version}, True, id=version)
            events.append({"kind": "response", "direction": "serverToClient", "msg": {"id": version, "result": {}}})

        note("textDocument/didOpen", {"dependencyBuildMode": "never",
             "textDocument": {"uri": uri, "version": 1, "text": "before"}}, True)
        warning = {"severity": 2, "message": "warning"}
        note("textDocument/publishDiagnostics", {"uri": uri, "version": 1, "diagnostics": [warning]})
        end_version(1)
        note("textDocument/didChange", {"textDocument": {"uri": uri, "version": 2},
             "contentChanges": [{"text": "after"}]}, True)
        note("textDocument/didSave", {"textDocument": {"uri": uri}, "text": "after"}, True)
        note("textDocument/publishDiagnostics", {"uri": uri, "version": 1, "diagnostics": [warning]})
        end_version(2)
        encode = lambda rows: "\n".join(map(json.dumps, rows))
        snapshots = {1: "before", 2: "after"}
        versions, _ = diag.lsp_versions(encode(events), snapshots, uri)
        self.assertEqual(versions, {1: [warning], 2: []})
        with self.assertRaisesRegex(ValueError, "missing versioned"):
            diag.lsp_versions(encode(events[:-1]), snapshots, uri)


if __name__ == "__main__":
    unittest.main()
