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
        client.write_text("module\nimport Zcash.Good Tests.Hidden\n")
        with self.assertRaisesRegex(ValueError, "Tests.Hidden"):
            public_consumer._closure(client, package)

    def test_import_closure_rejects_transitive_test_module(self):
        package = self.consumer / "dependency"
        (package / "Zcash").mkdir(parents=True)
        (package / "Zcash/Good.lean").write_text("module\nimport Tests.Hidden\n")
        client = self.consumer / "Client.lean"
        client.write_text("module\nimport Zcash.Good\n")
        with self.assertRaisesRegex(ValueError, "Tests.Hidden"):
            public_consumer._closure(client, package)

    def test_git_pin_must_be_full_commit(self):
        with self.assertRaises(ValueError):
            public_consumer.run_consumer(git_url="https://example.invalid/repo", revision="main")


if __name__ == "__main__":
    unittest.main()
