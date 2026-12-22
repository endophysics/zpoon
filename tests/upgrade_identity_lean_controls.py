#!/usr/bin/env python3
"""Actual-Lean controls for the checked-in upgrade identity projection."""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import upgrade_identities
LAKE = os.environ.get("ZPOON_LAKE", "lake")


class UpgradeIdentityLeanControls(unittest.TestCase):
    def stage(self, root: Path) -> None:
        lean = root / "lean"
        (lean / "Zcash/Network").mkdir(parents=True)
        (lean / "Zcash/Meta").mkdir(parents=True)
        (root / "requirements").mkdir()
        shutil.copy2(ROOT / "lean/lean-toolchain", lean / "lean-toolchain")
        (lean / "lakefile.toml").write_text(
            'name = "upgradeIdentityControls"\n'
            'version = "0.1.0"\n\n'
            '[[lean_lib]]\n'
            'name = "Zcash"\n'
            'roots = ["Zcash.Network.Public"]\n', encoding="utf-8",
        )
        shutil.copy2(ROOT / "lean/Zcash/Network/Public.lean", lean / "Zcash/Network/Public.lean")
        shutil.copy2(ROOT / "lean/Zcash/Meta/UpgradeIdentityExport.lean",
                     lean / "Zcash/Meta/UpgradeIdentityExport.lean")
        shutil.copy2(ROOT / "requirements/upgrade-identities.json",
                     root / "requirements/upgrade-identities.json")

    def baseline(self, root: Path) -> list[dict]:
        self.stage(root)
        rows = upgrade_identities.verify_lean(root, lake=LAKE)
        self.assertTrue(any(row["constructor"] == "nu6_1" for row in rows))
        return rows

    def test_actual_lean_exports_unchanged_projection(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zpoon-upgrade-lean-") as directory:
            self.baseline(Path(directory))

    def test_actual_lean_rejects_missing_modeled_identity(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zpoon-upgrade-lean-") as directory:
            root = Path(directory)
            self.baseline(root)
            projection = root / "requirements/upgrade-identities.json"
            document = json.loads(projection.read_text(encoding="utf-8"))
            removed = next(row for row in document["rows"] if row["constructor"] == "nu6_1")
            document["rows"].remove(removed)
            projection.write_text(json.dumps(document), encoding="utf-8")
            with self.assertRaisesRegex(upgrade_identities.UpgradeIdentityError,
                                        "does not match actual modeled Lean identities"):
                upgrade_identities.verify_lean(root, lake=LAKE)

    def test_actual_lean_rejects_unmapped_future_constructor(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zpoon-upgrade-lean-") as directory:
            root = Path(directory)
            self.baseline(root)
            public = root / "lean/Zcash/Network/Public.lean"
            text = public.read_text(encoding="utf-8")
            anchor = "  | nu7\nderiving Repr, DecidableEq"
            self.assertEqual(text.count(anchor), 1)
            text = text.replace(anchor, "  | nu7\n  | future\nderiving Repr, DecidableEq")
            public.write_text(text, encoding="utf-8")

            # Inspect structured compiler diagnostics at the two identity mappings,
            # not merely the fact that some compilation failed.
            result = subprocess.run(
                [LAKE, "env", "lean", "--json", "Zcash/Network/Public.lean"],
                cwd=root / "lean", capture_output=True, text=True, timeout=120,
            )
            self.assertNotEqual(result.returncode, 0)
            diagnostics = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
            errors = [item for item in diagnostics if item.get("severity") == "error"]
            self.assertTrue(errors)
            for item in errors:
                self.assertTrue(item["data"].startswith("Missing cases:\n"), item)
                self.assertIn("future", item["data"])
            for declaration in ("def Upgrade.code", "def Upgrade.catalogLabel"):
                start = text[:text.index(declaration)].count("\n") + 1
                end = text.index("\n\n", text.index(declaration))
                last = text[:end].count("\n") + 1
                self.assertTrue(any(start <= item["pos"]["line"] <= last for item in errors),
                                (declaration, errors))
            with self.assertRaises(upgrade_identities.UpgradeIdentityExecutionError) as caught:
                upgrade_identities.generate(root, lake=LAKE)
            self.assertEqual((caught.exception.stage, caught.exception.reason), ("build", "nonzero"))
            print("rejected: unmapped Lean upgrade identity (future), at code and catalogLabel")

    def test_unrelated_source_failures_are_invalid(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zpoon-upgrade-lean-") as directory:
            root = Path(directory)
            self.baseline(root)
            public = root / "lean/Zcash/Network/Public.lean"
            original = public.read_text(encoding="utf-8")
            for bad in (original + "\nthis is not Lean syntax !!!\n",
                        original.replace("public import Std", "public import MissingUpgradeControl")):
                with self.subTest(source=bad[-80:]):
                    public.write_text(bad, encoding="utf-8")
                    with self.assertRaises(upgrade_identities.UpgradeIdentityExecutionError) as caught:
                        upgrade_identities.generate(root, lake=LAKE)
                    self.assertEqual((caught.exception.stage, caught.exception.reason),
                                     ("build", "nonzero"))

    def test_compiler_and_output_failures_are_invalid(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zpoon-upgrade-lean-") as directory:
            root = Path(directory)
            self.stage(root)
            with self.assertRaises(upgrade_identities.UpgradeIdentityExecutionError) as caught:
                upgrade_identities.generate(root, lake=str(root / "missing-lake"))
            self.assertEqual((caught.exception.stage, caught.exception.reason), ("build", "unavailable"))
            fake = root / "fake-lake"
            for body, reason in (("exit 9", "nonzero"), ("kill -TERM $$", "signal")):
                fake.write_text("#!/bin/sh\n" + body + "\n", encoding="utf-8")
                fake.chmod(0o755)
                with self.assertRaises(upgrade_identities.UpgradeIdentityExecutionError) as caught:
                    upgrade_identities.generate(root, lake=str(fake))
                self.assertEqual((caught.exception.stage, caught.exception.reason), ("build", reason))
            fake.write_text('#!/bin/sh\n[ "$1" = build ] && exit 0\nexit 7\n', encoding="utf-8")
            with self.assertRaises(upgrade_identities.UpgradeIdentityExecutionError) as caught:
                upgrade_identities.generate(root, lake=str(fake))
            self.assertEqual((caught.exception.stage, caught.exception.reason), ("export", "nonzero"))
            fake.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            with self.assertRaises(upgrade_identities.UpgradeIdentityOutputError):
                upgrade_identities.generate(root, lake=str(fake))
            with mock.patch.object(upgrade_identities.subprocess, "run",
                                   side_effect=subprocess.TimeoutExpired("lake", 120)):
                with self.assertRaises(upgrade_identities.UpgradeIdentityExecutionError) as caught:
                    upgrade_identities.generate(root, lake=LAKE)
                self.assertEqual((caught.exception.stage, caught.exception.reason), ("build", "timeout"))


if __name__ == "__main__":
    unittest.main()
