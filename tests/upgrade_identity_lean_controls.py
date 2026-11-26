#!/usr/bin/env python3
"""Actual-Lean controls for the checked-in upgrade identity projection."""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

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
            'roots = ["Zcash.Network.Public"]\n',
            encoding="utf-8",
        )
        shutil.copy2(ROOT / "lean/Zcash/Network/Public.lean", lean / "Zcash/Network/Public.lean")
        shutil.copy2(ROOT / "lean/Zcash/Meta/UpgradeIdentityExport.lean",
                     lean / "Zcash/Meta/UpgradeIdentityExport.lean")
        shutil.copy2(ROOT / "requirements/upgrade-identities.json",
                     root / "requirements/upgrade-identities.json")

    def test_actual_lean_rejects_missing_modeled_identity(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zpoon-upgrade-lean-") as directory:
            root = Path(directory)
            self.stage(root)
            projection = root / "requirements/upgrade-identities.json"
            document = json.loads(projection.read_text(encoding="utf-8"))
            removed = next(row for row in document["rows"] if row["constructor"] == "nu6_1")
            document["rows"].remove(removed)
            projection.write_text(json.dumps(document), encoding="utf-8")
            with self.assertRaisesRegex(
                upgrade_identities.UpgradeIdentityError,
                "does not match actual modeled Lean identities",
            ):
                upgrade_identities.verify_lean(root, lake=LAKE)
            print("rejected: modeled upgrade missing from projection (NU6.1)")

    def test_actual_lean_rejects_unmapped_future_constructor(self) -> None:
        with tempfile.TemporaryDirectory(prefix="zpoon-upgrade-lean-") as directory:
            root = Path(directory)
            self.stage(root)
            public = root / "lean/Zcash/Network/Public.lean"
            text = public.read_text(encoding="utf-8")
            self.assertIn("  | nu7\nderiving Repr, DecidableEq", text)
            public.write_text(
                text.replace("  | nu7\nderiving Repr, DecidableEq",
                             "  | nu7\n  | future\nderiving Repr, DecidableEq"),
                encoding="utf-8",
            )
            with self.assertRaises(OSError):
                upgrade_identities.generate(root, lake=LAKE)
            print("rejected: unmapped Lean upgrade identity (future)")


if __name__ == "__main__":
    unittest.main()
