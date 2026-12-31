import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import types
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parents[1] / "examples/downstream"


def load_inventory():
    spec = importlib.util.spec_from_file_location("nu8_inventory", HERE / "nu8_inventory.py")
    inventory = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(inventory)
    return inventory


inventory = load_inventory()


class InventoryControls(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        for name in ("lakefile.toml", "NU8Consumer.lean",
                     *(f"{client}.lean" for client in inventory.lean_owners.LEGACY_PROOF_CLIENTS)):
            shutil.copyfile(HERE / name, self.root / name)
        for name in inventory.REVIEWED | {"NU8EquihashRuntime", "NU8WorkerPublication"} | inventory.OPT_IN_EXECUTABLES:
            (self.root / f"{name}.lean").touch()

    def aggregate(self, old, new):
        path = self.root / "NU8Consumer.lean"
        path.write_text(path.read_text().replace(old, new))

    def test_reviewed_inventory(self):
        inventory.check(HERE)

    def test_comments_and_whitespace(self):
        self.aggregate("-- This is an opt-in aggregate, not a stable umbrella.",
                       "/- outer /- nested -/ comment -/\n-- another comment")
        self.aggregate("import V7Envelope\n", "  import /- ordinary -/ V7Envelope -- end\n")
        self.aggregate("import FeesNsm\n", "import FeesNsm /- trailing /- note -/ -/\n")
        inventory.check(self.root)

    def test_legacy_consumer_import_identity(self):
        path = self.root / "HistoricalPoseidon.lean"
        source = path.read_text()
        path.write_text("/- nested /- import NotARealModule -/ comment -/\n" + source)
        inventory.check(self.root)
        path.write_text(source.replace("import Zcash.Chain.Historical.Ironwood.Poseidon",
                                       "import Zcash.Experimental.NU8.Acceptance.Ironwood"))
        with self.assertRaises(ValueError):
            inventory.check(self.root)

    def test_v7_proof_cannot_substitute_the_historical_bridge(self):
        path = self.root / "V7Lifecycle.lean"
        path.write_text((self.root / "HistoricalPoseidon.lean").read_text())
        with self.assertRaises(ValueError):
            inventory.check(self.root)

    def test_omission(self):
        self.aggregate("import V7Envelope\n", "")
        with self.assertRaises(ValueError):
            inventory.check(self.root)

    def test_equal_count_substitution(self):
        self.aggregate("import V7Envelope\n", "import Consumer\n")
        with self.assertRaises(ValueError):
            inventory.check(self.root)

    def test_equal_count_duplicate(self):
        self.aggregate("import V7Envelope\n", "import V7Shielded\n")
        with self.assertRaises(ValueError):
            inventory.check(self.root)

    def test_historical_and_nu8_lifecycle_are_not_interchangeable(self):
        self.aggregate("import NU8SaplingLifecycle\n", "import V4SaplingLifecycle\n")
        with self.assertRaisesRegex(ValueError, "experimental consumer imports differ"):
            inventory.check(self.root)

    def test_commented_out_import(self):
        self.aggregate("import V7Envelope\n", "/-\nimport V7Envelope\n-/\n")
        with self.assertRaises(ValueError):
            inventory.check(self.root)

    def test_string_only_import_and_command_body(self):
        self.aggregate("import V7Envelope\n", 'def fake := "import V7Envelope"\n')
        with self.assertRaises(ValueError):
            inventory.check(self.root)
        self.aggregate('def fake := "import V7Envelope"\n', "import V7Envelope\n")
        self.aggregate("import V7Shielded\n", "import V7Shielded\n#check Nat\n")
        with self.assertRaises(ValueError):
            inventory.check(self.root)

    def test_unauthorized_import_phases(self):
        for replacement in ("meta import V7Envelope", "import all V7Envelope",
                            "public import V7Envelope", "public meta import V7Envelope"):
            with self.subTest(replacement=replacement):
                path = self.root / "NU8Consumer.lean"
                original = path.read_text()
                path.write_text(original.replace("import V7Envelope", replacement))
                with self.assertRaises(ValueError):
                    inventory.check(self.root)
                path.write_text(original)

    def test_malformed_header(self):
        for replacement in ("import", "import V7Envelope..Bad", "/- unterminated"):
            with self.subTest(replacement=replacement):
                path = self.root / "NU8Consumer.lean"
                original = path.read_text()
                path.write_text(original.replace("import V7Envelope", replacement))
                with self.assertRaises(ValueError):
                    inventory.check(self.root)
                path.write_text(original)

    def test_missing_or_duplicate_lake_target(self):
        path = self.root / "lakefile.toml"
        original = path.read_text()
        target = '[[lean_lib]]\nname = "NU8Consumer"\n'
        for replacement in ("", target + "\n" + target):
            with self.subTest(replacement=replacement):
                path.write_text(original.replace(target, replacement))
                with self.assertRaises(ValueError):
                    inventory.check(self.root)

    def test_lake_library_must_bind_reviewed_source(self):
        path = self.root / "lakefile.toml"
        original = path.read_text()
        for old, new in (
            ('name = "NU8Consumer"\n', 'name = "NU8Consumer"\nroots = ["Consumer"]\n'),
            ('name = "V7Envelope"\n', 'name = "V7Envelope"\nglobs = ["Consumer"]\n'),
            ('name = "consensusDownstream"\n', 'name = "consensusDownstream"\nsrcDir = "elsewhere"\n'),
        ):
            with self.subTest(new=new):
                path.write_text(original.replace(old, new))
                with self.assertRaises(ValueError):
                    inventory.check(self.root)

    def test_script_executable_must_bind_its_reviewed_root(self):
        path = self.root / "lakefile.toml"
        original = path.read_text()
        entry = '[[lean_exe]]\nname = "NU8ScriptLocal"\nroot = "NU8ScriptLocal"\n'
        for replacement in ("", entry + entry, entry.replace('root = "NU8ScriptLocal"', 'root = "Consumer"'),
                            entry.replace("[[lean_exe]]", "[[lean_lib]]")):
            with self.subTest(replacement=replacement):
                path.write_text(original.replace(entry, replacement))
                with self.assertRaisesRegex(ValueError, "opt-in Lake executable configuration"):
                    inventory.check(self.root)

    def test_parser_ignores_ambient_modules_and_path(self):
        fake = types.ModuleType("lean_header")
        fake.read_header = lambda _: self.fail("ambient parser used")
        with patch.dict(sys.modules, {"lean_header": fake, "lean_artifacts": fake, "tools": fake}):
            load_inventory().check(self.root)
        (self.root / "lean_header.py").write_text('raise RuntimeError("ambient parser used")\n')
        env = dict(os.environ, PYTHONPATH=str(self.root))
        subprocess.run([sys.executable, "-B", str(HERE / "nu8_inventory.py"), str(self.root)],
                       cwd=self.root, env=env, check=True, capture_output=True, text=True)

    def test_missing_source(self):
        missing = self.root / "NU8DeploymentSelection.lean"
        missing.unlink()
        with self.assertRaises(ValueError):
            inventory.check(self.root)
        missing.symlink_to(self.root / "V7Envelope.lean")
        with self.assertRaises(ValueError):
            inventory.check(self.root)

    def test_experimental_target_is_not_default(self):
        path = self.root / "lakefile.toml"
        original = path.read_text()
        for name in ("NU8Consumer", "NU8ProtocolPedersen", "NU8PedersenRuntime",
                     "NU8EquihashRuntime", "NU8WorkerPublication", "NU8ScriptLocal", "V7Envelope",
                     *inventory.lean_owners.LEGACY_PROOF_CLIENTS):
            with self.subTest(name=name):
                path.write_text(original.replace('defaultTargets = [', f'defaultTargets = ["{name}", '))
                with self.assertRaises(ValueError):
                    inventory.check(self.root)


if __name__ == "__main__":
    unittest.main()
