import importlib.util
from pathlib import Path
import shutil
import tempfile
import unittest

HERE = Path(__file__).parent
spec = importlib.util.spec_from_file_location("nu8_inventory", HERE / "nu8_inventory.py")
inventory = importlib.util.module_from_spec(spec)
spec.loader.exec_module(inventory)


class InventoryControls(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        for path in [HERE / "lakefile.toml", *HERE.glob("*.lean")]:
            shutil.copyfile(path, self.root / path.name)

    def aggregate(self, old, new):
        path = self.root / "NU8Consumer.lean"
        path.write_text(path.read_text().replace(old, new))

    def test_reviewed_inventory(self):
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

    def test_commented_out_import(self):
        self.aggregate("import V7Envelope\n", "/-\nimport V7Envelope\n-/\n")
        with self.assertRaises(ValueError):
            inventory.check(self.root)

    def test_missing_source(self):
        (self.root / "NU8DeploymentSelection.lean").unlink()
        with self.assertRaises(ValueError):
            inventory.check(self.root)

    def test_experimental_target_is_not_default(self):
        path = self.root / "lakefile.toml"
        path.write_text(path.read_text().replace('defaultTargets = [', 'defaultTargets = ["NU8Consumer", '))
        with self.assertRaises(ValueError):
            inventory.check(self.root)


if __name__ == "__main__":
    unittest.main()
