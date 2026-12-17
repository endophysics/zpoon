"""Controls for source-selected mutation artifact roles; no Lean build required."""
from hashlib import sha256
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from lean_artifacts import module_files
from mutation_module_closure import Closure, sysroot_digest


class SysrootControls(unittest.TestCase):
    def test_companion_identity_and_foreign_link(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            lean = root / 'lib/lean'
            lean.mkdir(parents=True)
            (lean / 'Init.olean').write_bytes(b'interface')
            private = lean / 'Init.olean.private'
            private.write_bytes(b'private')
            first = sysroot_digest(root)
            private.write_bytes(b'foreign private')
            self.assertNotEqual(first, sysroot_digest(root))
            private.unlink()
            private.symlink_to('/dev/null')
            with self.assertRaises(ValueError):
                sysroot_digest(root)


class HeaderGraphControls(unittest.TestCase):
    def test_private_and_meta_edges_rebuild_consumers(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / 'lean/Zcash'
            source.mkdir(parents=True)
            (source / 'A.lean').write_text('module\npublic def a := 1\n')
            (source / 'B.lean').write_text('module\nmeta import Zcash.A\n-- import Foreign.X\n')
            (source / 'Probe.lean').write_text('module\nimport Zcash.B\n')
            graph = Closure(root, ['Zcash.Probe'], None)
            self.assertEqual(graph.affected(['Zcash.A'], ['Zcash.Probe']),
                             ['Zcash.A', 'Zcash.B', 'Zcash.Probe'])

    def test_foreign_root_rejected(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / 'lean/Zcash'
            source.mkdir(parents=True)
            (source / 'A.lean').write_text('module\nmeta import Foreign.Code\n')
            with self.assertRaises(ValueError):
                Closure(root, ['Zcash.A'], None)


class ArtifactControls(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.base = self.root / 'base'
        self.base.mkdir()
        self.closure = Closure.__new__(Closure)
        self.closure.directory = self.base
        self.closure.order = ['Zcash.A', 'Zcash.B']
        self.closure.env = {}
        self.closure.compiler = 'a' * 64
        self.closure.sysroot = 'c' * 64
        self.closure.root = self.root / 'source'
        self.closure.inputs = {}
        self.closure.sources = {}
        for module in self.closure.order:
            source = self.closure.relative(module)
            data = ('module\n-- ' + module).encode()
            for parent in (self.base, self.closure.root):
                path = parent / source
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
            self.closure.sources[module] = sha256(data).hexdigest()
            for role, path in module_files(self.base / (module.replace('.', '/') + '.olean')).items():
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes((module + role).encode())
        self.closure.inventory = self.closure.capture(self.base, self.closure.order)

    def test_embedded_profile_is_bound_to_compiled_closure(self):
        name = 'profiles/configured-regtest-nu7.json'
        self.closure.inputs = {name: sha256(b'reviewed').hexdigest()}
        profile = self.root / name
        profile.parent.mkdir()
        profile.write_bytes(b'reviewed')
        self.closure.check(self.base, self.closure.inventory)
        profile.write_bytes(b'replaced')
        with self.assertRaisesRegex(ValueError, 'embedded profile'):
            self.closure.check(self.base, self.closure.inventory)
        profile.unlink()
        with self.assertRaisesRegex(ValueError, 'embedded profile'):
            self.closure.check(self.base, self.closure.inventory)

    def test_substituted_or_missing_companions(self):
        for role in ('.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig'):
            with self.subTest(role=role):
                path = module_files(self.base / 'Zcash/A.olean')[role]
                original = path.read_bytes()
                path.write_bytes(module_files(self.base / 'Zcash/B.olean')[role].read_bytes())
                with self.assertRaises(ValueError):
                    self.closure.overlay(self.root / ('swap-' + role), ['Zcash.B'])
                path.write_bytes(original)
                path.unlink()
                with self.assertRaises(ValueError):
                    self.closure.overlay(self.root / ('missing-' + role), ['Zcash.B'])
                path.write_bytes(original)

    def test_retained_role_substitution(self):
        evidence = self.root / 'evidence'
        self.closure.retain(self.base, evidence, self.closure.order, self.closure.inventory)
        self.closure.verify_retained(evidence, self.closure.order, compiler='a' * 64)
        with self.assertRaises(ValueError):
            self.closure.verify_retained(evidence, self.closure.order, compiler='b' * 64)
        with self.assertRaises(ValueError):
            self.closure.verify_retained(evidence, self.closure.order, sysroot='d' * 64)
        path = module_files(evidence / 'Zcash/A.olean')['.olean.private']
        path.write_bytes(module_files(evidence / 'Zcash/B.olean')['.olean.private'].read_bytes())
        with self.assertRaises(ValueError):
            self.closure.verify_retained(evidence, self.closure.order)

    def test_missing_retained_companion(self):
        evidence = self.root / 'evidence'
        self.closure.retain(self.base, evidence, self.closure.order, self.closure.inventory)
        module_files(evidence / 'Zcash/A.olean')['.ir.sig'].unlink()
        with self.assertRaises(ValueError):
            self.closure.verify_retained(evidence, self.closure.order)

    def test_stale_invalidated_and_live_substitution(self):
        overlay = self.root / 'overlay'
        _, expected = self.closure.overlay(overlay, ['Zcash.B'])
        stale = module_files(overlay / 'Zcash/B.olean')['.olean.private']
        stale.write_bytes(b'baseline private body')
        with self.assertRaises(ValueError):
            self.closure.check(overlay, expected)
        stale.unlink()
        live = module_files(overlay / 'Zcash/A.olean')['.ir']
        live.write_bytes(b'foreign runtime')
        with self.assertRaises(ValueError):
            self.closure.check(overlay, expected)


if __name__ == '__main__':
    unittest.main()
