"""Controls for source-selected mutation artifact roles; no Lean build required."""
from hashlib import sha256
import json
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
        self.root = Path(self.temp.name).resolve()
        self.base = self.root / 'base'
        self.base.mkdir()
        self.closure = Closure.__new__(Closure)
        self.closure.directory = self.base
        self.closure.order = ['Zcash.A', 'Zcash.B']
        self.closure.graph = {'Zcash.A': [], 'Zcash.B': ['Zcash.A']}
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

    def test_unselected_live_sources_and_companions(self):
        self.closure.check(self.base, self.closure.inventory)
        for name in ('Foreign/Unused.olean', 'Zcash/Extra.lean', 'Zcash/A.ilean',
                     'Std.olean', 'Std.olean.private', 'Std.olean.server', 'Std.ir', 'Std.ir.sig',
                     'Lean/Meta.olean', 'Init/Prelude.olean', 'Std.lean'):
            with self.subTest(name=name):
                path = self.base / name
                path.parent.mkdir(exist_ok=True)
                path.write_bytes(b'not selected')
                with self.assertRaisesRegex(ValueError, 'unexpected module inventory member'):
                    self.closure.check(self.base, self.closure.inventory)
                path.unlink()
                if path.parent != self.base and path.parent.name != 'Zcash':
                    path.parent.rmdir()

    def test_changed_source_cannot_add_foreign_import(self):
        overlay = self.root / 'overlay'
        _, expected = self.closure.overlay(overlay, ['Zcash.B'])
        for dep in ('Foreign.Code', 'Zcash.Unselected'):
            with self.subTest(dep=dep):
                text = 'module\nmeta import ' + dep + '\n'
                (overlay / 'Zcash/B.lean').write_text(text)
                with self.assertRaisesRegex(ValueError, 'unapproved import root|unselected project import'):
                    self.closure.check(overlay, expected, {'Zcash.B': text})

    def test_indirect_and_multiple_live_roots(self):
        link = self.root / 'redirect'
        link.symlink_to(self.base)
        with self.assertRaisesRegex(ValueError, 'indirect'):
            self.closure.check(link, self.closure.inventory)
        with self.assertRaisesRegex(ValueError, 'multiple'):
            self.closure.overlay(self.root / 'first:second', [])
        link = self.base / 'Std'
        link.symlink_to(self.root / 'source')
        with self.assertRaisesRegex(ValueError, 'unexpected module inventory member'):
            self.closure.check(self.base, self.closure.inventory)
        link.unlink()
        source = self.base / 'Zcash/A.lean'
        source.unlink()
        source.hardlink_to(self.root / 'source/Zcash/A.lean')
        with self.assertRaisesRegex(ValueError, 'unexpected module inventory member'):
            self.closure.check(self.base, self.closure.inventory)

    def test_pristine_extra_rejected_before_copy(self):
        extra = self.base / 'Std.olean'
        extra.write_bytes(b'unselected')
        overlay = self.root / 'overlay'
        with self.assertRaisesRegex(ValueError, 'unexpected module inventory member'):
            self.closure.overlay(overlay, ['Zcash.B'])
        self.assertFalse(overlay.exists())
        self.assertTrue(extra.exists())

    def test_retention_rejects_live_extras_and_partial_selections(self):
        directory = self.root / 'evidence'
        extra = self.base / 'Std.ir'
        extra.write_bytes(b'unselected')
        with self.assertRaisesRegex(ValueError, 'unexpected module inventory member'):
            self.closure.retain(self.base, directory, self.closure.order, self.closure.inventory)
        self.assertFalse(directory.exists())
        extra.unlink()
        with self.assertRaisesRegex(ValueError, 'incomplete pristine'):
            self.closure.retain(self.base, directory, ['Zcash.A'], self.closure.inventory)
        self.closure.retain(self.base, directory, self.closure.order, self.closure.inventory)
        (directory / 'Std.ir').write_bytes(b'unselected')
        with self.assertRaisesRegex(ValueError, 'unexpected module inventory member'):
            self.closure.verify_retained(directory, self.closure.order)

    def test_compiled_terminal_requires_all_roles(self):
        overlay = self.root / 'compiled'
        modules = self.closure.order
        _, expected = self.closure.overlay(overlay, modules)
        changes = {'Zcash.A': 'module\npublic def a := 435\n'}
        (overlay / 'Zcash/A.lean').write_text(changes['Zcash.A'])
        evidence = self.root / 'retained'
        for module in modules:
            path = overlay / self.closure.relative(module)
            for role, output in module_files(path.with_suffix('.olean')).items():
                output.write_bytes((module + role).encode())
            self.closure.produced(overlay, expected, module)
        with self.assertRaisesRegex(ValueError, 'incomplete rebuilt'):
            self.closure.retain(overlay, evidence, modules[:-1], expected, changes)
        self.closure.retain(overlay, evidence, modules, expected, changes)
        self.closure.verify_retained(evidence, modules, changes)
        module_files(evidence / 'Zcash/B.olean')['.ir.sig'].unlink()
        with self.assertRaisesRegex(ValueError, 'missing'):
            self.closure.verify_retained(evidence, modules, changes)

    def test_rebuilt_selection_and_source_only_terminal(self):
        overlay = self.root / 'overlay'
        _, expected = self.closure.overlay(overlay, self.closure.order)
        changes = {'Zcash.A': 'module\npublic def a := 435\n'}
        (overlay / 'Zcash/A.lean').write_text(changes['Zcash.A'])
        roles = module_files(overlay / 'Zcash/A.olean')
        for role, path in roles.items():
            path.write_bytes(('rebuilt' + role).encode())
        roles['.ir.sig'].unlink()
        with self.assertRaisesRegex(ValueError, 'missing'):
            self.closure.produced(overlay, expected, 'Zcash.A')
        roles['.ir.sig'].write_bytes(b'rebuilt.ir.sig')
        self.closure.produced(overlay, expected, 'Zcash.A')
        self.closure.check(overlay, expected, changes)
        evidence = self.root / 'evidence'
        with self.assertRaisesRegex(ValueError, 'incomplete rebuilt'):
            self.closure.retain(overlay, evidence, [], expected, changes, 'Zcash.B')
        self.closure.retain(overlay, evidence, ['Zcash.A'], expected, changes, 'Zcash.B')
        self.closure.verify_retained(evidence, ['Zcash.A'], changes, source_only='Zcash.B')
        manifest = evidence / 'inventory.json'
        data = json.loads(manifest.read_bytes())
        data['live']['sourceOnly'] = 'Zcash.A'
        manifest.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError, 'role inventory mismatch'):
            self.closure.verify_retained(evidence, ['Zcash.A'], changes, source_only='Zcash.B')

    def test_retention_rechecks_unrebuilt_roles_and_sources(self):
        overlay = self.root / 'overlay'
        _, expected = self.closure.overlay(overlay, ['Zcash.B'])
        changes = {'Zcash.B': 'module\nimport Zcash.A\n'}
        (overlay / 'Zcash/B.lean').write_text(changes['Zcash.B'])
        self.closure.check(overlay, expected, changes)
        for name in ('Zcash/A.olean.private', 'Zcash/A.lean', 'Zcash/B.lean'):
            with self.subTest(name=name):
                path = overlay / name
                before = path.read_bytes()
                path.write_bytes(b'changed after execution')
                with self.assertRaisesRegex(ValueError, 'substitution'):
                    self.closure.retain(overlay, self.root / 'evidence', [], expected, changes, 'Zcash.B')
                path.write_bytes(before)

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
        for stale in module_files(overlay / 'Zcash/B.olean').values():
            with self.subTest(stale=stale):
                stale.write_bytes(b'baseline companion')
                with self.assertRaisesRegex(ValueError, 'unexpected module inventory member'):
                    self.closure.check(overlay, expected)
                stale.unlink()
        live = module_files(overlay / 'Zcash/A.olean')['.ir']
        live.write_bytes(b'foreign runtime')
        with self.assertRaises(ValueError):
            self.closure.check(overlay, expected)


if __name__ == '__main__':
    unittest.main()
