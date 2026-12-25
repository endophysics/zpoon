import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
from mutation_module_closure import Closure, _paths
from lean_artifacts import expected_git_packages, search_path
from lean_header import private_imports
from historical_mutation import lean_inventory
import seed_qualification
from v5_wire_mutations import mutation_closure, seed_overlay


class ModuleClosureControls(unittest.TestCase):
    def test_root_modules_participate_in_reverse_closure(self):
        with tempfile.TemporaryDirectory() as temp:
            lean = Path(temp).resolve()
            leaf = Path('Zcash/Leaf.lean')
            (lean / 'Zcash').mkdir()
            (lean / leaf).write_text('module\npublic def value := 1\n')
            (lean / 'Zcash.lean').write_text('module\npublic import Zcash.Leaf\n')
            (lean / 'Tests.lean').write_text('module\nimport Zcash\n')
            self.assertEqual(mutation_closure(lean, {leaf}, {Path('Tests.lean')}),
                             {leaf, Path('Zcash.lean'), Path('Tests.lean')})
            (lean / 'TestsExtra.lean').write_text('module\nimport Zcash\n')
            with self.assertRaisesRegex(ValueError, 'unapproved project module path'):
                mutation_closure(lean, {leaf}, {Path('TestsExtra.lean')})

    def test_blake_private_body_and_companion_controls(self):
        lean = ROOT / 'lean'
        module = 'Zcash.Primitives.Blake2b.CompressionProofs'
        terminal = 'Zcash.Primitives.Blake2b.Proofs'
        build = lean / '.lake/build/lib/lean'
        roots = search_path(lean, build).split(os.pathsep)
        self.assertEqual(roots[0], str(build))
        self.assertCountEqual(roots[1:], [str(path) for name in expected_git_packages()
                                         if (path := lean / '.lake/packages' / name / '.lake/build/lib/lean').is_dir()])
        self.assertIn('import all ' + module, private_imports(lean, [terminal]))
        source_path = Path(module.replace('.', '/') + '.lean')
        terminal_path = Path(terminal.replace('.', '/') + '.lean')
        self.assertEqual(mutation_closure(lean, {source_path}, {terminal_path}), {source_path, terminal_path})
        with tempfile.TemporaryDirectory() as temp:
            base = Path(temp).resolve()
            closure = Closure(ROOT, [terminal], base / 'pristine/lean')
            source = (closure.directory / closure.relative(module)).read_text()
            old = '  (Vector.getElem_map _ _).symm\n'
            new = '  Eq.trans (Vector.getElem_map _ _).symm rfl\n'
            self.assertEqual(source.count(old), 1)
            changes = {module: source.replace(old, new)}
            affected = closure.affected(changes, [terminal])
            self.assertIn(module, affected)
            self.assertIn(terminal, affected)
            overlay = base / 'mutant'
            env, inventory = closure.overlay(overlay, affected)
            (overlay / closure.relative(module)).write_text(changes[module])
            rebuilt = [m for m in affected if m != terminal]
            for name in rebuilt:
                closure.check(overlay, inventory, changes)
                path = overlay / closure.relative(name)
                subprocess.run([str(closure.lean), '-R', str(overlay), '-o',
                                str(path.with_suffix('.olean')), str(path)],
                               cwd=lean, env=env, check=True, capture_output=True, timeout=180)
                closure.produced(overlay, inventory, name)
            closure.check(overlay, inventory, changes)
            self.assertNotEqual(inventory[module]['.olean.private'], closure.inventory[module]['.olean.private'])
            subprocess.run([str(closure.lean), '-R', str(overlay),
                            str(overlay / closure.relative(terminal))],
                           cwd=lean, env=env, check=True, capture_output=True, timeout=180)
            closure.check(overlay, inventory, changes)
            for relative in _paths(module).values():
                path = overlay / relative
                saved = path.read_bytes()
                path.unlink()
                with self.assertRaisesRegex(ValueError, 'missing module inventory'):
                    closure.check(overlay, inventory, changes)
                path.write_bytes(saved)
            private = overlay / _paths(module)['.olean.private']
            saved = private.read_bytes()
            private.write_bytes((closure.directory / _paths(module)['.olean.private']).read_bytes())
            with self.assertRaisesRegex(ValueError, 'substitution'):
                closure.check(overlay, inventory, changes)
            private.write_bytes(saved)
            closure.retain(overlay, base / 'retained', rebuilt, inventory, changes, terminal)
            closure.verify_retained(base / 'retained', rebuilt, changes, closure.compiler, closure.sysroot, terminal)

    def test_source_mutation_rebuilds_reverse_closure_without_cached_companions(self):
        with tempfile.TemporaryDirectory() as temp:
            base = Path(temp).resolve()
            lean = base / 'checkout/lean'
            lean.mkdir(parents=True)
            shutil.copyfile(ROOT / 'lean/lean-toolchain', lean / 'lean-toolchain')
            shutil.copyfile(ROOT / 'toolchains.lock.toml', lean.parent / 'toolchains.lock.toml')
            for name in ('lakefile.toml', 'lake-manifest.json'):
                shutil.copyfile(ROOT / 'lean' / name, lean / name)
            def put(name, text):
                path = lean / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
                return path
            leaf = put('Zcash/Leaf.lean',
                       'module\nprivate def hidden : Nat := 7\npublic def value : Nat := hidden\n')
            put('Zcash/Use.lean', 'module\npublic import Zcash.Leaf\npublic def result : Nat := value\n')
            put('Tests/Probe.lean', 'module\nimport Zcash.Use\nmeta import Zcash.Use\nmeta import Zcash.Leaf\npublic def main : IO Unit := IO.println result\n')
            put('Tests/Other.lean', 'module\nimport Zcash.Use\npublic def other : Nat := result\n')
            self.assertEqual(private_imports(lean, ['Tests.Probe']),
                             ['import all Tests.Probe', 'import all Zcash.Leaf', 'import all Zcash.Use'])
            self.assertIn('Zcash/Leaf.lean', lean_inventory(lean))
            with self.assertRaisesRegex(ValueError, 'invalid Lean artifact roots'):
                search_path(lean, Path('first' + os.pathsep + 'foreign'))
            self.assertEqual(mutation_closure(lean, {Path('Zcash/Leaf.lean')}, {Path('Tests/Probe.lean')}),
                             {Path('Zcash/Leaf.lean'), Path('Zcash/Use.lean'), Path('Tests/Probe.lean')})
            closure = Closure(lean.parent, ['Tests.Probe', 'Tests.Other'], base / 'pristine/lean')
            retained = Closure(base / 'pristine', ['Tests.Probe', 'Tests.Other'], None)
            self.assertEqual(retained.graph, closure.graph)
            raw = base / 'raw-cache'
            (raw / 'Zcash').mkdir(parents=True)
            (raw / 'Zcash/Leaf.olean').write_bytes(b'artifact')
            seeded = base / 'seeded-cache'
            seeded.mkdir()
            seed_overlay(raw, seeded, {Path('Zcash/Leaf.olean')})
            self.assertFalse((seeded / 'Zcash/Leaf.olean').exists())
            build = lean / '.lake/build/lib/lean'
            for artifact in _paths('Zcash.Use').values():
                target = build / artifact
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(closure.directory / artifact, target)
            with patch.object(seed_qualification, 'MODULES', (Path('Zcash/Use.olean'),)):
                evidence = base / 'evidence'
                roles = seed_qualification._modules(evidence, lean.parent)
                self.assertIn('Zcash/Use.olean.private', roles)
                self.assertEqual(seed_qualification._modules(evidence), roles)
                (evidence / 'modules/Zcash/Use.ir').unlink()
                with self.assertRaises((ValueError, FileNotFoundError)):
                    seed_qualification._modules(evidence)
            def run(directory, env):
                return subprocess.check_output([str(closure.lean), '-R', str(directory), '--run',
                                                str(directory / 'Tests/Probe.lean')],
                                               cwd=lean, env=env, text=True).strip()
            self.assertEqual(run(closure.directory, closure.env), '7')
            changed = {'Zcash.Leaf': leaf.read_text().replace(':= 7', ':= 9')}
            affected = closure.affected(changed, ['Tests.Probe'])
            self.assertEqual(affected, ['Zcash.Leaf', 'Zcash.Use', 'Tests.Probe', 'Tests.Other'])
            overlay = base / 'mutant'
            with self.assertRaisesRegex(ValueError, 'incomplete reverse'):
                closure.overlay(base / 'incomplete', ['Zcash.Leaf'])
            env, inventory = closure.overlay(overlay, affected)
            for module in affected:
                for artifact in _paths(module).values():
                    self.assertFalse((overlay / artifact).exists())
            (overlay / 'Zcash/Leaf.lean').write_text(changed['Zcash.Leaf'])
            for module in (name for name in affected if name != 'Tests.Probe'):
                closure.check(overlay, inventory, changed)
                source = overlay / closure.relative(module)
                subprocess.run([str(closure.lean), '-R', str(overlay), '-o',
                                str(source.with_suffix('.olean')), str(source)],
                               cwd=lean, env=env, check=True, capture_output=True)
                closure.produced(overlay, inventory, module)
            closure.check(overlay, inventory, changed)
            self.assertEqual(run(overlay, env), '9')
            self.assertEqual(run(closure.directory, closure.env), '7')
            for path in _paths('Zcash.Leaf').values():
                companion = overlay / path
                saved = companion.read_bytes()
                companion.unlink()
                with self.subTest(role=path.suffix), self.assertRaisesRegex(ValueError, 'missing module inventory'):
                    closure.check(overlay, inventory, changed)
                companion.write_bytes(saved)
            companion = overlay / _paths('Zcash.Leaf')['.olean.private']
            companion.write_bytes((closure.directory / _paths('Zcash.Leaf')['.olean.private']).read_bytes())
            with self.assertRaisesRegex(ValueError, 'substitution'):
                closure.check(overlay, inventory, changed)
            with self.assertRaisesRegex(ValueError, 'unselected project import'):
                closure.affected({'Zcash.Leaf': 'module\nimport Zcash.Foreign\n'}, ['Tests.Probe'])
            with self.assertRaisesRegex(ValueError, 'cyclic source imports'):
                closure.affected({'Zcash.Leaf': 'module\nimport Zcash.Use\n'}, ['Tests.Probe'])
            with self.assertRaisesRegex(ValueError, 'unapproved import root'):
                closure.affected({'Zcash.Leaf': 'module\nimport Foreign.Leaf\n'}, ['Tests.Probe'])
            with self.assertRaisesRegex(ValueError, 'unapproved project module'):
                Closure(lean.parent, ['Foreign.Leaf'], None)
            with self.assertRaisesRegex(ValueError, 'unapproved project module path'):
                mutation_closure(lean, {Path('../foreign.lean')}, {Path('Tests/Probe.lean')})
            leaf.unlink()
            leaf.symlink_to(closure.directory / 'Zcash/Leaf.lean')
            with self.assertRaisesRegex(ValueError, 'indirect'):
                Closure(lean.parent, ['Tests.Probe'], None)
            leaf.unlink()
            (lean / 'lakefile.toml').write_text('name = "Fixture"\n[[require]]\nname = "Foreign"\n')
            with self.assertRaises(ValueError):
                lean_inventory(lean)


if __name__ == '__main__':
    unittest.main()
