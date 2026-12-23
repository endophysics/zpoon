import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import types
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
from mutation_module_closure import Closure, _paths
from lean_artifacts import search_path
from lean_header import private_imports
from historical_mutation import lean_inventory
import seed_qualification
import sapling_tree_mutations
from v5_wire_mutations import mutation_closure, seed_overlay


class CrossPackageClosureControls(unittest.TestCase):
    @unittest.skipUnless((ROOT / 'lean/ethlib/source.json').is_file(), 'no selected EthLib package')
    def test_selected_package_private_body_and_companion_controls(self):
        from ethlib_dependency import verified_library, verify
        lean = ROOT / 'lean'
        module = 'EthLib.Cryptography.Proofs.Hash.Blake2b.Compression'
        terminal = 'Zcash.Primitives.Blake2b256.Compression.Proofs'
        library = verified_library(lean)
        self.assertEqual(search_path(lean, lean / '.lake/build/lib/lean').split(os.pathsep),
                         [str(lean / '.lake/build/lib/lean'), str(library)])
        self.assertIn('import all ' + module, private_imports(lean, [terminal]))
        bridge = Path('Zcash/Primitives/Blake2b256/Compression/Proofs.lean')
        self.assertEqual(mutation_closure(lean, {bridge}, {bridge}), {bridge})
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
            shutil.copytree(lean / 'ethlib', base / 'fake/ethlib', ignore=shutil.ignore_patterns('.lake'))
            path = base / 'fake/ethlib/EthLib/Cryptography/Proofs/Hash/Blake2b/Compression.lean'
            path.write_text(changes[module])
            with self.assertRaisesRegex(ValueError, 'sources differ'):
                verify(base / 'fake', manifest=False)
            path.write_text(source)
            lock = base / 'fake/ethlib/source.json'
            original_lock = lock.read_text()
            altered = json.loads(original_lock)
            altered['commit'] = '0' * 40 if altered['commit'] != '0' * 40 else '1' * 40
            lock.write_text(json.dumps(altered))
            with self.assertRaisesRegex(ValueError, 'wrong EthLib pin'):
                verify(base / 'fake', manifest=False)
            lock.write_text(original_lock)
            path.unlink()
            path.symlink_to(lean / 'ethlib/EthLib/Cryptography/Proofs/Hash/Blake2b/Compression.lean')
            with self.assertRaisesRegex(ValueError, 'indirect'):
                verify(base / 'fake', manifest=False)

    def test_source_mutation_rebuilds_reverse_closure_without_cached_companions(self):
        with tempfile.TemporaryDirectory() as temp:
            base = Path(temp).resolve()
            lean = base / 'checkout/lean'
            lean.mkdir(parents=True)
            shutil.copyfile(ROOT / 'lean/lean-toolchain', lean / 'lean-toolchain')
            shutil.copyfile(ROOT / 'toolchains.lock.toml', lean.parent / 'toolchains.lock.toml')
            (lean / 'lakefile.toml').write_text('name = "Fixture"\n')
            def put(name, text):
                path = lean / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
                return path
            dependency = put('ethlib/EthLib/Leaf.lean',
                             'module\nprivate def hidden : Nat := 7\npublic def value : Nat := hidden\n')
            put('ethlib/LICENSE', 'fixture license\n')
            put('Zcash/Use.lean', 'module\npublic import EthLib.Leaf\npublic def result : Nat := value\n')
            put('Tests/Probe.lean', 'module\nimport Zcash.Use\nmeta import Zcash.Use\nmeta import EthLib.Leaf\npublic def main : IO Unit := IO.println result\n')
            put('Tests/Other.lean', 'module\nimport Zcash.Use\npublic def other : Nat := result\n')
            pinned = hashlib.sha256(dependency.read_bytes()).hexdigest()
            def verify(package, *, manifest=True):
                path = package / 'ethlib/EthLib/Leaf.lean'
                if hashlib.sha256(path.read_bytes()).hexdigest() != pinned:
                    raise ValueError('wrong dependency pin')
                return {}
            def modules(package, *, manifest=True):
                verify(package, manifest=manifest)
                return {'EthLib.Leaf': package / 'ethlib/EthLib/Leaf.lean'}
            fixture = types.SimpleNamespace(verify=verify, modules=modules)
            with patch.dict(sys.modules, {'ethlib_dependency': fixture}):
                self.assertEqual(private_imports(lean, ['Tests.Probe']),
                                 ['import all EthLib.Leaf', 'import all Tests.Probe', 'import all Zcash.Use'])
                self.assertIn('ethlib/LICENSE', lean_inventory(lean))
                with self.assertRaisesRegex(ValueError, 'invalid Lean artifact roots'):
                    search_path(lean, Path('first' + os.pathsep + 'foreign'))
                self.assertEqual(mutation_closure(lean, {Path('Zcash/Use.lean')}, {Path('Tests/Probe.lean')}),
                                 {Path('Zcash/Use.lean'), Path('Tests/Probe.lean')})
                with self.assertRaisesRegex(ValueError, 'cross-package Closure'):
                    mutation_closure(lean, {Path('ethlib/EthLib/Leaf.lean')}, {Path('Tests/Probe.lean')})
                closure = Closure(lean.parent, ['Tests.Probe', 'Tests.Other'], base / 'pristine/lean')
                retained = Closure(base / 'pristine', ['Tests.Probe', 'Tests.Other'], None, manifest=False)
                self.assertEqual(retained.graph, closure.graph)
                fixture.verified_library = lambda package: closure.directory
                sapling = base / 'sapling-evidence'
                roles = {}
                for relative in _paths('EthLib.Leaf').values():
                    target = sapling / 'dependency' / relative
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(closure.directory / relative, target)
                    roles[relative.as_posix()] = sapling_tree_mutations._file(sapling, target)
                sapling_tree_mutations._check_dependency_artifacts(sapling, lean.parent, roles)
                omitted = roles.copy()
                del omitted['EthLib/Leaf.olean.private']
                with self.assertRaisesRegex(ValueError, 'missing dependency artifact roles'):
                    sapling_tree_mutations._check_dependency_artifacts(sapling, lean.parent, omitted)
                (sapling / 'dependency/EthLib/Leaf.ir').unlink()
                with self.assertRaisesRegex(ValueError, 'missing module inventory'):
                    sapling_tree_mutations._check_dependency_artifacts(sapling, lean.parent, roles)
                raw = base / 'raw-cache'
                (raw / 'EthLib').mkdir(parents=True)
                (raw / 'EthLib/Leaf.olean').write_bytes(b'artifact')
                seeded = base / 'seeded-cache'
                seeded.mkdir()
                seed_overlay(raw, seeded, set())
                self.assertEqual((seeded / 'EthLib/Leaf.olean').read_bytes(), b'artifact')
                build = lean / '.lake/build/lib/lean'
                for artifact in _paths('Zcash.Use').values():
                    target = build / artifact
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(closure.directory / artifact, target)
                with patch.object(seed_qualification, 'MODULES', (Path('Zcash/Use.olean'),)):
                    evidence = base / 'evidence'
                    roles = seed_qualification._modules(evidence, lean.parent)
                    self.assertIn('EthLib/Leaf.olean.private', roles)
                    self.assertEqual(seed_qualification._modules(evidence, selection_root=lean.parent), roles)
                    (evidence / 'modules/EthLib/Leaf.ir').unlink()
                    with self.assertRaises((ValueError, FileNotFoundError)):
                        seed_qualification._modules(evidence, selection_root=lean.parent)
                def run(directory, env):
                    return subprocess.check_output([str(closure.lean), '-R', str(directory), '--run',
                                                    str(directory / 'Tests/Probe.lean')],
                                                   cwd=lean, env=env, text=True).strip()
                self.assertEqual(run(closure.directory, closure.env), '7')
                changed = {'EthLib.Leaf': dependency.read_text().replace(':= 7', ':= 9')}
                affected = closure.affected(changed, ['Tests.Probe'])
                self.assertEqual(affected, ['EthLib.Leaf', 'Zcash.Use', 'Tests.Probe', 'Tests.Other'])
                overlay = base / 'mutant'
                with self.assertRaisesRegex(ValueError, 'incomplete reverse'):
                    closure.overlay(base / 'incomplete', ['EthLib.Leaf'])
                env, inventory = closure.overlay(overlay, affected)
                for module in affected:
                    for artifact in _paths(module).values():
                        self.assertFalse((overlay / artifact).exists())
                (overlay / 'EthLib/Leaf.lean').write_text(changed['EthLib.Leaf'])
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
                for path in _paths('EthLib.Leaf').values():
                    companion = overlay / path
                    saved = companion.read_bytes()
                    companion.unlink()
                    with self.subTest(role=path.suffix), self.assertRaisesRegex(ValueError, 'missing module inventory'):
                        closure.check(overlay, inventory, changed)
                    companion.write_bytes(saved)
                companion = overlay / _paths('EthLib.Leaf')['.olean.private']
                companion.write_bytes((closure.directory / _paths('EthLib.Leaf')['.olean.private']).read_bytes())
                with self.assertRaisesRegex(ValueError, 'substitution'):
                    closure.check(overlay, inventory, changed)
                with self.assertRaisesRegex(ValueError, 'unselected project import'):
                    closure.affected({'EthLib.Leaf': 'module\nimport EthLib.Foreign\n'}, ['Tests.Probe'])
                with self.assertRaisesRegex(ValueError, 'cyclic source imports'):
                    closure.affected({'EthLib.Leaf': 'module\nimport Zcash.Use\n'}, ['Tests.Probe'])
                dependency.write_text(dependency.read_text().replace(':= 7', ':= 8'))
                with self.assertRaisesRegex(ValueError, 'wrong dependency pin'):
                    Closure(lean.parent, ['Tests.Probe'], None)
                dependency.unlink()
                dependency.symlink_to(closure.directory / '__dependency__/ethlib/EthLib/Leaf.lean')
                with self.assertRaisesRegex(ValueError, 'indirect'):
                    Closure(lean.parent, ['Tests.Probe'], None)
                dependency.unlink()
                (lean / 'ethlib').rename(base / 'removed-package')
                (lean / 'lakefile.toml').write_text('name = "Fixture"\n[[require]]\nname = "EthLib"\n')
                with self.assertRaises(FileNotFoundError):
                    lean_inventory(lean)


if __name__ == '__main__':
    unittest.main()
