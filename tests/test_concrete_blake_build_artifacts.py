import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import concrete_blake_build as build
from lean_artifacts import module_files
from observations import canonical_hash


class ArtifactInventoryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.work = Path(self.temp.name)
        self.module = self.work / build.LIB / 'Example.olean'
        self.module.parent.mkdir(parents=True)
        self.group = module_files(self.module)
        for suffix, path in self.group.items():
            path.write_text(suffix)
        self.module.with_suffix('.trace').write_text(json.dumps({'outputs': {'m': True}, 'synthetic': False}))
        self.module.with_suffix('.ilean').write_text('editor')
        binary = self.work / build.BIN / 'actor'
        binary.parent.mkdir(parents=True)
        for suffix in ('', '.trace', '.rsp'):
            Path(str(binary) + suffix).write_text('actor' + suffix)
        self.patches = (patch.object(build, '_modules', return_value=['Example']),
                        patch.object(build, 'TESTS', ()), patch.object(build, 'ACTORS', {'actor': 'actor'}))
        for item in self.patches:
            item.start()
            self.addCleanup(item.stop)

    def inventory(self):
        return build._import_set(self.work)

    def test_role_coverage_and_no_raw_trace_in_group(self):
        self.assertEqual(set(self.group), {'.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig'})
        result = self.inventory()
        for suffix, role in (('.olean', 'compilation'), ('.olean.private', 'audit'),
                             ('.ir', 'interpreted'), ('.ir.sig', 'interpreted')):
            self.assertIn(self.group[suffix].relative_to(self.work).as_posix(), result[role])
        self.assertEqual(len(result['linked']), 3)
        self.assertEqual(len(result['editor']), 1)

    def test_missing_and_substituted_companions(self):
        baseline = self.inventory()
        for suffix in ('.olean.private', '.olean.server', '.ir', '.ir.sig'):
            path = self.group[suffix]
            original = path.read_text()
            path.unlink()
            with self.assertRaisesRegex(ValueError, 'missing or unsafe artifact'):
                self.inventory()
            path.write_text('foreign ' + original)
            self.assertNotEqual(baseline, self.inventory())
            path.write_text(original)

    def test_detached_receipt_binds_roles_source_and_toolchain(self):
        artifacts = self.inventory()
        record = {'schema': 'zpoon.concrete-blake.build.v2', 'sourceSha256': 'source',
                  'contractDigest': 'contract', 'toolchains': {'lean': 'pinned'}, 'artifacts': artifacts}
        deps = {'sourceSha256': 'source', 'contractDigest': 'contract', 'toolchains': {'lean': 'pinned'}}
        contract = {'digest': 'contract'}
        export = {'schema': 'zpoon.concrete-blake.integrity.v1',
                  'buildSha256': canonical_hash(record), 'importsSha256': canonical_hash(artifacts)}
        build._prerequisite(record, export, deps, contract)
        for changed, reason in ((dict(deps, sourceSha256='stale'), 'stale build source closure'),
                                (dict(deps, toolchains={'lean': 'foreign'}), 'different build toolchain')):
            with self.assertRaisesRegex(ValueError, reason):
                build._prerequisite(record, export, changed, contract)
        for role in ('audit', 'interpreted', 'linked'):
            altered = {key: dict(value) for key, value in artifacts.items()}
            key = next(iter(altered[role]))
            altered[role][key] = 'foreign'
            with self.assertRaisesRegex(ValueError, 'foreign audit imports'):
                build._prerequisite(record, dict(export, importsSha256=canonical_hash(altered)), deps, contract)

    def test_legacy_or_synthetic_build_cannot_replace_a_fresh_module(self):
        trace = self.module.with_suffix('.trace')
        for mode, synthetic in ((False, False), (True, True)):
            trace.write_text(json.dumps({'outputs': {'m': mode}, 'synthetic': synthetic}))
            with self.assertRaisesRegex(ValueError, 'not a fresh module build'):
                self.inventory()

    def test_export_environment_rejects_inherited_import_roots(self):
        programs = {'lean': {'path': '/toolchain/bin/lean'}}
        work = self.work / 'build'
        roots = build._dependency_roots(work)
        with patch.dict(os.environ, {'LEAN_PATH': '/unrelated/artifacts'}):
            env = build.environment(programs, self.work, imports=True, dependency_roots=roots.values())
            paths = [Path(path) for path in env['LEAN_PATH'].split(os.pathsep)]
            self.assertEqual(paths[0], work / build.LIB)
            self.assertIn(work / 'lean/.lake/packages/mathlib/.lake/build/lib/lean', paths[1:])
            self.assertTrue(all(path.is_relative_to(work / 'lean/.lake/packages') for path in paths[1:]))
            self.assertNotIn('LEAN_PATH', build.environment(programs, self.work, imports=False,
                                                            dependency_roots=roots.values()))

    def test_foreign_module(self):
        (self.module.parent / 'Foreign.ir').write_text('foreign')
        with self.assertRaisesRegex(ValueError, 'foreign or missing module artifact'):
            self.inventory()


if __name__ == '__main__':
    unittest.main()
