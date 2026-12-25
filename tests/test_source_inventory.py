import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import source_inventory as source
import review_transport as transport
import observations
import public_consumer
from lean_artifacts import expected_git_packages, guard_project_roots
from lean_owners import VENDOR_LOCK, locked_vendor_files
import module_audits


class SourceInventoryControls(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.base = Path(self.temp.name).resolve()
        self.root = self.base / 'checkout'
        self.root.mkdir()
        subprocess.run(['git', 'init', '-q', str(self.root)], check=True)
        self.put('lean/Zcash.lean', 'module\n')
        self.put('lean/Zcash/Foo.lean', 'module\n')
        mathlib = expected_git_packages()['mathlib']
        self.put('lean/lakefile.toml', 'name = "zcashLean"\n[[require]]\nname = "mathlib"\n'
                 f'git = "{mathlib["url"]}"\nrev = "{mathlib["rev"]}"\n')
        self.put('lean/lake-manifest.json', json.dumps(dict(
            version='1.3.0', name='zcashLean', lakeDir='.lake', packagesDir='.lake/packages',
            fixedToolchain=False, packages=list(expected_git_packages().values()))))
        self.put('lean/Zcash/._Foo.lean', 'metadata')
        self.put('script', '#!/bin/sh\n')
        (self.root / 'script').chmod(0o755)
        subprocess.run(['git', 'add', '-f', '.'], cwd=self.root, check=True)

    def put(self, name, data):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(data)
        return path

    def export(self):
        archive = self.base / 'source.tar.xz'
        inventory = self.base / 'trusted.json'
        source.export(self.root, archive, inventory)
        return archive, inventory

    def test_clean_export_relocates_and_preserves_membership_and_mode(self):
        archive, inventory = self.export()
        with tarfile.open(archive, 'r:xz') as tar:
            self.assertNotIn('lean/Zcash/._Foo.lean', tar.getnames())
        destination = self.base / 'elsewhere' / 'source'
        destination.parent.mkdir()
        source.relocate(archive, destination, inventory)
        self.assertEqual(source.selected_modules(destination), (['Zcash', 'Zcash.Foo'], []))
        self.assertTrue((destination / 'script').stat().st_mode & 0o111)
        self.assertEqual(source.verify(destination, inventory)['schema'], source.SCHEMA)

    def test_unregistered_and_hidden_lean_are_rejected(self):
        extra = self.put('lean/Zcash/Extra.lean', 'module\n')
        with self.assertRaisesRegex(ValueError, 'unexpected'):
            source.selected_modules(self.root)
        subprocess.run(['git', 'add', 'lean/Zcash/Extra.lean'], cwd=self.root, check=True)
        self.assertIn('Zcash.Extra', source.selected_modules(self.root)[0])
        subprocess.run(['git', 'rm', '--cached', '-q', 'lean/Zcash/Extra.lean'], cwd=self.root, check=True)
        extra.unlink()
        self.put('lean/Zcash/.hidden/Extra.lean', 'module\n')
        with self.assertRaisesRegex(ValueError, 'hidden Lean source'):
            self.export()

    def test_symlink_sources_rejected(self):
        (self.root / 'lean/Zcash/link').symlink_to(self.root / 'lean/Zcash', target_is_directory=True)
        with self.assertRaisesRegex(ValueError, 'indirect source directory'):
            self.export()

    def test_selected_modules_rejects_foreign_lake_dependencies(self):
        manifest = self.root / 'lean/lake-manifest.json'
        selected = manifest.read_text()
        changed = json.loads(selected)
        changed['packages'].append({'name': 'foreign'})
        manifest.write_text(json.dumps(changed))
        with self.assertRaises(ValueError):
            source.selected_modules(self.root)
        manifest.write_text(selected)
        config = self.root / 'lean/lakefile.toml'
        config.write_text(config.read_text() + '[[require]]\nname = "foreign"\n')
        with self.assertRaises(ValueError):
            source.selected_modules(self.root)

    def test_external_gitlink_and_materialized_tracked_link(self):
        (self.root / 'alias').symlink_to('script')
        subprocess.run(['git', 'add', 'alias'], cwd=self.root, check=True)
        oid = '1234567890abcdef1234567890abcdef12345678'
        subprocess.run(['git', 'update-index', '--add', '--cacheinfo',
                        f'160000,{oid},vendor/zebra'], cwd=self.root, check=True)
        archive, inventory = self.export()
        data = json.loads(inventory.read_text())
        self.assertEqual(data['external'], {'vendor/zebra': oid})
        self.assertEqual(data['materialized_links'], {'alias': 'script'})
        destination = self.base / 'source'
        source.relocate(archive, destination, inventory)
        self.assertFalse((destination / 'alias').is_symlink())
        self.assertEqual((destination / 'alias').read_text(), '#!/bin/sh\n')
        self.assertFalse((destination / 'vendor/zebra').exists())

    def test_archive_rejects_symlink_and_unexpected_member(self):
        archive, inventory = self.export()
        for kind in ('link', 'extra'):
            bad = self.base / (kind + '.tar.xz')
            with tarfile.open(archive, 'r:xz') as original, tarfile.open(bad, 'w:xz') as output:
                for member in original:
                    with original.extractfile(member) as stream:
                        output.addfile(member, stream)
                member = tarfile.TarInfo('lean/Zcash/Injected.lean')
                if kind == 'link':
                    member.type = tarfile.SYMTYPE
                    member.linkname = 'Foo.lean'
                    output.addfile(member)
                else:
                    member.size = 1
                    output.addfile(member, io.BytesIO(b'x'))
            dest = self.base / kind
            with self.assertRaises(ValueError):
                source.relocate(bad, dest, inventory)
            self.assertFalse(dest.exists())

    def test_external_inventory_and_bytes_are_required(self):
        archive, inventory = self.export()
        altered = self.base / 'untrusted.json'
        data = json.loads(inventory.read_text())
        data['files']['lean/Zcash/Foo.lean']['sha256'] = '0' * 64
        altered.write_bytes(source.encoded(data))
        with self.assertRaisesRegex(ValueError, 'bad dependency'):
            source.relocate(archive, self.base / 'bad', altered)
        destination = self.base / 'good'
        source.relocate(archive, destination, inventory)
        (destination / 'lean/Zcash/Foo.lean').write_text('changed')
        with self.assertRaisesRegex(ValueError, 'source content mismatch'):
            source.verify(destination, inventory)

    def test_legacy_contract_and_explicit_inventory(self):
        port = 'lean/vendor/CompElliptic/Example.lean'
        main = 'lean/Zcash/Runtime/Historical/Pallas/Main.lean'
        for name in (port, main):
            self.put(name, 'module\n')
        config = self.root / 'lean/lakefile.toml'
        config.write_text(config.read_text() + '[[lean_exe]]\nname = "pallas_worker"\n'
                          'root = "Zcash.Runtime.Historical.Pallas.Main"\n')
        names = {'lean/Zcash.lean', 'lean/Zcash/Foo.lean', port, main}
        expected = (['Zcash', 'Zcash.Foo', 'CompElliptic.Example'], ['Zcash.Runtime.Historical.Pallas.Main'])
        self.assertEqual(source.selected_modules(self.root, source_names=names), expected)
        with self.assertRaisesRegex(ValueError, 'unexpected=.*CompElliptic'):
            source.selected_modules(self.root, source_names=names - {port})
        duplicate = self.put('lean/CompElliptic/Example.lean', 'module\n')
        with self.assertRaisesRegex(ValueError, 'shadows a reserved module: .*CompElliptic'):
            source.selected_modules(self.root, source_names=names)
        duplicate.unlink()
        duplicate.parent.rmdir()
        (self.root / '.git').rename(self.base / 'git-backup')
        self.put('requirements/current-contract.json', json.dumps({'import_graph': [
            {'module': name} for name in (*expected[0], *expected[1], 'Mathlib.Example')]}))
        self.assertEqual(source.selected_modules(self.root), expected)
        self.put('lean/Zcash/Extra.lean', 'module\n')
        with self.assertRaisesRegex(ValueError, 'unexpected'):
            source.selected_modules(self.root)

    def test_hash_locked_vendor_and_scoped_legacy_source(self):
        vendor = self.put('lean/vendor/Ironwood/Proof.lean', 'import Init\n')
        license_file = self.put('lean/vendor/Ironwood/COPYING', 'reviewed license\n')
        base = self.root / 'lean/vendor'
        self.put(VENDOR_LOCK.as_posix(), json.dumps({
            path.relative_to(base).as_posix(): transport.digest(path) for path in (vendor, license_file)
        }))
        self.put('lean/Zcash/Primitives/Ironwood.lean', 'import Ironwood.Proof\n')
        self.put('lean/Tests/IronwoodRecovery.lean',
                 'module\nimport Zcash.Foo\n' + module_audits.BEGIN + '\n' + module_audits.END + '\n')
        list(module_audits.expected(self.root))
        foreign = self.put('lean/Zcash/Primitives/Ironwood/Unreviewed.lean', 'import Init\n')
        with self.assertRaisesRegex(ValueError, 'unapproved legacy Lean source: .*Unreviewed'):
            list(module_audits.expected(self.root))
        foreign.unlink()
        license_file.write_text('substituted license\n')
        with self.assertRaisesRegex(ValueError, 'reviewed lock: Ironwood/COPYING'):
            locked_vendor_files(self.root)
        license_file.write_text('reviewed license\n')
        self.put('lean/vendor/Ironwood/Extra.lean', 'import Init\n')
        with self.assertRaisesRegex(ValueError, 'unexpected=.*Ironwood/Extra.lean'):
            locked_vendor_files(self.root)

    def test_competing_compiled_and_retired_lean_owners(self):
        from unittest.mock import patch
        package = self.root / 'lean'
        with patch.dict('os.environ', {'LEAN_PATH': str(self.base / 'ambient')}):
            other = self.base / 'ambient/Clean/Verify.olean'
            other.parent.mkdir(parents=True)
            other.touch()
            with self.assertRaisesRegex(ValueError, r'shadows a reserved module: .*ambient/Clean'):
                guard_project_roots(package)
            other.unlink()
            other.parent.rmdir()
            guard_project_roots(package)
        self.put('lean/.lake/build/lib/lean/ZpoonIronwood.olean', 'old build')
        with self.assertRaisesRegex(ValueError, 'shadows a reserved module: .*ZpoonIronwood'):
            guard_project_roots(package)

    def qualification_tree(self):
        for path in ('Cargo.toml', 'Cargo.lock', 'toolchains.lock.toml', 'rust-toolchain.toml',
                     '.cargo/config.toml', 'tests/controller.py',
                     'requirements/selected.json', 'examples/public/PublicClient.lean'):
            self.put(path, 'selected bytes')
        self.put('vendor/zebra/fixture.rs', 'fixture')
        subprocess.run(['git', 'add', '-f', '.'], cwd=self.root, check=True)

    def test_build_order_and_metadata_survive_export(self):
        self.qualification_tree()
        original = observations.source_closure(self.root)
        for name in ('examples/public/lake-manifest.json', 'examples/downstream/lake-manifest.json',
                     'examples/public/._PublicClient.lean', 'fixtures/.DS_Store', 'fixtures/._cache/x.json',
                     'lean/.lake/build/Example.lean', 'crates/test/target/debug/generated.rs'):
            self.put(name, 'incidental')
            self.assertEqual(observations.source_closure(self.root), original, name)
        archive, inventory = self.export()
        dest = self.base / 'detached'
        source.relocate(archive, dest, inventory)
        observations.check_source(dest, original, policy=observations.SOURCE_POLICY)
        self.assertFalse((dest / 'examples/public/lake-manifest.json').exists())

    def test_source_substitution_and_selected_inputs_invalidate(self):
        self.qualification_tree()
        self.put('lean/Zcash/Primitives/Blake2b256/Compression/LICENSE-CC0', 'selected license')
        self.put('lean/vendor/NOTICE', 'selected port provenance')
        self.put('lean/vendor/CompPoly/Example.lean', 'module\n')
        original = observations.source_closure(self.root)
        self.put('lean/.lake/build/lib/lean/Blake.lean', 'generated')
        observations.check_source(self.root, original, policy=observations.SOURCE_POLICY)
        for name in ('lean/Zcash/Foo.lean', 'tests/controller.py', 'requirements/selected.json',
                     'lean/lake-manifest.json', 'lean/Zcash/Primitives/Blake2b256/Compression/LICENSE-CC0',
                     'lean/vendor/NOTICE', 'lean/vendor/CompPoly/Example.lean', 'Cargo.lock', 'vendor/zebra/fixture.rs'):
            path = self.root / name
            saved = path.read_bytes()
            path.write_bytes(b'changed')
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, 'source closure mismatch'):
                observations.check_source(self.root, original, policy=observations.SOURCE_POLICY)
            path.write_bytes(saved)
        (self.root / 'tests/controller.py').rename(self.root / 'tests/substitute.py')
        with self.assertRaisesRegex(ValueError, 'source closure mismatch'):
            observations.check_source(self.root, original, policy=observations.SOURCE_POLICY)

    def test_untracked_semantic_files_cannot_disappear_in_export(self):
        self.qualification_tree()
        original = observations.source_closure(self.root)
        for name in ('crates/demo/src/added.rs', 'examples/public/Extra.lean',
                     'examples/elsewhere/lake-manifest.json', 'tools/review.py'):
            path = self.put(name, 'not registered')
            with self.subTest(name=name):
                self.assertNotEqual(observations.source_closure(self.root), original)
                with self.assertRaisesRegex(ValueError, 'unregistered qualification sources'):
                    self.export()
            path.unlink()

    def test_original_policy_is_explicit_and_never_a_fallback(self):
        self.qualification_tree()
        path = self.put('examples/downstream/lake-manifest.json', 'old generated input')
        # Compute the old commitment independently of the policy being challenged.
        rows = observations.source_inventory(self.root)
        legacy = observations.canonical_hash(sorted(rows + [
            ('examples/downstream/lake-manifest.json', observations.sha256(path)),
            ('lean/Zcash/._Foo.lean', observations.sha256(self.root / 'lean/Zcash/._Foo.lean')),
        ]))
        current = observations.source_closure(self.root)
        old = observations.LEGACY_SOURCE_POLICY
        observations.check_source(self.root, legacy, policy=old)
        with self.assertRaisesRegex(ValueError, 'unknown qualification source policy'):
            observations.check_source(self.root, current, policy='unknown')
        for expected, policy in ((legacy, observations.SOURCE_POLICY), (current, old), ('0' * 64, old)):
            with self.assertRaisesRegex(ValueError, 'source closure mismatch'):
                observations.check_source(self.root, expected, policy=policy)
        path.write_text('substitution')
        with self.assertRaisesRegex(ValueError, 'source closure mismatch'):
            observations.check_source(self.root, legacy, policy=old)
        observations.check_source(self.root, current, policy=observations.SOURCE_POLICY)

    def test_linux_and_standalone_sapling_require_distinct_source_policies(self):
        # Portable boundary control only: no observations or real vendor here.
        import integrity
        import linux_review
        import sapling_capsule as capsule

        self.qualification_tree()
        (self.root / 'lean/Zcash/._Foo.lean').unlink()
        contract = {'schema': integrity.CONTRACT_SCHEMA}
        contract['digest'] = integrity.digest(contract)
        self.put('requirements/current-contract.json', json.dumps(contract))
        vendor = (self.root / 'vendor/zebra').rename(self.base / 'external')
        folder = self.base / 'capsule'
        folder.mkdir()
        manifest = folder / capsule.MANIFEST
        old = observations.LEGACY_SOURCE_POLICY

        def seal(source):
            record = dict(schemaVersion=1, gate=capsule.GATE, sourceSha256=source,
                          contractSha256=contract['digest'], files={}, toolchains={},
                          requiredCases=sorted(capsule.sapling.CASE_IDS),
                          requiredFamilies=sorted(capsule.sapling.FAMILIES))
            manifest.write_text(json.dumps(record))
            return observations.sha256(manifest)

        def current(pin):
            capsule.verify(self.root, folder, pin, vendor=vendor)

        def original(pin):
            linux_review._sapling(self.root, folder, pin, vendor)

        rows = observations.source_inventory(self.root, vendor=vendor)
        legacy = observations.source_inventory(self.root, vendor=vendor, policy=old)
        self.assertEqual(rows, legacy)
        v1 = observations.canonical_hash(legacy)
        v2 = observations.source_digest(rows)
        self.assertNotEqual(v1, v2)
        for source, selected, wrong in ((v1, original, current), (v2, current, original)):
            pin = seal(source)
            with self.assertRaisesRegex(ValueError, 'cannot read strict JSON: .*stage-observation.json'):
                selected(pin)
            with self.assertRaisesRegex(ValueError, 'source closure mismatch'):
                wrong(pin)
        self.put('examples/downstream/lake-manifest.json', 'original selector')
        with self.assertRaisesRegex(ValueError, 'source closure mismatch'):
            original(seal(v1))
        with self.assertRaisesRegex(ValueError, 'cannot read strict JSON: .*stage-observation.json'):
            current(seal(v2))
        changed = observations.source_inventory(self.root, vendor=vendor, policy=old)
        with self.assertRaisesRegex(ValueError, 'cannot read strict JSON: .*stage-observation.json'):
            original(seal(observations.canonical_hash(changed)))
        for read in (original, current):
            with self.assertRaisesRegex(ValueError, 'source closure mismatch'):
                read(seal('0' * 64))

    def test_generated_manifest_cannot_select_another_package(self):
        self.qualification_tree()
        client, package = self.root / 'examples/public', self.root / 'lean'
        entry = dict(type='path', name='zcashLean', dir='../../lean', copy=False, inherited=False,
                     configFile='lakefile.toml', manifestFile='lake-manifest.json', scope='')
        inherited = list(expected_git_packages(inherited=True).values())
        foreign = dict(type='path', name='foreign', dir='../../foreign', copy=False,
                       inherited=True, configFile='lakefile.toml', manifestFile='lake-manifest.json')
        manifest = dict(version='1.3.0', name='zpoonPublicClient', fixedToolchain=False,
                        packages=[entry, *inherited], lakeDir='.lake', packagesDir='.lake/packages')
        path = self.put('examples/public/lake-manifest.json', json.dumps(manifest))
        self.assertEqual(public_consumer.local_dependency(client, package), observations.sha256(path))
        for key, value in (('dir', '..'), ('configFile', 'foreign.lean'), ('type', 'git')):
            path.write_text(json.dumps({**manifest, 'packages': [{**entry, key: value}, *inherited]}))
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, 'foreign client dependency'):
                public_consumer.local_dependency(client, package)
        path.write_text(json.dumps({**manifest, 'packages': [{**entry, 'name': 'another'}, *inherited]}))
        with self.assertRaisesRegex(ValueError, 'dependency names'):
            public_consumer.local_dependency(client, package)
        path.write_text(json.dumps({**manifest, 'packages': [entry, *inherited, foreign]}))
        with self.assertRaises(ValueError):
            public_consumer.local_dependency(client, package)
        path.write_text(json.dumps({**manifest, 'packages': [entry, *inherited, entry]}))
        with self.assertRaisesRegex(ValueError, 'dependency inventory'):
            public_consumer.local_dependency(client, package)
        wrong_revision = [{**git, 'rev': '0' * 40} if git['name'] == 'mathlib' else git for git in inherited]
        for packages in ([entry, *wrong_revision], [entry, *inherited[1:]]):
            path.write_text(json.dumps({**manifest, 'packages': packages}))
            with self.assertRaises(ValueError):
                public_consumer.local_dependency(client, package)
        path.write_text(json.dumps(manifest).replace('"dir":', '"dir": "foreign", "dir":'))
        with self.assertRaisesRegex(ValueError, 'duplicate JSON key'):
            public_consumer.local_dependency(client, package)

    def test_gzip_and_xz_transport(self):
        item = self.put('payload', 'hello')
        for suffix in ('.tar.gz', '.tar.xz'):
            archive = self.base / ('transport' + suffix)
            pin = transport.pack(archive, {'payload': item}, 'manifest', b'manifest')
            dest = self.base / ('unpacked' + suffix)
            transport.unpack(archive, dest, 'manifest', pin)
            self.assertEqual((dest / 'payload').read_text(), 'hello')


if __name__ == '__main__':
    unittest.main()
