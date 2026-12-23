"""Deterministic detached-reader controls, independent of a native campaign."""
import hashlib
import io
import json
from pathlib import Path
import shutil
import sys
import tarfile
import tempfile
import types
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import script_vm_capsule as capsule
import script_vm_mutations as mutations
from historical_mutation import Edit
from lean_artifacts import module_files
from observations import identity
from v5_wire_mutations import seed_overlay


def encoded(value):
    return (json.dumps(value, sort_keys=True) + '\n').encode()


def seal(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


class ScriptMutationArtifacts(unittest.TestCase):
    def test_reverse_closure_and_companion_isolation(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            lean = root.resolve() / 'lean'
            (lean / 'Zcash').mkdir(parents=True)
            for name, text in {
                'Zcash/A.lean': 'module\npublic def value := 1\n',
                'Zcash/B.lean': 'module\npublic import Zcash.A\n',
                'Tests.lean': 'module\nimport Zcash.B\n',
            }.items():
                (lean / name).write_text(text)
            edit = Edit('Zcash/A.lean', 'def value ', '1', '2')
            paths = mutations._plan(lean, (edit,), 'Tests.lean')
            self.assertEqual(paths, [Path('Zcash/A.lean'), Path('Zcash/B.lean')])
            base, overlay = root / 'base', root / 'overlay'
            (base / 'Zcash').mkdir(parents=True)
            overlay.mkdir()
            for path in paths:
                for suffix, artifact in module_files((base / path).with_suffix('.olean')).items():
                    artifact.write_bytes(('old' + suffix).encode())
            seed_overlay(base, overlay, {p.with_suffix('.olean') for p in paths})
            self.assertFalse(any((overlay / 'Zcash').iterdir()))

    def test_caller_witness_rebuilds_indirect_runtime_imports(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            consumer = Path(mutations.caller_witness.WITNESS).relative_to('lean')
            owner = '.'.join(Path(mutations.CALLER).with_suffix('').parts)
            for path, imports in ((mutations.CALLER, ''), (mutations.CALLER_PROOF, 'import all ' + owner),
                                  ('Zcash/Runtime.lean', 'import ' + owner), (consumer, 'meta import Zcash.Runtime')):
                source = root / path
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_text('module\n' + imports + '\n')
            self.assertEqual(mutations._caller_plan(root)[0], [Path(mutations.CALLER), Path('Zcash/Runtime.lean')])

    def test_missing_and_stale_artifact_groups_are_refused(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / 'M.lean'
            source.write_text('module\n')
            olean = root / 'M.olean'
            group = module_files(olean)
            for suffix, path in group.items():
                path.write_bytes(suffix.encode())
            saved = mutations._group(source, olean, root / 'retained' / 'M')
            self.assertEqual(set(saved), set(group))
            group['.olean.private'].unlink()
            with self.assertRaisesRegex(ValueError, 'missing or stale'):
                mutations._group(source, olean, root / 'other' / 'M')
            group['.olean.private'].symlink_to(group['.olean'])
            with self.assertRaisesRegex(ValueError, 'missing or stale'):
                mutations._group(source, olean, root / 'other' / 'M')


    def test_selected_companion_substitution_refused_after_resealing(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            lean = root / 'lean'
            lean.mkdir()
            (lean / 'M.lean').write_text('module\n')
            overlay = root / 'overlay'
            overlay.mkdir()
            for suffix, path in module_files(overlay / 'M.olean').items():
                path.write_bytes(('mutant' + suffix).encode())
            case = root / 'case'
            case.mkdir()
            artifacts = mutations._group(lean / 'M.lean', overlay / 'M.olean', case / 'rebuilt' / 'M')
            selected = mutations._snapshots(lean, overlay, [Path('M.lean')], case, 'consumer')
            def verify(record, at):
                path = Path(record['path'])
                self.assertEqual(path, at)
                self.assertEqual(identity(path), record)
            args = (selected, [Path('M.lean')], case, 'consumer', [{'artifacts': artifacts}], lean, verify)
            mutations._check_selected(*args)
            for suffix in artifacts:
                with self.subTest(suffix=suffix):
                    path = Path(selected[0]['artifacts'][suffix]['path'])
                    original = path.read_bytes()
                    path.write_bytes(b'stale baseline artifact ' + suffix.encode())
                    selected[0]['artifacts'][suffix] = identity(path)
                    with self.assertRaisesRegex(ValueError, 'differs from rebuilt'):
                        mutations._check_selected(*args)
                    path.write_bytes(original)
                    selected[0]['artifacts'][suffix] = identity(path)


class CapsuleControls(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve() / 'issued'
        self.root.mkdir()
        self.original = Path(self.temp.name).resolve() / 'producer'
        self.output = self.original / 'run'
        self.vendor = Path(self.temp.name).resolve() / 'vendor'
        self.vendor.mkdir()
        self.pin = {'fileCount': 1, 'contentSha256': 'c' * 64}
        self.roles = {}
        contract = encoded({'digest': 'd' * 64})
        self.put('source/requirements/current-contract.json', contract)
        self.put('source/requirements/vendor-zebra.json', encoded(self.pin))
        self.put('output/raw.json', encoded({'positive': True, 'association': 'signature-0'}))
        self.put('objects/' + 'e' * 64, b'executable')
        # External object roles are content-addressed, including executable contents.
        info = self.roles.pop('objects/' + 'e' * 64)
        old = self.root / ('objects/' + 'e' * 64)
        external_role = 'objects/' + info['sha256']
        old.rename(self.root / external_role)
        self.roles[external_role] = info
        raw = {'path': str(self.output / 'raw.json'), **self.roles['output/raw.json']}
        binary = {'path': str(self.original / 'build' / 'probe'), **info}
        self.cases = [{'id': 'positive', 'executions': 1, 'evidence': raw},
                      {'id': 'mutation', 'executions': 1, 'evidence': raw}]
        rows = sorted([[r.removeprefix('source/'), i['sha256']] for r, i in self.roles.items()
                       if r.startswith('source/')] + [['vendor/zebra', self.pin['contentSha256']]])
        closure = capsule.source_digest(rows)
        self.put('output/dependencies.json', encoded({'sourceSha256': closure, 'contractDigest': 'd' * 64,
                                                       'files': [binary]}))
        self.receipt = {'schemaVersion': 1, 'gate': 'script-vm', 'status': 'passed', 'failure': None,
                        'families': {'positive': 1, 'mutation': 1}, 'executions': 2,
                        'cases': self.cases, 'artifacts': [raw, binary]}
        self.put('output/receipt.json', encoded(self.receipt))
        self.manifest = {'schema': capsule.SCHEMA, 'gate': 'script-vm', 'scope': capsule.SCOPE,
                         'evidenceClass': 'retained observations', 'sourceSha256': closure,
                         'sourceInventory': rows, 'externalVendor': self.pin, 'contractDigest': 'd' * 64,
                         'origin': {'source': str(self.original), 'output': str(self.output)},
                         'roles': self.roles, 'originalPaths': {raw['path']: 'output/raw.json',
                                                                binary['path']: external_role},
                         'receipt': 'output/receipt.json', 'dependencies': 'output/dependencies.json'}
        # A tiny deterministic gate fixture exercises the exact API boundary. The
        # production reader imports the separately maintained real gate instead.
        def gate(output, cases, families, resolve):
            if [r['id'] for r in cases] != ['positive', 'mutation'] or families != {'positive': 1, 'mutation': 1}:
                raise ValueError('missing frozen case or family')
            raw_path = resolve(cases[0]['evidence']['path'])
            if json.loads(raw_path.read_bytes()) != {'positive': True, 'association': 'signature-0'}:
                raise ValueError('wrong positive or association')
            if output not in (self.root / 'output', self.output):
                raise ValueError('wrong relocated output')
        fake = types.SimpleNamespace(check_evidence=gate)
        self.patches = [patch.dict(sys.modules, {'script_vm_qualification': fake}),
                        patch.object(capsule, 'trusted_reader'),
                        patch.object(capsule, 'vendor_pin', return_value=self.pin),
                        patch.object(capsule.integrity, 'read_contract', return_value={'digest': 'd' * 64})]
        for p in self.patches:
            p.start()
            self.addCleanup(p.stop)

    def put(self, role, data):
        path = self.root / role
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        self.roles[role] = seal(data)

    def check(self):
        data = encoded(self.manifest)
        (self.root / capsule.MANIFEST).write_bytes(data)
        return capsule.verify(self.root, seal(data)['sha256'], self.vendor)

    def reseal_receipt(self):
        self.put('output/receipt.json', encoded(self.receipt))

    def test_export_unpack_and_reconsume_without_original(self):
        for role in self.roles:
            if role.startswith('source/'):
                target = self.original / role.removeprefix('source/')
            elif role.startswith('output/'):
                target = self.output / role.removeprefix('output/')
            else:
                target = self.original / 'build/probe'
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.root / role, target)
        source_paths = {name.removeprefix('source/'): self.original / name.removeprefix('source/')
                        for name in self.roles if name.startswith('source/')}
        (self.original / 'build' / 'cargo-alias').hardlink_to(self.original / 'build' / 'probe')
        archive = self.root.parent / 'capsule.tar.gz'
        with (patch.object(capsule, 'inventory', return_value=(self.manifest['sourceInventory'], source_paths)),
              patch.object(capsule, 'source_closure', return_value=self.manifest['sourceSha256'])):
            digest = capsule.export(self.output, archive, root=self.original)
        extracted = self.root.parent / 'relocated'
        capsule.transport.unpack(archive, extracted, capsule.MANIFEST, digest)
        shutil.rmtree(self.original)
        # The independent fixture checker expects this location for verification.
        self.root = extracted
        result = capsule.verify(extracted, digest, self.vendor)
        self.assertEqual(result['families'], {'positive': 1, 'mutation': 1})
        self.assertFalse(self.original.exists())

    def test_detached_positive_and_identity(self):
        result = self.check()
        self.assertEqual(result['executions'], 2)
        self.assertEqual(result['evidenceClass'], 'retained observations')
        self.assertFalse(self.original.exists())

    def test_same_count_case_substitution_rejected(self):
        self.receipt['cases'][1]['id'] = 'positive'
        self.reseal_receipt()
        with self.assertRaisesRegex(ValueError, 'frozen case'):
            self.check()

    def test_same_count_family_substitution_rejected(self):
        self.receipt['families'] = {'positive': 1, 'other': 1}
        self.reseal_receipt()
        with self.assertRaisesRegex(ValueError, 'frozen case'):
            self.check()

    def test_missing_and_substituted_contents_rejected(self):
        path = self.root / 'output/raw.json'
        path.write_bytes(b'other')
        with self.assertRaisesRegex(ValueError, 'bad dependency'):
            self.check()
        path.unlink()
        with self.assertRaisesRegex(ValueError, 'capsule member mismatch'):
            self.check()

    def test_resealed_positive_association_rejected(self):
        data = encoded({'positive': True, 'association': 'signature-1'})
        self.put('output/raw.json', data)
        for item in [*self.receipt['artifacts'], *(c['evidence'] for c in self.receipt['cases'])]:
            if item['path'] == str(self.output / 'raw.json'):
                item.update(seal(data))
        self.reseal_receipt()
        with self.assertRaisesRegex(ValueError, 'wrong positive or association'):
            self.check()

    def test_original_path_never_falls_back(self):
        self.manifest['originalPaths'].pop(str(self.output / 'raw.json'))
        with self.assertRaisesRegex(ValueError, 'unmapped original path'):
            self.check()

    def test_omitted_source_inventory_rejected(self):
        self.manifest['sourceInventory'].pop(0)
        with self.assertRaisesRegex(ValueError, 'source inventory mismatch'):
            self.check()

    def test_changed_binary_and_contract_pair_rejected(self):
        self.manifest['contractDigest'] = 'f' * 64
        with self.assertRaisesRegex(ValueError, 'foreign source closure or contract'):
            self.check()
        self.manifest['contractDigest'] = 'd' * 64
        binary = self.receipt['artifacts'][1]
        binary['sha256'] = 'f' * 64
        self.reseal_receipt()
        with self.assertRaisesRegex(ValueError, 'foreign original identity'):
            self.check()

    def test_unsafe_archive_members_rejected(self):
        for names in (('../escape',), ('same', 'same'), ('Name', 'name')):
            with self.subTest(names=names):
                archive = self.root.parent / 'unsafe.tar.gz'
                archive.unlink(missing_ok=True)
                with tarfile.open(archive, 'w:gz') as package:
                    for name in names:
                        header = tarfile.TarInfo(name)
                        header.size = 1
                        package.addfile(header, io.BytesIO(b'x'))
                with self.assertRaises(ValueError):
                    capsule.transport.unpack(archive, self.root.parent / 'unpacked', capsule.MANIFEST, '0' * 64)
                self.assertFalse((self.root.parent / 'unpacked').exists())
                self.assertFalse((self.root.parent / 'escape').exists())


if __name__ == '__main__':
    unittest.main()
