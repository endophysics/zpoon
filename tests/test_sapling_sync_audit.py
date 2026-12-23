"""Exercise the normal audit issuer and detached reader with a small real Lake build."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import review_transport as transport
import sapling_sync_audit as audit
import sapling_sync_review as review
from v7_digest_json import encoded, load


class AuditControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.base = Path(temp.name).resolve()
        source = cls.base / 'source'
        for name in ('lean/lakefile.toml', 'lean/lake-manifest.json', 'lean/lean-toolchain',
                     'toolchains.lock.toml', 'requirements/ethlib-pin.json', audit.PROFILE):
            (source / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, source / name)
        shutil.copytree(ROOT / 'lean/ethlib', source / 'lean/ethlib',
                        ignore=shutil.ignore_patterns('.lake', '._*', '.DS_Store'))
        (source / 'lean/Tests').mkdir()
        dep = source / 'lean/Tests/Base.lean'
        dep.write_text('module\npublic def answer : Nat := 42\n')
        (source / 'lean/Tests/Audit.lean').write_text(
            'module\nimport all Tests.Base\nimport all EthLib.Cryptography.Proofs.Hash.Blake2b.Digest\n'
            'meta import EthLib.Cryptography.Hash.Blake2b.Digest\n'
            '#guard answer > 0\n#guard (EthLib.Cryptography.Hash.Blake2b.blake2b256 ByteArray.empty)[0] == 14\n'
            '#eval IO.println "audited"\n')
        prefix = Path(subprocess.check_output(['lean', '--print-prefix'], cwd=source / 'lean', text=True).strip())
        tools = {name: transport.digest(prefix / 'bin' / name) for name in ('lean', 'lake')}
        tools.update(sysroot=audit.sysroot_digest(prefix),
                     version=subprocess.check_output([prefix / 'bin/lean', '--version'], text=True).strip())
        selected = dict(revision='a' * 40, sourceSha256=audit.canonical_hash(audit._inputs(source)),
                        contractDigest='b' * 64)

        def plan(root):
            return audit.Audit(root, selected, tools, {'Tests.Audit': b'audited\n'}, ('Tests.Audit',))

        cls.original = plan(source)
        cls.pin = review._seal_audit(source, cls.base, cls.original)
        cls.lib = cls.base / 'retained'
        transport.unpack(cls.base / review.MODULES, cls.lib, review.MANIFEST, cls.pin)
        cls.record = load(cls.lib / review.MANIFEST)
        cls.receipt = cls.record['build']
        cls.relocated = plan(shutil.copytree(source, cls.base / 'relocated'))
        dep.write_text('module\npublic def answer : Nat := 43\n')
        cls.changed = plan(source)
        # Same module names, guards and success message, different dependency.
        cls.other = cls.base / 'second'
        cls.changed.issue(source, cls.other)

    def test_source_built_archive_and_relocated_readback(self):
        review._check_audit(self.base, dict(auditManifestSha256=self.pin), self.relocated)
        files = self.relocated.check(self.lib, self.receipt, historical=False)
        modules = {'Tests/Base', 'Tests/Audit'} | {
            path.relative_to(ROOT / 'lean/ethlib').with_suffix('').as_posix()
            for path in (ROOT / 'lean/ethlib/EthLib').rglob('*.lean')}
        self.assertEqual(set(files), {f'{m}.{s}' for m in modules for s in
                                     ('olean', 'olean.private', 'olean.server', 'ir', 'ir.sig', 'trace')})
        self.assertIn('info: Tests/Audit.lean:', self.receipt['stdout'])
        self.assertFalse(Path(self.receipt['work']).exists())

    def test_missing_companions(self):
        lib = shutil.copytree(self.lib, self.base / 'partial')
        for module in ('Tests/Base', 'EthLib/Cryptography/Proofs/Hash/Blake2b/Digest'):
            for suffix in ('olean', 'olean.private', 'olean.server', 'ir', 'ir.sig', 'trace'):
                name = module + '.' + suffix
                with self.subTest(role=name):
                    (lib / name).unlink()
                    with self.assertRaisesRegex(ValueError, 'missing or indirect dependency'):
                        self.relocated.check(lib, self.receipt, historical=False)
                    shutil.copyfile(self.lib / name, lib / name)

    def test_wrong_source_toolchain_or_failed_build(self):
        with self.assertRaisesRegex(ValueError, 'different audit build inputs'):
            self.original.issue(self.base / 'source', self.base / 'wrong')
        with self.assertRaisesRegex(ValueError, 'different source, build or audit group'):
            self.changed.check(self.lib, self.receipt, historical=False)
        for field, value in (('exitCode', 1), ('exitCode', False), ('sourceSha256', '0' * 64),
                             ('contractDigest', '0' * 64), ('tools', dict(self.receipt['tools'], sysroot='0' * 64)),
                             ('launch', dict(self.receipt['launch'], argv=['lake', 'build']))):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'different source, build or audit group'):
                self.relocated.check(self.lib, self.receipt | {field: value}, historical=False)

    def test_other_build_group_with_resealed_inventory(self):
        directory = self.base / 'cross'
        directory.mkdir()
        files = {name: self.lib / name for name in self.record['files']}
        for name in files:
            if name.startswith('Tests/Base.') and not name.endswith('.trace'):
                files[name] = self.changed.artifact(self.other, name)
        changed = dict(self.record, files={k: audit.content(v) for k, v in files.items()})
        pin = transport.pack(directory / review.MODULES, files, review.MANIFEST, encoded(changed))
        self.assertNotEqual(pin, self.pin)
        with self.assertRaisesRegex(ValueError, 'different source, build or audit group'):
            review._check_audit(directory, dict(auditManifestSha256=pin), self.relocated)

    def test_foreign_audit_result_and_synthetic_trace(self):
        lib = shutil.copytree(self.lib, self.base / 'substitution')
        path = lib / 'Tests/Audit.trace'
        trace = load(path)
        path.write_bytes(encoded(dict(trace, synthetic=True)))
        with self.assertRaisesRegex(ValueError, 'unbound audit trace'):
            self.relocated.check(lib, self.receipt, historical=False)
        trace['log'][-1]['message'] = trace['log'][-1]['message'].replace('audited', 'foreign')
        path.write_bytes(encoded(trace))
        with self.assertRaisesRegex(ValueError, 'different audit result'):
            self.relocated.check(lib, self.receipt, historical=False)


if __name__ == '__main__':
    unittest.main()
