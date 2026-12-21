"""Benign changes to the owned adapter must not qualify as the approved build."""
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import modern_build
import modern_cargo as cargo
from observations import source_closure


class BuildInputs(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = root = Path(temp.name).resolve() / 'repo'
        (root / 'vendor/zebra').mkdir(parents=True)
        (root / cargo.CRATE).mkdir(parents=True)
        (root / '.cargo').mkdir()
        for name in ['Cargo.toml', 'Cargo.lock', 'toolchains.lock.toml', 'rust-toolchain.toml', '.cargo/config.toml',
                     cargo.CRATE / 'Cargo.toml', cargo.CRATE / 'Cargo.lock']:
            shutil.copyfile(ROOT / name, root / name)
        self.work = cargo.prepare(root)

    def test_discovery_sites(self):
        root, home = self.root, self.work / 'cargo'
        before = source_closure(root)
        self.assertEqual(cargo.configuration(root, home), cargo.CONFIG)
        for directory in [root, root / 'crates', root / cargo.CRATE, root.parent, home]:
            for name in ['config', 'config.toml']:
                path = (directory if directory == home else directory / '.cargo') / name
                path.parent.mkdir(exist_ok=True)
                original = path.read_bytes() if path.exists() else None
                with self.subTest(path=path):
                    path.write_text('[build]\njobs = 1\n' if name == 'config' else '[build]\nrustc-wrapper = "benign"\n')
                    if directory == root:
                        self.assertNotEqual(before, source_closure(root))
                    with self.assertRaisesRegex(ValueError, 'Cargo configuration'):
                        cargo.configuration(root, home)
                    if original is None:
                        path.unlink()
                    else:
                        path.write_bytes(original)

    def test_isolated_environment(self):
        compiler = Path('/toolchain/bin/rustc')
        ambient = {key: 'unreviewed' for key in ('RUSTC_WRAPPER', 'RUSTC_WORKSPACE_WRAPPER', 'CARGO_HOME',
                   'CARGO_PROFILE_DEV_DEBUG', 'CARGO_BUILD_TARGET', 'CARGO_TARGET_DIR', 'RUSTFLAGS',
                   'CARGO_ENCODED_RUSTFLAGS', 'CC', 'PATH', 'SDKROOT')}
        with patch.dict(os.environ, ambient):
            env = cargo.environment(self.work, compiler)
        self.assertNotIn('unreviewed', json.dumps(env))
        self.assertEqual(env['RUSTC_WRAPPER'], '')
        self.assertEqual(env['RUSTC_WORKSPACE_WRAPPER'], '')
        self.assertEqual(Path(env['CARGO_TARGET_DIR']), self.work / 'target')
        with self.assertRaisesRegex(ValueError, 'dependency features'):
            cargo.select(self.root, modern_build.PIN, {'modern-oracle@0.1.0': {'features': ['extra']}})
        manifest = self.root / cargo.CRATE / 'Cargo.toml'
        manifest.write_text(manifest.read_text().replace('debug = 0', 'debug = 1'))
        with self.assertRaisesRegex(ValueError, 'manifest'):
            modern_build.sources(self.root)

    def test_compilation_origin(self):
        target = self.work / 'target'
        cached = target / 'debug/modern-oracle'
        cached.parent.mkdir()
        cached.write_text('preexisting')
        with self.assertRaises(FileExistsError):
            cargo.prepare(self.root)
        crate = self.root / cargo.CRATE
        decision = dict(cwd=str(crate), environment={'CARGO_TARGET_DIR': str(target)})
        event = dict(reason='compiler-artifact', fresh=False, profile=cargo.PROFILE, features=[],
                     target=dict(kind=['bin'], name='modern-oracle'), manifest_path=str(crate / 'Cargo.toml'),
                     executable=str(cached))
        for change in [dict(fresh=True), dict(profile=dict(cargo.PROFILE, opt_level='3')),
                       dict(features=['extra']), dict(executable=str(target / 'foreign/debug/modern-oracle'))]:
            with self.subTest(change=change):
                (self.root / 'build.jsonl').write_text(json.dumps(event | change) + '\n' +
                    json.dumps(dict(reason='build-finished', success=True)) + '\n')
                with self.assertRaisesRegex(ValueError, 'cached artifact|adapter target'):
                    cargo.events(self.root, decision)


if __name__ == '__main__':
    unittest.main()
