import copy
import os
import pathlib
import subprocess
import sys
import tempfile
import tomllib
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import concrete_sha_qualification as gate
import concrete_sha_vectors as sha
from observations import identity


class EvidenceControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ref = sha.load_reference(sha.REFERENCE.read_bytes(), sha.NIST.read_bytes())
        pin = tomllib.loads((ROOT / 'toolchains.lock.toml').read_text())['lean']
        cls.release = pin['release'].removeprefix('v')
        cls.commit = pin['source_commit']
        cls.report = f'Lean (version {cls.release}, fixture-host, commit {cls.commit}, Release)'
        cls.result = {
            'rows': [{**r, 'model': r['hash']} for r in cls.ref['rows']],
            'batch': {k: True for k in ('positive', 'independent_digest', 'shuffled_rejected',
                      'wrong_occurrence_rejected', 'wrong_digest_checked_but_untruthful')},
            'lengths': [{'bits': n, 'bytes': (n % 2**64).to_bytes(8, 'big').hex()}
                        for n in [0, 8, 448, 0x0102030405060708, 2**64-8, 2**64, 2**64+8]],
        }

    def test_reference_and_controls(self):
        sha.validate(self.ref, self.result)

    def test_coupled_wrong_digest_is_not_accepted(self):
        result = copy.deepcopy(self.result)
        result['rows'][55]['hash'] = result['rows'][55]['model'] = '00' * 32
        with self.assertRaises(ValueError):
            sha.validate(self.ref, result)

    def test_wrong_double_and_length_are_not_accepted(self):
        result = copy.deepcopy(self.result)
        result['rows'][1]['double'] = result['rows'][1]['hash']
        with self.assertRaises(ValueError):
            sha.validate(self.ref, result)
        result = copy.deepcopy(self.result)
        result['lengths'][3]['bytes'] = bytes.fromhex(result['lengths'][3]['bytes'])[::-1].hex()
        with self.assertRaises(ValueError):
            sha.validate(self.ref, result)

    def test_untruthful_correct_echo_cannot_be_silently_accepted(self):
        result = copy.deepcopy(self.result)
        result['batch']['wrong_digest_checked_but_untruthful'] = False
        with self.assertRaises(ValueError):
            sha.validate(self.ref, result)

    def test_missing_and_substituted_evidence_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = pathlib.Path(tmp)
            with self.assertRaises(ValueError):
                sha.verify(folder)
            files = {'nist.rsp': sha.NIST.read_bytes(), 'reference.json': sha.REFERENCE.read_bytes(),
                     'input.json': sha.canonical([r['input'] for r in self.ref['rows']]),
                     'observation.json': sha.canonical(self.result),
                     'producer.json': sha.canonical({'binary_sha256': '0'*64, 'binary_path': 'test',
                         'command': ['test'], 'stderr': '', 'exit_code': 0, 'source_sha256': '1'*64,
                         'reader_sha256': sha.digest(pathlib.Path(sha.__file__).read_bytes()),
                         'architecture': 'test', 'lean_command': ['lake', 'env', 'lean', '--version'],
                         'lean_version': 'test'})}
            for name, data in files.items():
                (folder / name).write_bytes(data)
            (folder / 'manifest.json').write_bytes(sha.canonical({k: sha.digest(v) for k,v in files.items()}))
            sha.verify(folder)
            (folder / 'nist.rsp').write_bytes(b'substituted')
            with self.assertRaises(ValueError):
                sha.verify(folder)

    def run_fixture(self, report, *, shadow=False):
        """Real runner orchestration with reporting and output stubs, not Lean execution."""
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = pathlib.Path(tmp.name).resolve()
        path = root / 'path'
        path.mkdir()
        lake, probe, output = root / 'selected lake', root / 'probe', root / 'vectors'

        def program(file, body):
            file.write_text(f'#!{sys.executable}\nfrom pathlib import Path\nimport sys\n{body}\n')
            file.chmod(0o700)

        program(lake, f"assert Path.cwd() == Path({str(ROOT / 'lean')!r})\n"
                      "assert sys.argv[1:] == ['env', 'lean', '--version']\n"
                      f"print({report!r})")
        (root / 'observations').write_bytes(sha.canonical(self.result))
        program(probe, "sys.stdin.buffer.read()\nsys.stdout.buffer.write(Path(__file__).with_name('observations').read_bytes())")
        if shadow:
            program(path / 'lean', "Path(__file__).with_name('called').touch()\nprint('Lean (version 0.0.0, unrelated)')")
        subprocess.run([sys.executable, '-B', sha.__file__, 'run', '--probe', str(probe), '--output', str(output)],
                       cwd=root, env=dict(os.environ, PATH=str(path), ZPOON_LAKE=str(lake)), check=True)
        self.assertFalse((path / 'called').exists())
        producer = sha.json_strict((output / 'producer.json').read_bytes())
        self.assertEqual(producer['lean_version'], report)
        self.assertEqual(producer['lean_command'], [str(lake), 'env', 'lean', '--version'])
        binary = identity(probe)
        # Reconsumption must work after the recorded programs are gone.
        lake.unlink()
        probe.unlink()
        return output, [str(lake), *gate.BUILD], [str(lake), *gate.PRIVATE], binary

    def test_absolute_lake_without_global_lean(self):
        gate.verify_vectors(*self.run_fixture(self.report))

    def test_shadowed_lean_does_not_supply_report(self):
        gate.verify_vectors(*self.run_fixture(self.report, shadow=True))

    def test_wrong_selected_identity(self):
        for report in (self.report.replace(self.release, self.release + '0'),
                       self.report.replace(self.commit, '0' * 40)):
            with self.subTest(report=report):
                evidence = self.run_fixture(report)
                with self.assertRaisesRegex(ValueError, 'wrong Lean toolchain'):
                    gate.verify_vectors(*evidence)

    def test_resealed_compiler_mismatch(self):
        evidence = self.run_fixture(self.report)
        gate.verify_vectors(*evidence)
        producer = evidence[0] / 'producer.json'
        manifest = evidence[0] / 'manifest.json'
        original = sha.json_strict(producer.read_bytes())
        for field, altered, error in [('lean_version', self.report.replace(self.release, '0.0.0'), 'wrong Lean toolchain'),
                                      ('lean_command', ['lean', '--version'], 'inconsistent SHA Lake selection')]:
            with self.subTest(field=field):
                producer.write_bytes(sha.canonical({**original, field: altered}))
                hashes = sha.json_strict(manifest.read_bytes())
                hashes['producer.json'] = sha.digest(producer.read_bytes())
                manifest.write_bytes(sha.canonical(hashes))
                with self.assertRaisesRegex(ValueError, error):
                    gate.verify_vectors(*evidence)


if __name__ == '__main__':
    unittest.main()
