import copy
import importlib.util
import pathlib
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('sha_vectors', ROOT / 'tools/concrete_sha_vectors.py')
sha = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sha)


class EvidenceControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ref = sha.load_reference(sha.REFERENCE.read_bytes(), sha.NIST.read_bytes())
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
                         'architecture': 'test', 'lean_version': 'test'})}
            for name, data in files.items():
                (folder / name).write_bytes(data)
            (folder / 'manifest.json').write_bytes(sha.canonical({k: sha.digest(v) for k,v in files.items()}))
            sha.verify(folder)
            (folder / 'nist.rsp').write_bytes(b'substituted')
            with self.assertRaises(ValueError):
                sha.verify(folder)


if __name__ == '__main__':
    unittest.main()
