"""Challenge the real consumer on a private copy of a fresh legacy.json run."""
from contextlib import contextmanager
import copy
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import script_sigops_legacy as legacy
from observations import identity


class LegacyEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.evidence = json.loads(EVIDENCE.read_bytes())
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.directory = Path(temp.name).resolve() / 'legacy'
        original = cls.evidence['directory']
        shutil.copytree(original, cls.directory)

        def relocate(data):
            return data.replace(original.encode(), str(cls.directory).encode())

        cls.saved = json.loads(relocate(EVIDENCE.read_bytes()))
        for seal in cls.saved['artifacts']:
            path = Path(seal['path'])
            if path.name.endswith('.command.json'):
                launch = json.loads(relocate(path.read_bytes()))
                if not cls.saved['host'] and launch['role'].endswith('-identity'):
                    # Local sha256sum names the absolute build target on stdout.
                    stdout = Path(launch['stdout']['path'])
                    stdout.write_bytes(relocate(stdout.read_bytes()))
                    launch['stdout'] = identity(stdout)
                path.write_bytes(legacy.line(launch))
                seal.update(identity(path))
            elif path.name.endswith('-identity.stdout'):
                seal.update(identity(path))
        legacy.check_evidence(cls.saved)

    @contextmanager
    def fault(self, role, reason='command'):
        bad = copy.deepcopy(self.saved)
        path = self.directory / (role + '.command.json')
        original = path.read_bytes()
        launch = json.loads(original)
        try:
            yield launch
            path.write_bytes(legacy.line(launch))
            self.assertNotEqual(original, path.read_bytes())
            seal, = (r for r in bad['artifacts'] if r['path'] == str(path))
            seal.update(identity(path))
            with self.assertRaisesRegex(ValueError, role + ' launch.*' + reason) as caught:
                legacy.check_evidence(bad)
            print(self.id(), caught.exception)
        finally:
            path.write_bytes(original)

    def test_native_no_work(self):
        with self.fault('native-execute') as launch:
            launch['command'] = ['/bin/true']

    def test_mutant_no_work(self):
        with self.fault('mutant-execute') as launch:
            launch['command'] = ['/bin/true']

    def test_decoder_no_work(self):
        with self.fault('receipt-wire') as launch:
            launch['command'] = ['/bin/true']

    def test_build_no_work(self):
        with self.fault('native-build') as launch:
            launch['command'] = ['/bin/true']

    def test_driver_swaps(self):
        for role, other in (('native', 'mutant'), ('mutant', 'native'), ('unguarded', 'native')):
            with self.subTest(role=role), self.fault(role + '-execute') as launch:
                launch['command'][-1] = launch['command'][-1].replace(role + '-driver', other + '-driver')

    def test_decoder_target(self):
        for index, value in ((0, self.saved['probe']['path'] + '.other'), (1, '--legacy-role')):
            with self.subTest(index=index), self.fault('receipt-wire') as launch:
                launch['command'][index] = value

    def test_build_targets(self):
        for old, new in (('script_sigops_legacy.cpp', 'other.cpp'), ('native-driver', 'mutant-driver'),
                         ('stage/native/', 'stage/unguarded/')):
            with self.subTest(old=old), self.fault('native-build') as launch:
                launch['command'][-1] = launch['command'][-1].replace(old, new)

    def test_input_binding(self):
        for role in ('native-execute', 'mutant-execute', 'unguarded-execute', 'receipt-wire'):
            with self.subTest(role=role), self.fault(role, 'stdin') as launch:
                launch['stdin'] = identity(self.directory / ('requests.jsonl' if role == 'receipt-wire'
                                                              else 'receipt-wire.jsonl'))
            with self.subTest(role=role), self.fault(role, 'stdin') as launch:
                del launch['stdin']

    def test_launch_contract(self):
        for key, value in (('exitCode', False), ('exitCode', 1), ('schema', True), ('cwd', '/'),
                           ('role', 'mutant-execute'), ('stdout', identity(self.directory / 'mutant-execute.stdout')),
                           ('stderr', identity(self.directory / 'mutant-execute.stderr'))):
            with self.subTest(key=key), self.fault('native-execute', key) as launch:
                launch[key] = value
        with self.assertRaisesRegex(ValueError, 'legacy schema'):
            legacy.check_evidence(dict(self.saved, schema=True))

    def test_launch_inventory(self):
        seals = self.saved['artifacts']
        selected, = (r for r in seals if r['path'].endswith('/receipt-wire.command.json'))
        for changed in (seals + [selected], [r for r in seals if r != selected]):
            with self.assertRaisesRegex(ValueError, 'legacy.artifacts'):
                legacy.check_evidence(dict(self.saved, artifacts=changed))
        extra = self.directory / 'other.command.json'
        try:
            shutil.copyfile(selected['path'], extra)
            with self.assertRaisesRegex(ValueError, 'legacy launch inventory'):
                legacy.check_evidence(dict(self.saved, artifacts=seals + [identity(extra)]))
        finally:
            extra.unlink()

    def test_build_output_binding(self):
        with self.fault('native-execute', 'executable') as launch:
            launch['executable'] = identity(self.directory / 'mutant-driver')
        with self.fault('native-identity') as launch:
            launch['command'][-1] = launch['command'][-1].replace('native-driver', 'mutant-driver')
        if self.saved['host']:
            with self.fault('native-download') as launch:
                launch['command'][-2] = launch['command'][-2].replace('native-driver', 'mutant-driver')

    def test_sdk_configuration(self):
        with self.assertRaisesRegex(ValueError, 'sdk-identities launch.command'):
            legacy.check_evidence(dict(self.saved, sdk=self.saved['sdk'] + '-other'))
        with self.assertRaisesRegex(ValueError, 'legacy.workspace'):
            legacy.check_evidence(dict(self.saved, workspace='/tmp/other'))

    def test_unchanged(self):
        legacy.check_evidence(self.evidence)

    def test_receipt_mutations(self):
        for mutate in (
            lambda e: e['native'][0].update(sigops=0),
            lambda e: e['native'][0].update(ok=False, code='script'),
            lambda e: e['native'][1]['job']['previousOutputs'].reverse(),
            lambda e: e['mutant'][0].update(sigops=1),
            lambda e: e['unguarded'][2].update(sigops=0),
            lambda e: e['unguarded'][2].update(ok=False, code='script'),
            lambda e: e['readback'][0]['receipts'][0].update(sigops=0),
            lambda e: e['native'].pop(),
        ):
            with self.subTest(mutation=mutate):
                bad = copy.deepcopy(self.evidence)
                mutate(bad)
                with self.assertRaises((ValueError, KeyError, IndexError)):
                    legacy.check_evidence(bad)


if __name__ == '__main__':
    EVIDENCE = Path(sys.argv.pop(1))
    unittest.main()
