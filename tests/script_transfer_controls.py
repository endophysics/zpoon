"""Exercise the final extraction and its actual historical and fresh observations."""
from contextlib import contextmanager
from copy import deepcopy
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import script_transfer as transfer
import script_vm_capsule as capsule
import script_vm_mutations as mutations
from historical_v5_bytes import QualificationError
from review_transport import digest, load, pack, unpack
from review_roles import PREFIX
from script_delivery import CAPSULES, COMPONENTS, GENERATED, MANIFEST, SCRIPT, encoded


@contextmanager
def moved(path, target):
    path.rename(target)
    try:
        yield
    finally:
        target.rename(path)


class Transfer(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.temp = Path(temp.name).resolve()
        cls.root = cls.temp / 'received'
        descriptor = load(cls.descriptor)
        if digest(cls.descriptor) != cls.pin or transfer.content(cls.archive) != descriptor['archive']:
            raise ValueError('wrong outer selection')
        unpack(cls.archive, cls.root, transfer.MANIFEST, descriptor['manifestSha256'])
        cls.manifest = load(cls.root / transfer.MANIFEST)
        cls.distribution = load(cls.root / transfer.DESCRIPTOR)
        cls.payload = cls.distribution['delivery']['included']
        cls.selection = cls.payload[SCRIPT]['selection']
        cls.rows = load(cls.root / transfer.INVENTORY)
        cls.callers = cls.root / 'callers'
        cls.outer = cls.temp / 'outer'
        cls.script = cls.temp / 'script'
        cls.components = cls.temp / 'components'
        unpack(cls.root / transfer.ARCHIVE, cls.outer, MANIFEST, cls.distribution['manifestSha256'])
        unpack(cls.outer / SCRIPT, cls.script, capsule.MANIFEST, cls.payload[SCRIPT]['manifestSha256'])
        unpack(cls.outer / COMPONENTS, cls.components, CAPSULES[COMPONENTS][1],
               cls.payload[COMPONENTS]['manifestSha256'])

    def check_callers(self, directory):
        return mutations.check_callers(directory, self.root / 'source', self.script / 'output',
                                       self.manifest['sourceSha256'], changes=self.root / 'changes')

    def test_complete_layout(self):
        transfer.check_layout(self.root, self.manifest)
        self.assertEqual(transfer.check_source(self.root, self.rows, self.selection, self.vendor),
                         self.manifest['sourceSha256'])
        self.assertEqual(transfer.content(self.root / 'source' / GENERATED),
                         self.distribution['delivery']['generatedSource'][GENERATED])
        self.assertEqual(set(self.check_callers(self.callers)), {'baseline', *mutations.CALLERS})

    def test_filtered_receipts_and_copied_pass(self):
        # Even if the filter writes a new list of exactly what it kept.
        filtered = self.temp / 'filtered'
        filtered.mkdir()
        (filtered / 'relocated.json').write_bytes(encoded({
            'verified': self.distribution['delivery'], 'descriptorSha256': digest(self.root / transfer.DESCRIPTOR),
            'archive': self.distribution['archive'], 'manifestSha256': self.distribution['manifestSha256']}))
        for name, info in self.payload.items():
            for gate, receipt in info['gates'].items():
                path = filtered / gate / 'receipt.json'
                path.parent.mkdir()
                run = self.script / 'output' if name == SCRIPT else self.components / PREFIX[gate]
                shutil.copyfile(run / 'receipt.json', path)
                self.assertEqual(digest(path), receipt['receiptSha256'])
        with moved(self.root / 'source', filtered / 'source'):
            with self.assertRaisesRegex(ValueError, 'incomplete review transfer'):
                transfer.check_layout(filtered, {'files': transfer.archive_files(filtered)})
        for name in (transfer.ARCHIVE, transfer.DESCRIPTOR, 'callers/report.json'):
            with self.subTest(name=name), moved(self.root / name, self.temp / 'missing'):
                with self.assertRaisesRegex(ValueError, 'incomplete review transfer'):
                    transfer.check_layout(self.root, self.manifest)

    def test_misplaced_or_changed_source(self):
        path = self.root / 'source' / GENERATED
        misplaced = self.root / GENERATED
        misplaced.parent.mkdir(parents=True)
        with moved(path, misplaced):
            with self.assertRaisesRegex(ValueError, 'missing or indirect dependency'):
                transfer.check_source(self.root, self.rows, self.selection, self.vendor)
        path = self.root / 'source/lean/lean-toolchain'
        with moved(path, self.temp / 'missing'):
            try:
                path.write_text('other')
                with self.assertRaisesRegex(ValueError, 'extracted source differs'):
                    transfer.check_source(self.root, self.rows, self.selection, self.vendor)
            finally:
                path.unlink()

    def test_missing_capsules(self):
        for name in CAPSULES:
            with self.subTest(name=name), moved(self.outer / name, self.temp / 'missing'):
                filtered = self.temp / (name + '.filtered')
                files = {other: self.outer / other for other in CAPSULES if other != name}
                pack(filtered, files, MANIFEST, (self.outer / MANIFEST).read_bytes())
                record = {**self.distribution, 'archive': transfer.content(filtered)}
                with self.assertRaisesRegex(ValueError, 'incomplete capsule selection'):
                    with transfer.script_payload(filtered, record):
                        self.fail('accepted incomplete delivery')

    def test_missing_original_observation(self):
        for role in ('history/script-history.stdout.jsonl', 'history/fork-worker.stdin.raw',
                     *(f'mutations/{name}/mutant-proof.stdout' for name in mutations.CALLERS)):
            with self.subTest(role=role), moved(self.script / 'output' / role, self.temp / 'missing'):
                with self.assertRaisesRegex(ValueError, 'capsule member mismatch'):
                    capsule.verify(self.script, self.payload[SCRIPT]['manifestSha256'], self.vendor)

    def test_proof_logs_cannot_replace_observations(self):
        for name in mutations.CALLERS:
            with self.subTest(name=name), moved(self.callers / name / 'observe.stdout', self.temp / 'missing'):
                with self.assertRaisesRegex(ValueError, 'incomplete caller evidence'):
                    self.check_callers(self.callers)

    def test_resealed_caller_substitution(self):
        for name in mutations.CALLERS:
            for fault in ('baseline', 'other-caller', 'wrong-input', 'wrong-stage', 'lost-positive', 'classification', 'exit'):
                with self.subTest(name=name, fault=fault), tempfile.TemporaryDirectory(dir=self.temp) as temp:
                    copy = Path(temp) / 'callers'
                    shutil.copytree(self.callers, copy)
                    report = load(copy / 'report.json')
                    row = next(r for r in report['cases'] if r['id'] == name)
                    role = name + '/observe.stdout'
                    path = copy / role
                    observed = load(path)
                    target = row['classification']['caller']
                    if fault == 'baseline':
                        observed = load(copy / 'baseline/observe.stdout')
                    elif fault == 'other-caller':
                        other, = set(mutations.CALLERS) - {name}
                        observed = load(copy / other / 'observe.stdout')
                    elif fault == 'wrong-input':
                        observed['cases'][1]['checked'] = deepcopy(observed['cases'][0]['checked'])
                    elif fault == 'wrong-stage':
                        observed['cases'][1][target]['outcome'] = 'native_invalid'
                    elif fault == 'lost-positive':
                        observed['cases'].pop(0)
                    elif fault == 'classification':
                        row['classification']['execution'] = 'expected proof failure'
                    else:
                        row['commands'][-1]['exit'] = 1
                    path.write_text(json.dumps(observed))
                    report['files'][role].update(transfer.content(path))
                    row['commands'][-1]['stdout'] = report['files'][role]
                    (copy / 'report.json').write_bytes(encoded(report))
                    with self.assertRaisesRegex(QualificationError, 'behavior|classification|invocation'):
                        self.check_callers(copy)


if __name__ == '__main__':
    Transfer.archive, Transfer.descriptor, Transfer.vendor = [Path(sys.argv.pop(1)).resolve(strict=True) for _ in range(3)]
    Transfer.pin = sys.argv.pop(1)
    unittest.main()
