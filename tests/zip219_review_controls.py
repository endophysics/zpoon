"""Exercise the exported tar, not a development checkout with extra artifacts."""
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest

# Execute the extracted consumer with no compilers on PATH, no writes and no
# subprocesses. In particular, never follow recorded paths back to the issuer.
DRIVER = '''
import os, pathlib, runpy, sys
root = pathlib.Path.cwd()
issuer, reader, digest = sys.argv[1:]
def deny(event, args):
    if event in ('subprocess.Popen', 'os.system', 'os.posix_spawn', 'os.exec'):
        raise AssertionError('launched a process')
    if event == 'open':
        path, mode, flags = args
        if flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC):
            raise AssertionError('wrote during review')
        if isinstance(path, str) and path.startswith(issuer + '/'):
            raise AssertionError('read original checkout: ' + path)
sys.addaudithook(deny)
sys.argv = [reader, 'verify', '--issued-root', str(root), '--manifest-sha256', digest]
runpy.run_path(reader, run_name='__main__')
'''


def seal(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


class ArchiveReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.root = Path(temp.name) / 'extracted'
        cls.reader = Path(temp.name) / 'reviewer' / 'zip219_review.py'
        cls.reader.parent.mkdir()
        shutil.copyfile(Path(__file__).resolve().parents[1] / 'tools' / cls.reader.name, cls.reader)
        with tarfile.open(cls.archive) as source:
            source.extractall(cls.root, filter='data')
        cls.manifest = cls.root / 'zip219-review.json'
        cls.issuer = str(Path(json.loads((cls.root / 'evidence/zip219-evidence.json').read_bytes())
                              ['context']['contract']['path']).parents[1])

    def check(self, bad=None, digest=None):
        result = subprocess.run([sys.executable, '-I', '-B', '-c', DRIVER, self.issuer, str(self.reader),
                                 digest or self.digest], cwd=self.root, env={'PATH': ''}, text=True,
                                capture_output=True, timeout=30)
        if bad is None:
            self.assertEqual(result.returncode, 0, result.stderr)
            checked = json.loads(result.stdout)
            receipt = json.loads((self.root / 'evidence/receipt.json').read_bytes())
            self.assertEqual(checked['readerSha256'], seal(self.reader.read_bytes())['sha256'])
            self.assertEqual(checked['sourceSha256'], receipt['executionAccounting']['sourceSha256'])
            self.assertEqual(checked['families'], receipt['families'])
            self.assertEqual(checked['executions'], receipt['executions'])
            self.assertEqual(checked['boundMutations'], receipt['families']['zip219-mutations'])
        else:
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(bad, result.stderr)

    @contextmanager
    def resealed(self, reason, *, change_log=None, check_original=False):
        """Keep all container hashes consistent; only the semantic check may reject."""
        evidence = self.root / 'evidence'
        report_path, receipt_path = evidence / 'zip219-evidence.json', evidence / 'receipt.json'
        originals = {p: p.read_bytes() for p in (self.manifest, report_path, receipt_path)}
        manifest, report, receipt = (json.loads(data) for data in originals.values())
        yield report, receipt

        def update(path, data):
            name = 'evidence/' + path.name
            old = manifest['dependencies']['retained'][name]
            new = seal(data)
            for item in receipt['artifacts']:
                if Path(item['path']).name == path.name and item['sha256'] == old['sha256']:
                    item.update(new)
            if path == report_path:
                receipt['executionAccounting']['evidence'].update(new)
            else:
                for launch in [*receipt['cases'], *report['stages']]:
                    for stream in ('stdout', 'stderr'):
                        if stream in launch and Path(launch[stream]['path']).name == path.name:
                            launch[stream].update(new)
            manifest['dependencies']['retained'][name] = new
            path.write_bytes(data)

        try:
            if change_log:
                name, before, after = change_log
                path = evidence / name
                originals[path] = path.read_bytes()
                self.assertIn(before, originals[path])
                update(path, originals[path].replace(before, after, 1))
            update(report_path, json.dumps(report, sort_keys=True, separators=(',', ':')).encode() + b'\n')
            raw = json.dumps(receipt, sort_keys=True, indent=2).encode() + b'\n'
            receipt_path.write_bytes(raw)
            manifest['supplement']['evidence/receipt.json'] = seal(raw)
            raw = json.dumps(manifest, sort_keys=True, indent=2).encode() + b'\n'
            self.manifest.write_bytes(raw)
            if check_original:
                self.check('bad dependency: zip219-review.json')
            self.check(reason, seal(raw)['sha256'])
        finally:
            for path, data in originals.items():
                path.write_bytes(data)

    def test_independent_stage_inventory(self):
        for group in ('build', 'preservation'):
            for edit in ('omit-all', 'omit-one', 'duplicate', 'substitute', 'reorder'):
                with self.subTest(group=group, edit=edit):
                    reason = (f'{group}: wrong launch count' if edit in ('omit-all', 'omit-one', 'duplicate')
                              else f'{"zip219-build" if group == "build" else "historical-deposit"}: failed or foreign')
                    with self.resealed(reason) as (report, receipt):
                        stages = report['stages'] if group == 'build' else report['preservation']['commands']
                        start = receipt['cases'].index(stages[0])
                        size = len(stages)
                        if edit == 'omit-all':
                            stages.clear()
                        elif edit == 'omit-one':
                            stages.pop(1)
                        elif edit == 'duplicate':
                            stages.insert(0, stages[0])
                        elif edit == 'substitute':
                            stages[0] = stages[1]
                        else:
                            stages[:2] = stages[1::-1]
                        receipt['cases'][start:start + size] = stages

    def test_independent_invocations(self):
        for label, field, value in (
            ('zip219-reference', 'command', ['/bin/true']),
            ('zip219-build', 'command', ['/bin/true']),
            ('zip219-downstream', 'cwd', '/unrelated'),
            ('zip219-contract', 'command', ['python', '-B', 'tools/zpoon.py', 'check']),
            ('zip219-native-build', 'timeoutSeconds', 60),
            ('zip219-reference', 'cwd', '/unrelated'),
            ('zip219-reference', 'timedOut', None),
            ('zip219-reference', 'timeoutSeconds', 61),
            ('zip219-reference', 'stdin', None),
            ('zip219-build', 'stdout', None),
            ('zip219-reference', 'stderr', None),
            ('historical-deposit', 'stdin', None),
            ('preservation-domain', 'stdout', None),
            ('preservation-bypass', 'command', ['lean']),
            ('preservation-mutant-build', 'timedOut', True),
            ('preservation-native', 'command', ['/bin/true']),
            ('preservation-native', 'timeoutSeconds', 120),
            ('preservation-raw', 'exitCode', False),
            ('zip219_runner_controls', 'command', ['/bin/true']),
            ('zip219_reference_controls', 'stderr', None),
            ('zip219_reference_controls', 'script', {}),
            ('zip219_runner_controls', 'passedCases', ['test_unrelated']),
            ('zip219_reference_controls', 'testsRun', 6),
            ('zip219_runner_controls', 'executions', 0),
            ('zip219_reference_controls', 'timedOut', False),
        ):
            with self.subTest(label=label, field=field):
                with self.resealed(f'{label}: failed or foreign invocation') as (report, receipt):
                    records = [*report['stages'], report['dispatch'], *report['preservation']['commands'],
                               *receipt['cases']]
                    for stage in records:
                        if stage['label'] == label:
                            if value is None:
                                del stage[field]
                            else:
                                stage[field] = value
                            if label in ('zip219-reference', 'zip219-build') and field == 'command':
                                stage['cwd'] = '/unrelated'

    def test_contract_and_control_transcripts(self):
        for log, before, after, reason in (
            ('zip219-contract.stdout.log', b'(external expectation checked)', b'(not checked)', 'missing contract success'),
            ('zip219_runner_controls.stderr.log', b'Ran 7 tests', b'Ran 6 tests', 'inconsistent control transcript'),
            ('zip219_reference_controls.stderr.log', b'test_late_rejection', b'test_unrelated', 'inconsistent control transcript'),
            ('zip219_reference_controls.stderr.log', b'\nOK\n', b'\nFAILED\n', 'inconsistent control transcript'),
        ):
            with self.subTest(log=log, change=before), self.resealed(reason, change_log=(log, before, after)):
                pass

    def test_receipt_sequence_and_mutation_control(self):
        with self.resealed('substituted receipt invocation') as (_, receipt):
            receipt['cases'][0:2] = receipt['cases'][1::-1]
        with self.resealed('zip219-sign-reversed: failed or foreign compilation') as (report, receipt):
            row = next(r for r in report['challenges'] if r['fault'] == 'sign-reversed')
            invocation = row['execution']['invocation']
            receipt['cases'][receipt['cases'].index(invocation)]['exitCode'] = 1
            invocation['exitCode'] = 1

    def test_schema_and_totals(self):
        for version in (True, 1.0, 2):
            with self.subTest(version=version), self.resealed('unsupported qualification receipt schema') as (_, r):
                r['schemaVersion'] = version
        for total in (0, -1, True, 1.5, '159', 158, 159.0):
            with self.subTest(total=total), self.resealed('execution total mismatch') as (_, r):
                r['executions'] = total

    def test_family_accounting(self):
        with self.resealed('family accounting mismatch', check_original=True) as (_, r):
            r.update(executions=0, families={})
        for count in (0, -1, True, 5.0, 5.5, '5'):
            with self.subTest(count=count), self.resealed('family accounting mismatch') as (_, r):
                r['families']['zip219-literals'] = count
                if not isinstance(count, str):
                    r['executions'] = sum(r['families'].values())
        for edit in ('rename', 'merge', 'offset', 'extra'):
            with self.subTest(edit=edit), self.resealed('family accounting mismatch') as (_, r):
                families = r['families']
                if edit == 'rename':
                    families['other'] = families.pop('zip219-literals')
                elif edit == 'merge':
                    families['zip219-reference'] += families.pop('zip219-literals')
                elif edit == 'offset':
                    families['zip219-reference'] += 1
                    families['zip219-mutations'] -= 1
                else:
                    families['extra'] = 0

    def test_request_accounting(self):
        for edit in ('empty', 'omit', 'extra', 'wrong', 'swap'):
            with self.subTest(edit=edit), self.resealed('request hash accounting mismatch') as (_, r):
                hashes = r['executionAccounting']['requestSha256ById']
                if edit == 'empty':
                    hashes.clear()
                elif edit == 'omit':
                    del hashes['sign-positive']
                elif edit == 'extra':
                    hashes['extra'] = hashes['sign-positive']
                elif edit == 'wrong':
                    hashes['sign-positive'] = '0' * 64
                else:
                    hashes['sign-positive'], hashes['sign-negative'] = hashes['sign-negative'], hashes['sign-positive']

    def test_retained_dependencies(self):
        for name, substitute in [
                ('evidence/zip219-reference.stdout.log', None),
                ('evidence/proof-omission/zip219-coupled-zero-output.audit.json', None),
                ('contracts/0/contract-update.log', None),
                ('evidence/mutation-zip219-sign-reversed.stdout.log', 'evidence/mutation-zip219-sign-strict.stdout.log'),
                ('evidence/mutation-zip219-sign-reversed.stderr.log', 'evidence/zip219-build.stdout.log'),
                ('evidence/zip219-sign-reversed.jsonl', 'evidence/zip219-sign-strict.jsonl'),
                ('evidence/zip219-sign-reversed.lean', 'evidence/zip219-sign-strict.lean')]:
            with self.subTest(name=name):
                path = self.root / name
                original = path.read_bytes()
                try:
                    if substitute:
                        path.write_bytes((self.root / substitute).read_bytes())
                        self.check('bad dependency: ' + name)
                    else:
                        path.unlink()
                        self.check('missing or indirect dependency: ' + name)
                finally:
                    path.write_bytes(original)

    def test_embedded_dependencies_even_under_resealed_manifest(self):
        original = self.manifest.read_bytes()
        try:
            for field, value in [('utf8', 'changed'), ('bytes', 0), ('sha256', '0'*64)]:
                with self.subTest(field=field):
                    parsed = json.loads(original)
                    name = 'examples/downstream/lake-manifest.json'
                    parsed['embedded'][name][field] = value
                    altered = json.dumps(parsed).encode()
                    self.manifest.write_bytes(altered)
                    self.check('bad embedded dependency: ' + name, hashlib.sha256(altered).hexdigest())
        finally:
            self.manifest.write_bytes(original)

    def test_relocation(self):
        self.check()
        original = self.root
        self.root = original.rename(original.with_name('different location'))
        try:
            self.check()
        finally:
            self.root.rename(original)
            self.root = original


if __name__ == '__main__':
    ArchiveReview.archive = Path(sys.argv.pop(1)).resolve(strict=True)
    ArchiveReview.digest = sys.argv.pop(1)
    unittest.main()
