"""Exercise the exported tar, not a development checkout with extra artifacts."""
from contextlib import contextmanager
import hashlib
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import review_transport as transport
from native_review_controls import NativeReviewControls
from v7_audit_review_controls import AuditReviewControls

# Run the independently selected reader without compilers, writes, processes,
# or reads from the issuer's tree, original directories or corpus.
DRIVER = '''
import os, pathlib, runpy, sys
root = pathlib.Path.cwd()
reader, digest, vendor, *options = sys.argv[1:]
import json
manifest = json.loads((root / 'zip219-review.json').read_bytes())
issuer = tuple(p + '/' for p in manifest['dependencies']['origin'].values())
def deny(event, args):
    if event in ('subprocess.Popen', 'os.system', 'os.posix_spawn', 'os.exec'):
        raise AssertionError('launched a process')
    if event == 'open':
        path, mode, flags = args
        if flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC):
            raise AssertionError('wrote during review')
        if isinstance(path, str) and path.startswith(issuer):
            raise AssertionError('read original checkout: ' + path)
sys.addaudithook(deny)
sys.argv = [reader, 'verify', '--issued-root', str(root), '--manifest-sha256', digest,
            '--vendor', vendor, *options]
runpy.run_path(reader, run_name='__main__')
'''


def seal(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


class ArchiveReview(NativeReviewControls, AuditReviewControls, unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.root = Path(temp.name) / 'extracted'
        cls.reader = Path(temp.name) / 'reviewer' / 'zip219_review.py'
        shutil.copytree(ROOT / 'tools', cls.reader.parent, ignore=shutil.ignore_patterns('__pycache__'))
        cls.vendor = Path(temp.name) / 'zebra'
        shutil.copytree(ROOT / 'vendor/zebra', cls.vendor, symlinks=True,
                        ignore=shutil.ignore_patterns('.git', 'target', '__pycache__', '.DS_Store'))
        transport.unpack(cls.archive, cls.root, 'zip219-review.json', cls.digest)
        cls.manifest = cls.root / 'zip219-review.json'
        cls.selection = json.loads(cls.manifest.read_bytes())['selection']

    def check(self, bad=None, digest=None, *, vendor=None, require_all=False):
        result = subprocess.run([sys.executable, '-I', '-B', '-c', DRIVER, str(self.reader),
                                 digest or self.digest, str(vendor or self.vendor),
                                 *(['--require-all'] if require_all else [])], cwd=self.root, env={'PATH': ''}, text=True,
                                capture_output=True, timeout=30)
        if bad is None:
            self.assertEqual(result.returncode, 0, result.stderr)
            checked = json.loads(result.stdout)
            receipt = json.loads((self.root / 'evidence/receipt.json').read_bytes())
            self.assertEqual(checked['readerSha256'], seal(self.reader.read_bytes())['sha256'])
            self.assertEqual(checked['sourceSha256'], receipt['executionAccounting']['sourceSha256'])
            self.assertEqual(checked['selection'], self.selection)
            self.assertEqual(set(checked['gates']), set(self.selection))
            self.assertEqual(checked['partial'], self.selection != ['zip219', 'v7-shielded', 'v7-transparent', 'fees-nsm'])
            for gate in self.selection:
                base = {'zip219': 'evidence', 'v7-shielded': 'shielded', 'v7-transparent': 'transparent',
                        'fees-nsm': 'fees'}[gate]
                data = (self.root / base / 'receipt.json').read_bytes()
                issued = json.loads(data)
                self.assertEqual(checked['gates'][gate], {'families': issued['families'],
                                 'executions': issued['executions'], 'receiptSha256': seal(data)['sha256']})
        else:
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(bad, result.stderr)

    def check_resealed(self, name, data, reason):
        """Rebind each affected original occurrence, including transitive fee dependencies."""
        manifest = json.loads(self.manifest.read_bytes())
        plans = {'evidence': manifest['dependencies'], **{
            plan['receipt'].split('/')[0]: plan for plan in manifest['components'].values()}}
        originals = {self.manifest: self.manifest.read_bytes()}
        replacements = {}

        def update(role, raw):
            path = self.root / role
            originals[path] = path.read_bytes()
            base, rel = role.split('/', 1)
            plan = plans[base]
            index = manifest['supplement'] if rel == 'receipt.json' else plan['retained']
            self.assertEqual(index[role], seal(originals[path]))
            index[role] = seal(raw)
            replacements[str(Path(plan['origin']['output']) / rel)] = index[role]
            path.write_bytes(raw)

        def rebind(row):
            if isinstance(row, dict):
                if set(row) == {'path', 'bytes', 'sha256'} and row['path'] in replacements:
                    row.update(replacements[row['path']])
                else:
                    for part in row.values():
                        rebind(part)
            elif isinstance(row, list):
                for part in row:
                    rebind(part)

        try:
            update(name, data)
            chain = (['shielded/v7-evidence.json', 'shielded/shielded-evidence.json', 'shielded/receipt.json',
                      'transparent/transparent-evidence.json', 'transparent/receipt.json']
                     if name.startswith(('shielded/', 'transparent/')) else
                     ['evidence/zip219-evidence.json', 'evidence/receipt.json', 'fees/fees-evidence.json', 'fees/receipt.json'])
            for role in chain:
                if role != name and role.split('/')[0] in plans and not (
                        name.startswith('transparent/') and role.startswith('shielded/')):
                    row = json.loads((self.root / role).read_bytes())
                    rebind(row)
                    update(role, json.dumps(row, separators=(',', ':')).encode())
            raw = json.dumps(manifest).encode()
            self.manifest.write_bytes(raw)
            self.check(reason, seal(raw)['sha256'])
        finally:
            for path, original in originals.items():
                path.write_bytes(original)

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
            ('preservation-old-format', 'stdin', None),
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

    def test_old_format_cutoff(self):
        for name, before, after, reason in (
            ('historical-block.hex', b'04', b'00', 'foreign historical cutoff block'),
            ('preservation-old-format.stdout.log', b'"providerCalls":0', b'"providerCalls":1',
             'old-format capability refusal'),
            ('preservation-old-format.stdout.log', b'unsupportedNu8', b'truncated',
             'old-format capability refusal'),
            ('preservation-old-format.stderr.log', b'', b'unexpected pure digest',
             'old-format capability refusal'),
        ):
            with self.subTest(name=name, before=before):
                path = self.root / 'evidence' / name
                original = path.read_bytes()
                self.assertIn(before, original)
                self.check_resealed('evidence/' + name, original.replace(before, after, 1), reason)

    def test_contract_and_control_transcripts(self):
        runner = (self.root / 'evidence/zip219_runner_controls.stderr.log').read_text()
        count = next(line.split()[1] for line in runner.splitlines() if line.startswith('Ran '))
        for log, before, after, reason in (
            ('zip219-contract.stdout.log', b'(external expectation checked)', b'(not checked)', 'missing contract success'),
            ('zip219_runner_controls.stderr.log', f'Ran {count} tests'.encode(),
             f'Ran {int(count) + 1} tests'.encode(), 'inconsistent control transcript'),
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
        issued = json.loads((self.root / 'evidence/receipt.json').read_bytes())['executions']
        for total in (0, -1, True, 1.5, str(issued), issued - 1, float(issued)):
            with self.subTest(total=total), self.resealed('execution total mismatch') as (_, r):
                r['executions'] = total

    def test_family_accounting(self):
        with self.resealed('family accounting mismatch', check_original=True) as (_, r):
            r.update(executions=0, families={})
        issued = json.loads((self.root / 'evidence/receipt.json').read_bytes())['families']['zip219-literals']
        for count in (0, -1, True, float(issued), issued + 0.5, str(issued)):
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
                ('evidence/native/null-positive/session.jsonl', None),
                ('evidence/native/scheduled/session.jsonl', 'evidence/native/null-positive/session.jsonl'),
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

    def test_resealed_execution_claims(self):
        for field in ('sourceSha256', 'contractDigest'):
            with self.subTest(field=field), self.resealed(
                    'source inventory mismatch' if field == 'sourceSha256' else 'foreign contract') as (_, receipt):
                receipt['executionAccounting'][field] = '0' * 64
        with self.resealed('foreign evidence or probe') as (_, receipt):
            receipt['executionAccounting']['probe']['sha256'] = '0' * 64
        with self.resealed('substituted reference observation') as (report, _):
            report['referenceCases'][0] = report['referenceCases'][1]
        with self.resealed('failed or foreign compilation') as (report, receipt):
            row = report['challenges'][0]['execution']['invocation']
            receipt['cases'][receipt['cases'].index(row)]['timedOut'] = True
            row['timedOut'] = True

    def test_resealed_manifest_omissions(self):
        original = self.manifest.read_bytes()
        for field, reason in [('sources', 'source inventory mismatch'),
                              ('artifactRoles', 'receipt dependency coverage changed'),
                              ('rebuildOnly', 'receipt dependency coverage changed')]:
            with self.subTest(field=field):
                manifest = json.loads(original)
                if field == 'sources':
                    del manifest[field]['examples/downstream/lake-manifest.json']
                elif field == 'artifactRoles':
                    roles = manifest['dependencies'][field]
                    roles[0] = roles[1]
                else:
                    manifest['dependencies'][field]['lean/.lake/build/bin/zip219_probe']['sha256'] = '0' * 64
                try:
                    data = json.dumps(manifest).encode()
                    self.manifest.write_bytes(data)
                    self.check(reason, seal(data)['sha256'])
                finally:
                    self.manifest.write_bytes(original)

    def test_selection_and_dependencies(self):
        complete = self.selection == ['zip219', 'v7-shielded', 'v7-transparent', 'fees-nsm']
        self.check(None if complete else 'partial gate selection', require_all=True)
        with tempfile.TemporaryDirectory() as empty:
            self.check('unverified external Zebra contents', vendor=empty)
        roles = ['evidence/zip219-integrity.json', 'evidence/profile-scheduled.json',
                 'corpus/blocks/0000000481.raw']
        if 'fees-nsm' in self.selection:
            roles += ['fees/fees-integrity.json', 'fees/fees.stdout.log',
                      'fees/fees-transparent.stdout.log', 'fees/fees-transparent-requests.jsonl',
                      'fees/mutation-fees-coupled-direction.stdout.log', 'fees/profile-launch/altered.json']
        if 'v7-shielded' in self.selection:
            roles += ['shielded/v7-integrity.json', 'shielded/shielded-reference.stdout.log',
                      'shielded/context-wrap.stdout.log']
        if 'v7-transparent' in self.selection:
            roles += ['transparent/transparent-reference.stdout.log', 'transparent/transparent-coupled-metadata.audit.json',
                      'transparent/transparent-source-mutant.lean']
        for name in roles:
            with self.subTest(name=name):
                path = self.root / name
                original = path.rename(self.root.parent / path.name)
                try:
                    self.check('missing or indirect dependency: ' + name)
                finally:
                    original.rename(path)

    def test_transparent_observations(self):
        if 'v7-transparent' not in self.selection:
            self.skipTest('transparent component not selected')
        path = 'transparent/transparent-reference.stdout.log'
        results = [json.loads(line) for line in (self.root / path).read_text().splitlines()]
        ids = json.loads(self.manifest.read_bytes())['components']['v7-transparent']['referenceCases'][0]
        for case, donor in [('mixed', 'mixed-other'), ('opaque', 'absent'), ('missing-auth', 'legacy-in')]:
            with self.subTest(case=case):
                changed = results.copy()
                changed[ids.index(case)] = changed[ids.index(donor)]
                data = ''.join(json.dumps(row) + '\n' for row in changed).encode()
                self.check_resealed(path, data, case + ': transparent observation mismatch')
        path = 'transparent/transparent-evidence.json'
        report = json.loads((self.root / path).read_bytes())
        report['sourceChallenge']['mutant'] = report['sourceChallenge']['baseline']
        self.check_resealed(path, json.dumps(report).encode(), 'source witness mismatch')

    def test_transparent_fee_boundary(self):
        if 'fees-nsm' not in self.selection:
            self.skipTest('accounting component not selected')
        evidence = 'fees/fees-evidence.json'
        report = json.loads((self.root / evidence).read_bytes())
        paired = report.pop('transparentBoundary')
        self.check_resealed(evidence, json.dumps(report).encode(), 'missing transparent fee boundary')
        report['transparentBoundary'] = dict(paired, probe=report['buildOutputs']['lean/.lake/build/bin/fees_nsm_probe'])
        self.check_resealed(evidence, json.dumps(report).encode(), 'foreign transparent fee build')

        def lines(name):
            return (self.root / name).read_bytes().splitlines(keepends=True)
        def reject(path, rows, reason):
            self.check_resealed(path, b''.join(rows), reason)

        path = 'fees/fees-transparent-requests.jsonl'
        queries = lines(path)
        reject(path, queries[1:], 'fees-transparent: substituted request')
        reject(path, [queries[1], *queries[1:]], 'fees-transparent: substituted request')
        path = 'fees/fees-transparent.stdout.log'
        results = lines(path)
        reject(path, [results[1], *results[1:]], 'incorrect transparent projection')
        path = 'fees/fees.stdout.log'
        fees = lines(path)
        first = paired['observations'][0]['feeIndex']
        last = paired['observations'][-1]['feeIndex']
        funding = next(row for row in fees if json.loads(row) == {'error': 'funding'})
        reject(path, [*fees[:first], funding, *fees[first+1:]], 'expected transparent refusal')
        reject(path, fees[:last] + fees[last+1:], 'incomplete fee session')
        fees[last], fees[last+1] = fees[last+1], fees[last]
        reject(path, fees, 'wrong healthy fee continuation')

    def test_component_receipts(self):
        for gate, base, reason in [('fees-nsm', 'fees', 'accounting invocation'),
                                   ('v7-transparent', 'transparent', 'transparent invocation'),
                                   ('v7-shielded', 'shielded', 'V7 invocation')]:
            if gate not in self.selection:
                continue
            path = self.root / base / 'receipt.json'
            original = path.read_bytes()
            manifest = self.manifest.read_bytes()
            with self.subTest(gate=gate):
                try:
                    receipt = json.loads(original)
                    stages = receipt['cases']
                    victim = next(s for s in stages if s['label'].startswith('mutation-'))
                    stages[stages.index(victim) + 1] = victim
                    data = json.dumps(receipt).encode()
                    path.write_bytes(data)
                    altered = json.loads(manifest)
                    altered['supplement'][base + '/receipt.json'] = seal(data)
                    encoded = json.dumps(altered).encode()
                    self.manifest.write_bytes(encoded)
                    self.check(reason, seal(encoded)['sha256'])
                finally:
                    self.manifest.write_bytes(manifest)
                    path.write_bytes(original)

    def test_untrusted_checker_and_redirects(self):
        path = self.root / 'tools/fees_review.py'
        original = path.read_bytes()
        try:
            path.write_bytes(b'raise RuntimeError("unapproved module ran")')
            self.check('untrusted checker: fees_review.py')
        finally:
            path.write_bytes(original)
        path = self.root / 'evidence/zip219-reference.stdout.log'
        original = path.rename(self.root.parent / path.name)
        try:
            path.symlink_to(original)
            self.check('indirect archive member')
        finally:
            path.unlink()
            original.rename(path)

    def test_unsafe_archives(self):
        for names, kind in [(('../escape',), tarfile.REGTYPE), (('/absolute',), tarfile.REGTYPE),
                            (('a/../b',), tarfile.REGTYPE), (('a', 'a'), tarfile.REGTYPE),
                            (('a', 'A'), tarfile.REGTYPE), (('a',), tarfile.SYMTYPE),
                            (('a',), tarfile.LNKTYPE)]:
            with self.subTest(names=names, kind=kind), tempfile.TemporaryDirectory() as temp:
                root = Path(temp)
                archive = root / 'bad.tar.gz'
                with tarfile.open(archive, 'w:gz') as package:
                    package.addfile(tarfile.TarInfo('manifest'), io.BytesIO())
                    for name in names:
                        header = tarfile.TarInfo(name)
                        header.type = kind
                        if kind != tarfile.REGTYPE:
                            header.linkname = 'manifest'
                        package.addfile(header, io.BytesIO())
                with self.assertRaisesRegex(ValueError, 'bad dependency path|duplicate or unsafe'):
                    transport.unpack(archive, root / 'issued', 'manifest', seal(b'')['sha256'])
                self.assertFalse((root / 'issued').exists())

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
