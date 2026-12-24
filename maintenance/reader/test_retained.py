"""Run from the selected NU8 handoff checkout: python3 -B test_retained.py WORKDIR MAIN_CHECKOUT.
All perturbations use scratch copies. No captured command is executed.
"""
from contextlib import contextmanager
from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

import delivery_check
import receipts
import relocate
import review_transport as rt
from pack import info

HERE = Path(__file__).resolve().parent


@contextmanager
def change(path, edit):
    before = path.read_bytes()
    row = json.loads(before)
    edit(row)
    assert row != json.loads(before)
    path.write_text(json.dumps(row))
    try:
        yield
    finally:
        path.write_bytes(before)


class Retained(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name).resolve()

    def test_delivery_required_files(self):
        original = WORK / 'delivery'
        d = self.base / 'delivery'
        shutil.copytree(original, d)
        files = delivery_check.verify(d)
        for name in ['SHA256SUMS', *(n for n in files if not n.endswith('.tar.xz'))]:
            with self.subTest(missing=name):
                path = d / name
                path.rename(self.base / 'removed')
                with self.assertRaisesRegex(ValueError, 'missing required delivery input: ' + name):
                    delivery_check.verify(d)
                self.assertFalse(path.exists())
                (self.base / 'removed').rename(path)
        for name in ('SHA256SUMS', 'index.json', 'main-source.inventory.json', 'nu8-source.inventory.json'):
            with self.subTest(substitution=name):
                p = d / name
                data = p.read_bytes()
                p.write_bytes(data + b' ')
                with self.assertRaisesRegex(ValueError, 'substituted delivery input: ' + name):
                    delivery_check.verify(d)
                p.write_bytes(data)

    def prepare(self, track):
        mounted = WORK / 'readback'
        self.src = mounted / (track + '-source')
        compiler = mounted / (track + '-compiler')
        self.workspace = Path(rt.load(compiler / 'build/project.json')['workspace'])
        self.programs = rt.load(compiler / 'audit/groups.json')['programs']
        self.checks = self.base / (track + '-checks')
        shutil.copytree(mounted / self.checks.name, self.checks)
        self.provider = rt.load(self.checks / 'native/providers.json')['programs']['native']

    def test_extra_schedule_and_executions(self):
        for track in ('main', 'nu8'):
            self.prepare(track)
            folder = self.checks / 'extra'
            def check():
                return receipts.extra(track, self.src, folder)
            self.assertEqual(check(), 6 if track == 'main' else 49)
            target = folder / 'executions.json'
            def foreign(r):
                r['cases'][0] = deepcopy(r['cases'][1])
                r['cases'][0]['script']['path'] = 'tests/test_other.py'
                r['cases'][0]['label'] = 'test_other'
            for name, edit, reason in [
                ('empty', lambda r: r.update(cases=[], executions=0), 'missing .*test_lean_json_transport'),
                ('omit', lambda r: r.update(cases=r['cases'][1:], executions=r['executions']-3), 'missing .*test_lean_json_transport'),
                ('duplicate', lambda r: r['cases'].__setitem__(0, r['cases'][1]), 'missing .*test_lean_json_transport.*duplicate.*test_mutation'),
                ('foreign', foreign, 'missing .*test_lean_json_transport.*foreign.*test_other'),
                ('extra', lambda r: r['cases'].append(r['cases'][1]), 'duplicate or foreign.*test_mutation'),
                ('zero work', lambda r: r['cases'][0].update(executions=0), 'test_lean_json_transport: no executed work'),
                ('missing discovery', lambda r: r['cases'][0].pop('discovery'), 'missing discovery'),
                ('failed discovery', lambda r: r['cases'][0]['discovery'].update(exitCode=2), 'discovery: infrastructure'),
                ('skipped', lambda r: r['cases'][0].update(skipped=1), 'skipped or mismatched'),
                ('identity', lambda r: r['cases'][0]['passedTestIds'].reverse(), 'discovery and execution identities disagree'),
                ('total', lambda r: r.update(executions=1), 'validated execution total'),
            ]:
                with self.subTest(track=track, mutant=name), change(target, edit), self.assertRaisesRegex(ValueError, reason):
                    check()
            # Keep the new discovery transcript internally hash-consistent.
            log = folder / 'test_lean_json_transport.discovery.stdout.log'
            log.write_bytes(log.read_bytes().replace(b'test_probe_nested_key', b'test_other_nested_key'))
            with change(target, lambda r: r['cases'][0]['discovery']['stdout'].update(info(log))), \
                    self.assertRaisesRegex(ValueError, 'discovery and execution identities disagree'):
                check()

    def test_client_launches(self):
        for track in ('main', 'nu8'):
            self.prepare(track)
            def quick():
                receipts.quick_clients(self.checks, self.workspace)
            def installed():
                receipts.installed(track, self.checks, self.workspace, 'git')
            quick()
            installed()
            for sample in ('before-1', 'before-2', 'before-3', 'after-1', 'after-2', 'after-3'):
                with self.subTest(track=track, sample=sample), \
                        change(self.checks / f'quick/{sample}.json', lambda r: r.update(exitCode=137, timedOut=True)), \
                        self.assertRaisesRegex(ValueError, sample + ': infrastructure'):
                    quick()
            for label, fn, edit, reason in [
                ('quick/after-1', quick, lambda r: r['stderr'].update(sha256='0'*64), 'after-1 stderr'),
                ('quick/before-3', quick, lambda r: r.update(timedOut=True), 'before-3: infrastructure'),
                ('quick/after-2', quick, lambda r: r['command'].pop(), 'wrong launch command'),
                ('public/git', installed, lambda r: r['command'].__setitem__(-1, '0'*40), 'git: wrong launch command'),
                ('public/git', installed, lambda r: r['command'].__setitem__(-3, 'file:///foreign'), 'git: wrong launch command'),
                ('public/git', installed, lambda r: r.update(exitCode=1), 'git: infrastructure'),
            ]:
                with self.subTest(track=track, receipt=label, reason=reason), \
                        change(self.checks / (label+'.json'), edit), self.assertRaisesRegex(ValueError, reason):
                    fn()
            log = self.checks / 'public/git.stdout.log'
            original = log.read_text()
            for key, value in [('rev', 'f'*40), ('inputRev', 'a'*40), ('url', 'file:///foreign'),
                               ('subDir', 'other'), ('name', 'other')]:
                lines = original.splitlines(keepends=True)
                i, = [i for i,line in enumerate(lines) if line.startswith('public-consumer-observation ')]
                prefix, data = lines[i].split(' ', 1)
                row = json.loads(data)
                row['manifest']['packages'][0][key] = value
                lines[i] = prefix + ' ' + json.dumps(row) + '\n'
                log.write_text(''.join(lines))
                with self.subTest(track=track, manifest=key), \
                        change(self.checks / 'public/git.json', lambda r: r['stdout'].update(info(log))), \
                        self.assertRaisesRegex(ValueError, 'git: (installation|wrong installed dependency)'):
                    installed()

    def test_actor_and_stream_bindings(self):
        for track in ('main', 'nu8'):
            self.prepare(track)
            def check():
                receipts.script_launches(self.src, self.checks, self.workspace, self.programs, self.provider)
            check()
            target = self.checks / 'native/original-script/observations.json'
            actor = self.programs['script_vm_probe']['path']
            provider = self.provider['path']
            recorder = str(self.workspace / 'tools/historical_script_qualification.py')
            python = rt.load(self.checks / 'quick/before-1.json')['command'][0]
            for reason, edit in [
                ('expected one actor launch', lambda r: r.pop('launch')),
                ('infrastructure failure', lambda r: r['launch'][0].update(exitCode=137, timedOut=True)),
                ('infrastructure failure', lambda r: r['launch'][0].update(exitCode=2)),
                ('wrong launch command', lambda r: r['launch'][0]['command'].__setitem__(0, provider)),
                ('missing source identities', lambda r: r.update(sources={})),
                ('wrong actor identity', lambda r: r['sources'][actor].update(sha256=self.provider['sha256'])),
                ('wrong provider identity', lambda r: r['sources'][provider].update(sha256=self.programs['script_vm_probe']['sha256'])),
                ('original Script recorder', lambda r: r['sources'][recorder].update(sha256='0'*64)),
                ('interpreter association', lambda r: r['sources'][python].update(sha256='0'*64)),
                ('actor stdin', lambda r: r['launch'][0]['stdin'].update(sha256='0'*64)),
                ('actor stdout', lambda r: r['launch'][0]['stdout'].update(sha256='0'*64)),
                ('actor stderr', lambda r: r['launch'][0]['stderr'].update(path='unrelated.log')),
            ]:
                with self.subTest(track=track, reason=reason), change(target, edit), self.assertRaisesRegex(ValueError, reason):
                    check()
            with change(self.checks / 'native/script/probe.json', lambda r: r.update(exitCode=1)), \
                    self.assertRaisesRegex(ValueError, 'probe: infrastructure'):
                check()

    def test_legacy_and_aggregate(self):
        self.prepare('nu8')
        def check():
            receipts.nu8_launches(self.checks, self.workspace, self.programs, self.provider)
        check()
        for path, edit, reason in [
            ('native/legacy/inventory', lambda r: r['programs'].reverse(), 'V7 program inventory'),
            ('native/legacy/inventory', lambda r: r['launches'][-1].update(exitCode=1), 'V7 probe: infrastructure'),
            ('native/legacy/inventory', lambda r: r['launches'][-1]['stdin'].update(sha256='0'*64), 'probe: missing or substituted'),
            ('aggregate/aggregate', lambda r: r.update(exitCode=1), 'aggregate: infrastructure'),
            ('aggregate/harmless', lambda r: r['command'].__setitem__(-1, 'other.lean'), 'harmless: wrong launch command'),
        ]:
            with self.subTest(path=path, reason=reason), change(self.checks / (path+'.json'), edit), \
                    self.assertRaisesRegex(ValueError, reason):
                check()

    def test_repacked_semantic_refusals(self):
        self.prepare('main')
        original = rt.load(WORK / 'delivery/index.json')['main-checks']
        manifest = original['manifest']
        for scope, name, edit, reason in [
            ('common', 'extra/executions.json', lambda r: r['cases'].__setitem__(0, r['cases'][1]), 'extra suite schedule: missing'),
            ('native', 'native/original-script/observations.json', lambda r: r['launch'][0].update(exitCode=137, timedOut=True), 'actor: infrastructure'),
        ]:
            root = self.base / scope
            mount = root / 'readback'
            mount.mkdir(parents=True)
            archive = root / original['name']
            with change(self.checks / name, edit):
                data = rt.load(self.checks / manifest)
                data['members'][name] = info(self.checks / name)
                digest = rt.pack(archive, {n:self.checks/n for n in data['members']}, manifest, json.dumps(data).encode())
            entry = dict(original, **info(archive), manifestSha256=digest)
            self.assertNotEqual(entry['sha256'], original['sha256'])
            relocate.extract(root, entry, mount / 'main-checks', 'main-checks', [])
            for source in (WORK / 'readback').iterdir():
                if source.name != 'main-checks':
                    (mount / source.name).symlink_to(source, target_is_directory=True)
            (root / 'delivery').symlink_to(WORK / 'delivery', target_is_directory=True)
            def reject(cwd, script, *args):
                result = subprocess.run([sys.executable, '-B', str(HERE / script), *args],
                                        cwd=cwd, capture_output=True, text=True, timeout=90)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn('ValueError: ' + reason, result.stderr, result.stderr[-800:])
                print(scope, script, result.stderr.splitlines()[-1], flush=True)
            print('synthetic capsule accepted by relocation:', entry['sha256'], flush=True)
            reject(MAIN, 'readback.py', str(mount), 'main', scope)
            # The report also authenticates the original descriptor. Challenge
            # its semantic path separately with a changed post-relocation row.
            (mount / 'main-checks').rename(root / 'synthetic')
            (mount / 'main-checks').symlink_to(self.checks, target_is_directory=True)
            with change(self.checks / name, edit):
                reject(Path.cwd(), 'report.py', str(root))


if __name__ == '__main__':
    WORK = Path(sys.argv.pop(1)).resolve()
    MAIN = Path(sys.argv.pop(1)).resolve()
    unittest.main()
