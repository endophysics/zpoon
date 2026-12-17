"""Corrupt disposable copies of fresh Sapling observations, before capsule sealing."""
from collections import Counter
from contextlib import contextmanager
from copy import deepcopy
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from historical_capture import records
from observations import identity
import sapling_tree_component as component
import sapling_tree_component_faults as wire
import sapling_tree_genuine as genuine
import sapling_tree_qualification as gate


class EvidenceControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.root = Path(temp.name).resolve()
        for name in ('component', 'genuine', 'mutations'):
            shutil.copytree(OUTPUT / name, cls.root / name)
        for name in ('dependencies.json', 'dependencies.stdout.log', 'dependencies.stderr.log',
                     'observations.json', 'controls.json'):
            shutil.copyfile(OUTPUT / name, cls.root / name)
        cls.component = cls.root / 'component'
        cls.lane = cls.root / 'genuine'
        cls.cases = gate._inventory()
        cls.families = dict(Counter(c['family'] for c in cls.cases))

    @contextmanager
    def changes(self):
        touched = set()

        def put(path, *rows):
            touched.add(path)
            if rows:
                path.write_text(''.join(component.compact(row) + '\n' for row in rows))
            else:
                path.unlink()

        try:
            yield put
        finally:
            for path in touched:
                original = OUTPUT / path.relative_to(self.root)
                if original.exists():
                    shutil.copyfile(original, path)
                else:
                    path.unlink()

    def refusal(self, field, names=None):
        path = self.component / 'refusals.jsonl'
        rows = records(path.read_bytes())
        with self.changes() as put:
            for row in rows:
                if names is None or row['id'] in names:
                    row[field]['trace'] = [{'not_a_compression_request': True}]
            put(path, *rows)
            put(self.component / 'refusal.outputs.jsonl',
                *(row[key] for row in rows for key in ('result', 'continuation')))
            with self.assertRaisesRegex(ValueError, 'schedule round 0'):
                component.check_evidence(self.component)

    def test_refusal_retries(self):
        self.refusal('continuation')

    def test_late_root_prefixes(self):
        for name in ('parent-root', 'initial-root'):
            with self.subTest(name=name):
                self.refusal('result', [name])

    def test_retry_after_preflight_does_not_skip_a_job(self):
        path = self.component / 'refusals.jsonl'
        rows = records(path.read_bytes())
        for event in rows[0]['continuation']['trace']:
            event['request']['job'] = event['replies'][0]['request']['job'] = 2
        with self.changes() as put:
            put(path, *rows)
            put(self.component / 'refusal.outputs.jsonl',
                *(row[key] for row in rows for key in ('result', 'continuation')))
            with self.assertRaisesRegex(ValueError, r'schedule round 0.*job'):
                component.check_evidence(self.component)

    def test_wire_retry_job(self):
        with self.changes() as put:
            for name in wire.FAULTS:
                path = self.component / f'transport-{name}.outputs.jsonl'
                failed, healthy = records(path.read_bytes())
                for event in healthy['trace']:
                    event['request']['job'] = event['replies'][0]['request']['job'] = 1
                put(path, failed, healthy)
            with self.assertRaisesRegex(ValueError, r'schedule round 0.*job'):
                component.check_evidence(self.component)

    def test_retry_message_and_child(self):
        path = self.component / 'transport-omit.outputs.jsonl'
        for field in ('message', 'left'):
            with self.subTest(field=field), self.changes() as put:
                failed, healthy = records(path.read_bytes())
                event = healthy['trace'][10]
                event['request'][field] = event['replies'][0]['request'][field] = '00' * (65 if field == 'message' else 32)
                put(path, failed, healthy)
                with self.assertRaisesRegex(ValueError, f'schedule round 10.*{field}'):
                    component.check_evidence(self.component)

    def test_no_dependent_work_after_failure(self):
        path = self.component / 'transport-omit.outputs.jsonl'
        failed, healthy = records(path.read_bytes())
        extra = deepcopy(healthy['trace'][len(failed['trace']) + 1])
        extra['request']['job'] = extra['replies'][0]['request']['job'] = 1
        failed['trace'].append(extra)
        with self.changes() as put:
            put(path, failed, healthy)
            with self.assertRaisesRegex(ValueError, 'dependent work'):
                component.check_evidence(self.component)

    def test_frozen_compression_nodes(self):
        path = self.component / 'compression.jsonl'
        for count in (4, 1):
            with self.subTest(count=count), self.changes() as put:
                rows = records(path.read_bytes())
                for i, row in enumerate(rows[:count]):
                    reply, = json.loads(row['stdout'])
                    reply['result'] = i.to_bytes(32, 'little').hex()
                    row['stdout'] = component.compact([reply]) + '\n'
                put(path, *rows)
                with self.assertRaisesRegex(ValueError, 'compression/valid: fixed'):
                    component.check_evidence(self.component)

    def check_detached(self):
        def resolve(name):
            path = Path(name)
            return self.root / path.relative_to(OUTPUT) if path.is_relative_to(OUTPUT) else path
        gate.check_evidence(self.root, self.cases, self.families, resolve=resolve)

    def change_authorization(self, put, field):
        path = self.lane / 'attempts.jsonl'
        attempts = records(path.read_bytes())
        def auth(height):
            item, = (a for a in attempts if a['request']['id'] == f'sapling-tree-h{height}')
            receipt, = (r for r in item['finalize']['receipts'] if r['job']['kind'] == 6)
            return receipt
        target = auth(412)
        value = target['saplingAuthorization']
        if field == 'empty':
            target['saplingAuthorization'] = {}
        elif field == 'donor':
            target['saplingAuthorization'] = auth(425)['saplingAuthorization']
        else:
            obj = value['outputs'][0] if field == 'proof' else value
            obj[field] = ('1' if obj[field][0] == '0' else '0') + obj[field][1:]
        put(path, *attempts)
        # Refresh the actor-stdin seal too: a byte-hash mismatch is not this test.
        report = self.root / 'observations.json'
        data = gate._load(report)
        data['commands'][1]['stdin'].update(identity(path) | {'path': str(OUTPUT / 'genuine/attempts.jsonl')})
        put(report, data)

    def test_unmodified_detached_inputs(self):
        self.check_detached()

    def test_metadata_only_current_stage(self):
        with self.changes() as put:
            path = self.root / 'dependencies.json'
            deps = gate._load(path)
            put(path, deps | {'origin': 'current-nu7'})
            put(self.lane / 'script-capsule.raw')
            put(self.lane / 'stage-observation.raw', dict(sourceSha256=deps['sourceSha256'],
                contractSha256=deps['contractDigest'], toolchains=deps['toolchains'], status='passed'))
            self.change_authorization(put, 'empty')
            with self.assertRaisesRegex(ValueError, 'current-nu7.*live capture'):
                self.check_detached()

    def test_missing_and_foreign_authority(self):
        path = self.lane / 'script-capsule.raw'
        for mode in ('missing', 'foreign', 'conflicting', 'relabelled'):
            with self.subTest(mode=mode), self.changes() as put:
                reason = 'retained Script authority'
                if mode == 'missing':
                    put(path)
                elif mode == 'foreign':
                    put(path, json.loads(path.read_bytes()) | {'sourceSha256': '00' * 32})
                    reason = 'unrecognized retained Script campaign'
                elif mode == 'conflicting':
                    put(self.lane / 'stage-observation.raw', {'scenario': genuine.PROFILE, 'status': 'passed'})
                else:
                    deps = self.root / 'dependencies.json'
                    put(deps, gate._load(deps) | {'origin': 'current-nu7'})
                    reason = 'current-nu7.*live capture'
                with self.assertRaisesRegex(ValueError, reason):
                    self.check_detached()

    def test_payload_substitution_under_unchanged_jobs(self):
        for field in ('empty', 'donor', 'bindingSignature', 'proof'):
            with self.subTest(field=field), self.changes() as put:
                self.change_authorization(put, field)
                with self.assertRaisesRegex(ValueError, 'original and receipts.*saplingAuthorization'):
                    self.check_detached()

    def test_launch_omissions_and_substitutions(self):
        path = self.root / 'mutations/report.json'
        compiler = gate._load(self.root / 'dependencies.json')['programs']['lean']
        # The report retains the original target diagnostics throughout. Change
        # one launch binding at a time, leaving every byte seal otherwise valid.
        fields = {
            'argv': (['compiler', '--version'], 'argv'),
            'executable': ({'bytes': 1, 'sha256': '00' * 32}, 'executable identity'),
            'cwd': ('source/lean', 'logical cwd'),
            'leanPath': (['original-build', 'overlay'], 'LEAN_PATH order'),
            'selected': ([], 'selected modules'),
            'stdin': (None, 'stdin identity'),
            'source': ({'relative': 'unrelated.lean'}, 'source role'),
        }
        def reject(change, reason):
            with self.changes() as put:
                data = json.loads(path.read_bytes())
                change({case['id']: case['commands'] for case in data['cases']})
                put(path, data)
                with self.assertRaisesRegex(ValueError, reason):
                    gate.mutations.check_evidence(path.parent, compiler=compiler)
        first = 'full-tree-off-by-one'
        for key, (replacement, reason) in fields.items():
            for remove in (True, False):
                with self.subTest(field=key, remove=remove):
                    def change(commands):
                        launch = commands[first][-1]['launch']
                        if remove:
                            del launch[key]
                        else:
                            launch[key] = replacement
                    reject(change, reason)
        guard = 'opaque-append-premise'
        sample = json.loads(path.read_bytes())
        artifacts = next(case for case in sample['cases'] if case['id'] == guard)['commands'][-1]['launch']['selected'][0]['artifacts']
        suffix = '.olean.private' if '.olean.private' in artifacts else '.olean'
        def substitute_module(commands):
            commands[guard][-1]['launch']['selected'][0]['artifacts'][suffix] = (
                commands[guard][0]['launch']['selected'][0]['artifacts'][suffix])
        reject(substitute_module, 'selected module identity')
        reject(lambda c: c[guard][-1]['launch']['selected'][0]['artifacts'].pop(suffix), 'selected module identity')
        reject(lambda c: c[guard][-1]['launch']['selected'][0].update(role='original-build'), 'module or role')
        reject(lambda c: c[guard][1]['launch'].pop('produced'), 'compiled module')
        reject(lambda c: c[guard][-1].update(stdout=c[first][-1]['stdout']), 'foreign command transcript')
        reject(lambda c: c[guard].reverse(), 'command sequence')


if __name__ == '__main__':
    OUTPUT = Path(sys.argv.pop(1)).resolve(strict=True)
    unittest.main()
