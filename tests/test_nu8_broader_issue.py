"""Broader issue/readback regressions using public recorded captures, not native execution.

Set NU8_BRANCH_BUNDLE to an extracted bundle containing core/ and histories/worker/.
"""
from concurrent.futures import ProcessPoolExecutor
from contextlib import ExitStack, contextmanager
from functools import partial
from hashlib import sha256
import json
import multiprocessing
import os
from pathlib import Path
import shutil
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import nu8_acceptance_identity as files
import nu8_generated_campaign as campaign
import nu8_generated_evidence as evidence
import nu8_generated_execution as execution
import nu8_transition_queries as queries
from observations import canonical_hash
from review_transport import digest, load


BUNDLE = os.environ.get('NU8_BRANCH_BUNDLE')
INTERRUPTION = 'test-only recorded provider interruption before the first frame'


def _copy(source, dest, *, omit=()):
    # The real sealer refuses hardlinks. Copy only captures requested by issue.
    shutil.copytree(source, dest, dirs_exist_ok=True, copy_function=shutil.copyfile,
                    ignore=shutil.ignore_patterns(*omit))


def _fdldf(source, dest, last):
    frame = f'{last}.json'
    _copy(source, dest, omit=(frame, 'stdout.jsonl', 'result.json'))
    reply = load(source / frame)
    reply['observed']['fdldf'] += 1
    (dest / frame).write_bytes(execution.acceptance.wire(reply))
    with (dest / 'stdout.jsonl').open('xb') as stream:
        for index in range(last + 1):
            with (dest / f'{index}.json').open('rb') as raw:
                shutil.copyfileobj(raw, stream)
    files.dump(dest / 'result.json', {**load(source / 'result.json'), 'stdout': files.info(dest / 'stdout.jsonl')})


def _publication(source, dest):
    shutil.copyfile(source / 'run.json', dest / 'run.json')
    for side in ('parallel', 'preactivation'):
        _copy(source / side, dest / side)
    source, dest = source / 'serial', dest / 'serial'
    _copy(source, dest, omit=('replies.jsonl', 'receipt.json'))
    receipt = load(source / 'receipt.json')
    index, = [i for i, row in enumerate(receipt['rows']) if row[0] == execution.forks.RETRY]
    with (source / 'replies.jsonl').open('rb') as old, (dest / 'replies.jsonl').open('xb') as new:
        for i, raw in enumerate(old):
            if i == index:
                reply = json.loads(raw)
                reply['progress'] -= 1
                raw = execution.forks.cases.wire(reply)
                receipt['rows'][i][2] = sha256(raw).hexdigest()
            new.write(raw)
    files.dump(dest / 'receipt.json', receipt)


class _RecordedCaptures:
    def __init__(self, core, out, change, jobs):
        self.core, self.change = core, change
        self.pids = out.with_name(out.name + '-test-pids') if jobs > 1 else None
        prior = core / 'producer.json'
        self.record = load(prior)
        self.record.update(jobs=jobs, source=evidence.source(), argv=['test-only recorded-capture fixture'],
                           recordedCapture={'scope': 'simulated producer; no current-source native execution',
                                            'manifest': digest(core / 'manifest.json'), 'producer': files.info(prior)})

    def build(self, args, inputs, out):
        for name in ('audits', 'reference-build'):
            _copy(self.core / name, out / name)
        for name in ('lake.log', 'primitives.json', *(f'provider-{i}.log' for i in range(1, len(evidence.PROVIDERS) + 1))):
            shutil.copyfile(self.core / name, out / name)
        files.dump(out / 'producer.json', self.record)
        return {k: Path(v['path']) for k, v in self.record['programs'].items()}, self.record

    def programs(self, paths):
        result = self.record['programs']
        if self.change == 'program-drift':
            result = dict(result, worker={**result['worker'], 'sha256': '0' * 64})
        return result

    def primitives(self, run, lanes):
        return load(run.inputs / queries.SUPPLEMENT)['answers'] + load(run.out / 'primitives.json')['answers']

    def acceptance(self, inputs, lane, programs, mode, dest, *, workers=None, timing=None):
        key = mode if workers is None else f'{mode}-{workers}'
        if self.pids is not None and key == 'native':
            (self.pids / lane['id']).write_text(str(os.getpid()))
        source = self.core / 'sessions' / lane['id'] / key
        if lane['id'] == 'notes':
            if key == 'native' and self.change in ('interruption', 'program-drift'):
                raise OSError(INTERRUPTION)
            if (self.change, key) in (('native-fdldf', 'native'), ('mode-fdldf', 'native-1')):
                _fdldf(source, dest, len(lane['steps']))
                return
        _copy(source, dest)

    def reference(self, inputs, lane, programs, dest, *, transcript=None):
        _copy(self.core / 'sessions' / lane['id'] / 'zebra', dest)

    def selector(self, inputs, originals, programs, folder, transcript, variant):
        source = self.core / 'forks'
        if self.change == 'publication':
            _publication(source, folder)
        else:
            _copy(source, folder)


@contextmanager
def recorded_issue(bundle, out, *, change=None, jobs=1):
    """Simulate only native build/capture; use real plans, comparators and sealing."""
    bundle = bundle.resolve(strict=True)
    core = bundle / 'core'
    fixture = _RecordedCaptures(core, out, change, jobs)
    args = SimpleNamespace(operation='run', inputs=bundle / 'histories/worker', output=out,
                           generated=core / 'products', challenge=None, jobs=jobs, capture_pids=fixture.pids)
    with ExitStack() as patches:
        for module, name, replacement in (
            (evidence, 'build', fixture.build), (evidence, 'programs', fixture.programs),
            (execution, 'primitives', fixture.primitives),
            (execution.acceptance, 'run', fixture.acceptance), (execution.reference, 'run', fixture.reference),
            (execution.forks, 'run', fixture.selector),
        ):
            patches.enter_context(patch.object(module, name, replacement))
        if jobs > 1:
            fixture.pids.mkdir()
            pool = partial(ProcessPoolExecutor, mp_context=multiprocessing.get_context('fork'))
            patches.enter_context(patch.object(campaign, 'ProcessPoolExecutor', pool))
        yield args


@unittest.skipUnless(BUNDLE, 'requires public recorded captures (set NU8_BRANCH_BUNDLE)')
class BroaderIssue(unittest.TestCase):
    def setUp(self):
        directory = self.enterContext(tempfile.TemporaryDirectory(prefix='nu8-recorded-issue-'))
        self.bundle, self.out = Path(BUNDLE).resolve(strict=True), Path(directory).resolve() / 'issue'

    def run_recording(self, change=None, *, jobs=1):
        with recorded_issue(self.bundle, self.out, change=change, jobs=jobs) as args:
            answer = campaign.issue(args)
        return args, answer, load(self.out / 'report.json')

    def assert_replay(self, args, answer):
        readback = campaign.replay(args.inputs, self.out, answer['manifest'], None)
        self.assertEqual(readback, dict(answer, mode='detached readback, not native execution', reviewed=None))

    def assert_failure(self, answer, report, *, lane, side, stage, classification, reason):
        for result in (answer, report):
            self.assertEqual(result['status'], 'failed')
            self.assertEqual(result['failedLanes'], [lane])
        self.assertTrue((self.out / 'manifest.json').is_file())
        failure = report['failure']
        for result in (answer, failure):
            self.assertEqual(result['classification'], classification)
            self.assertEqual(result['obligation'], lane)
        observation = failure['observations']
        self.assertEqual((observation['side'], observation['stage']), (side, stage))
        self.assertIn(reason, observation['reason'])
        self.assertFalse(failure.get('artificial', False))
        self.assertIsNone(failure.get('witness'))
        self.assertIsNone(failure.get('predicate'))
        self.assertEqual(failure['reduction'], 'unsupported')
        self.assertIn('curated', report['unexecuted'])
        session = report['sessions'][lane]
        diagnostic = session['diagnostics'][0]
        self.assertEqual({k: observation[k] for k in diagnostic}, diagnostic)
        self.assertNotIn(side, session['comparisons'])
        self.assertIn(side, session['unavailable'])
        return session

    def test_unchanged_captures_keep_the_success_report(self):
        args, answer, report = self.run_recording()
        original = load(self.bundle / 'core/report.json')
        self.assertEqual(answer, {'status': 'passed', 'manifest': answer['manifest'],
                                  'curatedLanes': 17, 'distribution': original['distribution']})
        self.assertEqual(canonical_hash(report), canonical_hash(original))
        self.assert_replay(args, answer)

    def assert_native_discrepancy(self, jobs):
        args, answer, report = self.run_recording('native-fdldf', jobs=jobs)
        session = self.assert_failure(answer, report, lane='notes', side='native', stage='comparison',
                                      classification='harness', reason='FDLDF')
        capture = self.out / 'sessions/notes/zebra'
        self.assertEqual(session['availability']['native']['status'], 'complete')
        self.assertEqual(session['availability']['zebra']['status'], 'complete')
        self.assertIn('zebra', session['unavailable'])
        self.assertIn('selection', report['unexecuted'])
        step = next(lane for lane in load(self.out / 'plan.json')['lanes'] if lane['id'] == 'notes')['steps'][-1]
        observed = report['failure']['observations']
        self.assertEqual({k: observed[k] for k in ('case', 'rawSha256', 'parent')},
                         {k: step[k] for k in ('case', 'rawSha256', 'parent')})
        self.assertEqual(load(capture / 'run.json'), load(self.bundle / 'core/sessions/notes/zebra/run.json'))
        self.assertEqual(files.info(capture / 'stdout.jsonl'), load(capture / 'run.json')['stdout'])
        self.assertTrue((self.out / 'sessions/small/zebra/run.json').is_file())
        self.assertFalse((self.out / 'forks').exists())
        if jobs > 1:
            pids = {path.name: int(path.read_text()) for path in args.capture_pids.iterdir()}
            self.assertTrue({'notes', 'small'} <= pids.keys())
            self.assertNotIn(os.getpid(), pids.values())
            self.assertGreater(len(set(pids.values())), 1)
        else:
            self.assert_replay(args, answer)

    def test_serial_issue_retains_independent_zebra_after_fdldf_discrepancy(self):
        self.assert_native_discrepancy(1)

    @unittest.skipUnless('fork' in multiprocessing.get_all_start_methods(), 'requires fork for recorded worker patches')
    def test_worker_pool_issues_failed_comparison_without_losing_other_lane(self):
        self.assert_native_discrepancy(2)

    def test_isolated_mode_discrepancy_preserves_earlier_comparisons(self):
        _, answer, report = self.run_recording('mode-fdldf')
        session = self.assert_failure(answer, report, lane='notes', side='native-1', stage='comparison',
                                      classification='harness', reason='FDLDF')
        self.assertEqual(session['availability']['native-1']['status'], 'complete')
        self.assertEqual(session['comparisons']['native']['steps'][-1]['status'], 'ok')
        self.assertEqual(session['comparisons']['zebra']['steps'][-1]['reference'], 'ok')
        self.assertGreaterEqual(session['comparisons']['native-2']['peakOverlappingTasks'], 2)

    def test_rebound_publication_reply_fails_the_actual_selector_comparison(self):
        _, answer, report = self.run_recording('publication')
        session = self.assert_failure(answer, report, lane='selection', side='selector', stage='comparison',
                                      classification='harness', reason='healthy-publication outcome')
        self.assertEqual((session['mode'], session['command']), ('serial', execution.forks.RETRY))
        for mode in ('serial', 'parallel', 'preactivation'):
            self.assertEqual(session['availability'][mode]['status'], 'complete')
        self.assertEqual(report['sessions']['notes']['native']['steps'][-1]['status'], 'ok')

    def test_empty_capture_directory_is_an_operational_interruption(self):
        _, answer, report = self.run_recording('interruption')
        session = self.assert_failure(answer, report, lane='notes', side='native', stage='capture',
                                      classification='operational', reason=INTERRUPTION)
        available = session['availability']['native']
        self.assertEqual(available['status'], 'partial')
        self.assertEqual(available['frames'], [])
        capture = self.out / 'sessions/notes/native'
        self.assertTrue(capture.is_dir())
        self.assertFalse((capture / 'result.json').exists())

    def test_producer_drift_is_unsealed_even_after_an_operational_interruption(self):
        args = self.enterContext(recorded_issue(self.bundle, self.out, change='program-drift'))
        with self.assertRaisesRegex(ValueError, 'producer changed during campaign'):
            campaign.issue(args)
        self.assert_integrity_failure()

    def test_corrupt_generation_is_unsealed(self):
        args = self.enterContext(recorded_issue(self.bundle, self.out))
        args.generated = self.out.with_name('test-products')
        _copy(self.bundle / 'core/products', args.generated, omit=('generation.json',))
        generation = load(self.bundle / 'core/products/generation.json')
        files.dump(args.generated / 'generation.json', dict(generation, witnesses={}))
        with self.assertRaisesRegex(ValueError, 'generator witness inventory'):
            campaign.issue(args)
        self.assert_integrity_failure()

    def assert_integrity_failure(self):
        report = load(self.out / 'report.json')
        self.assertEqual(report['status'], 'failed')
        self.assertEqual(report['failure']['classification'], 'integrity')
        self.assertFalse((self.out / 'manifest.json').exists())
