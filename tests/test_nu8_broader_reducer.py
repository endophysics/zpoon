"""Reducer lifecycle controls on recorded captures, not fresh validator runs."""
from functools import partial
from hashlib import sha256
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
import nu8_acceptance_stages as stages
import nu8_acceptance_trees as runtime
import nu8_generated_acceptance as acceptance
import nu8_generated_challenges as challenges
import nu8_generated_execution as execution
import nu8_generated_forks as forks
import nu8_generated_matrix as matrix
import nu8_generated_reduction as reduction
import nu8_transition_queries as queries
from observations import canonical_hash
from review_transport import load
from v7_digest_json import loads


class InternalCheckpoint(unittest.TestCase):
    def test_programming_error_propagates_after_finalizing_attempt(self):
        lane = dict(id='notes', steps=[], profile='configured', origin='retained')
        witness = dict(prerequisite='parent', site=[603], reached=['collected'], referenceStage='committed')
        initial = reduction.failure(lane, {}, 'semantic', {}, family='shielded', artificial=True, witness=witness)
        plan = dict(lanes=[lane], reduction=[lane])

        def invoke(label, _):
            if label == 'reproduce':
                return {'failure': initial, 'comparisons': {}}
            raise ValueError('unexpected reducer bug')

        with tempfile.TemporaryDirectory() as temp:
            progress = Path(temp) / 'report.json'
            with self.assertRaisesRegex(ValueError, 'unexpected reducer bug'):
                reduction.reduce(plan, initial, invoke, 1, progress=progress)
            persisted = load(progress)
        self.assertNotIn('running', persisted)
        self.assertEqual(persisted['status'], 'internal-error')
        self.assertEqual(persisted['last'], 'reproduce')
        self.assertEqual(persisted['attempted'], 1)
        self.assertEqual(persisted['accepted'], 0)
        self.assertEqual(persisted['experiments']['reproduce']['failure'], initial)
        self.assertEqual(persisted['experiments']['resign-payment']['internal']['classification'], 'internal')


BUNDLE = Path(os.environ.get('NU8_BRANCH_BUNDLE', 'missing-recorded-nu8-branch-bundle')).resolve()


def early(trace):
    # A header refusal cannot retain tree construction from a healthy retry.
    return {**{k: trace[k] for k in stages.BASE}, 'earlySource': trace['scope']['fingerprint'],
            'sapling': [], 'action': [], 'reason': 'header context', 'status': 'rejected',
            'stages': stages.MILESTONES[:2]}


def move_site(trace):
    orchard, = [r for r in trace['shielded'] if r['request']['pool'] == 'orchard']
    for row in orchard['response']['calls']:
        row['accepted'] = row['role'] != 'aggregateProof'


def earlier_job(value):
    """Relabel the retained healthy retry for its alternate, first invocation."""
    if isinstance(value, dict):
        return {k: (type(v)(int(v)-1) if k in ('job', 'treeJob', 'generation') else
                    v[:-1] + '3' if k == 'id' and type(v) is str and v.endswith(':4') else
                    earlier_job(v)) for k, v in value.items()}
    if isinstance(value, list):
        return [earlier_job(v) for v in value]
    return value


def advance_variant(folder, *, retry=False, other_site=False, healthy=False):
    dest = folder / 'intervention'
    index = 5 if retry else 4
    row = load(dest / f'{index}.json')
    before = load(dest / f'{index-1}.json')
    if healthy:
        row = load(dest / '5.json')
        row.update(attempts=earlier_job(row['attempts']), generation=before['generation'] + 1)
        row['issued'][0] = before['generation']
    elif other_site:
        move_site(row['attempts'][0])
    else:
        row.update(attempts=[early(row['attempts'][0])], status='rejected', reason='header context',
                   progress=0, **{k: before[k] for k in ('observed', 'height', 'issued')})
    (dest / f'{index}.json').write_bytes(acceptance.wire(row))
    stdout = dest / 'stdout.jsonl'
    stdout.write_bytes(b''.join((dest / f'{i}.json').read_bytes() for i in range(6)))
    result = load(dest / 'result.json')
    reduction.checkpoint(dest / 'result.json', dict(result, stdout=files.info(stdout)))
    if not retry:
        (folder / 'native-verdict.json').unlink()


def publication_retry_refusal(folder):
    dest = folder / 'replacement/serial'
    receipt = load(dest / 'receipt.json')
    position, = [i for i, row in enumerate(receipt['rows']) if row[0] == forks.RETRY]
    replies = (dest / 'replies.jsonl').read_bytes().splitlines(keepends=True)
    row = loads(replies[position])
    before = loads(replies[position-1])
    row.update(status='rejected', progress=1,
               **{k: before[k] for k in ('height', 'tip', 'work', 'state', 'issued', 'checked')})
    row['attempts'][-1] = early(row['attempts'][-1])
    replies[position] = acceptance.wire(row)
    (dest / 'replies.jsonl').write_bytes(b''.join(replies))
    receipt['rows'][position][2] = sha256(replies[position]).hexdigest()
    reduction.checkpoint(dest / 'receipt.json', receipt)


@unittest.skipUnless(all((BUNDLE / name / 'report.json').is_file() for name in ('shielded-reduced', 'publication-reduced'))
                     and (BUNDLE / 'histories/worker' / queries.SUPPLEMENT).is_file(),
                     'requires NU8_BRANCH_BUNDLE with recorded shielded/publication reductions and histories/worker')
class RecordedReducer(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inputs = BUNDLE / 'histories/worker'
        cls.prior = runtime.transcript(cls.inputs)
        cls.supplement = load(cls.inputs / queries.SUPPLEMENT)['answers']

    def reduce(self, family, mutate=None, *, reproduction=False, capture_stop=False, readback=False):
        source = BUNDLE / (family + '-reduced')
        record = load(source / 'producer.json')
        plan = load(source / 'plan.json')
        prior = load(source / 'report.json')
        initial = prior['initial']
        extra = self.supplement + load(source / 'primitives.json')['answers']
        transcript = self.prior + extra
        originals = execution._originals(plan)
        proposal = matrix.REPAIRS[family]
        label = 'reproduce' if reproduction else proposal
        reduction_plan = dict(plan, lanes=[dict(plan['lanes'][0], variant='fault')],
                              reduction=[dict(plan['lanes'][int(family == 'shielded')], variant='fault-reduced')])
        # Clean session results are retained comparison fixtures. The reducer
        # invokes the real intervention evaluator, including its capture reader.
        def clean(run, records, name, lane, *, serial_only=False):
            return prior['experiments'][name.partition('/')[0]]['comparisons']['clean'][lane['id']]

        with tempfile.TemporaryDirectory() as temp:
            out = Path(temp)
            progress = out / 'report.json'
            run = SimpleNamespace(inputs=self.inputs, out=out, challenge=family, owner=initial['identity'],
                                  ids=record['programs'], record=record, programs=None)
            for name in ('reproduce', proposal):
                captured = source / 'sessions' / name
                folder = out / 'sessions' / name
                folder.mkdir(parents=True)
                for member in captured.iterdir():
                    if member.is_dir() and member.name not in ('intervention', 'replacement'):
                        # Read-only clean frames; the test does not write here.
                        (folder / member.name).symlink_to(member, target_is_directory=True)
                    elif name != label or not capture_stop:
                        if member.is_dir():
                            shutil.copytree(member, folder / member.name)
                        else:
                            shutil.copyfile(member, folder / member.name)
            if mutate:
                mutate(out / 'sessions' / label)
            invoked = []

            def invoke(name, lane):
                invoked.append(name)
                if name == 'reproduce' and label != name and (mutate or capture_stop):
                    # No fresh reproduction is claimed by this driver fixture.
                    result = prior['experiments'][name]
                    return {k: result[k] for k in ('failure', 'comparisons')}
                actual = partial(challenges.exercise, run, plan, originals, extra, transcript, name, lane)
                if not capture_stop or name != label:
                    return actual()
                runner = acceptance if family == 'shielded' else forks
                programs = {k: Path(v['path']) for k, v in run.ids.items()}
                with patch.object(runner, 'run', side_effect=OSError('recorded control: provider unavailable')), \
                     patch.object(run, 'programs', programs):
                    return actual()

            with patch.object(execution, '_session', side_effect=clean):
                result = reduction.reduce(reduction_plan, initial, invoke, 1, progress=progress)
                self.assertEqual(canonical_hash(load(progress)), canonical_hash(result))
                self.assertNotIn('running', result)
                if readback:
                    # The detached evaluator must reconstruct the persisted
                    # result, including a real provider-stop receipt if present.
                    retained = partial(challenges.exercise, run, plan, originals, extra, transcript)
                    replayed = reduction.reduce(reduction_plan, initial, retained, 1)
                    self.assertEqual(canonical_hash(replayed), canonical_hash(load(progress)))
        return result, prior, invoked

    def check_outcome(self, report, family, decision, reason, *, reproduction=False, classification=None, stage=None):
        label = 'reproduce' if reproduction else matrix.REPAIRS[family]
        experiment = report['experiments'][label]
        self.assertEqual(report['status'], 'nonreproducing' if reproduction and decision == 'rejected' else decision)
        self.assertEqual(report['last'], None if reproduction else 'reproduce')
        self.assertEqual(report['attempted'], int(not reproduction))
        self.assertEqual(report['accepted'], 0)
        self.assertEqual(report[decision], int(not reproduction))
        self.assertEqual(experiment['disposition'], decision)
        if decision == 'rejected':
            self.assertIsNone(experiment['failure'])
            self.assertEqual(experiment['reason'], reason)
            self.assertEqual(experiment['nonmatching']['classification'], 'nonmatching')
        else:
            failure = experiment['failure']
            self.assertEqual(failure['classification'], classification)
            self.assertIsNone(failure['witness'])
            self.assertIn(reason, failure['observations']['reason'])
            self.assertEqual(failure['observations']['stage'], stage)

    def test_successful_reproductions_and_proposals_keep_the_retained_contract(self):
        for family in ('shielded', 'publication'):
            with self.subTest(family=family):
                report, retained, invoked = self.reduce(family)
                self.assertEqual(canonical_hash(report),
                                 canonical_hash({k: v for k, v in retained.items() if k != 'inputManifest'}))
                self.assertEqual(invoked, ['reproduce', matrix.REPAIRS[family]])

    def test_wrong_job_is_blocked_harness_evidence_for_both_families(self):
        def wrong_job(folder):
            path = folder / 'native-verdict.json'
            receipt = load(path)
            receipt['request']['scope']['job'] = str(int(receipt['request']['scope']['job']) + 1)
            reduction.checkpoint(path, receipt)

        for family in ('shielded', 'publication'):
            with self.subTest(family=family):
                report, _, _ = self.reduce(family, wrong_job, readback=family == 'shielded')
                self.check_outcome(report, family, 'blocked', 'missing associated intervention',
                                   classification='harness', stage='association')

    def test_malformed_receipt_blocks_fresh_reproduction_without_using_budget(self):
        def malformed(folder):
            (folder / 'native-verdict.json').write_text('{')

        family = 'publication'
        report, _, invoked = self.reduce(family, malformed, reproduction=True)
        self.check_outcome(report, family, 'blocked', 'Expecting', reproduction=True,
                           classification='harness', stage='association')
        self.assertEqual(report['unattempted'], [matrix.REPAIRS[family]])
        self.assertEqual(invoked, ['reproduce'])

    def test_changed_stage_does_not_reproduce_or_consume_proposal_budget(self):
        report, _, invoked = self.reduce('shielded', advance_variant, reproduction=True, readback=True)
        self.check_outcome(report, 'shielded', 'rejected', 'changed target stage', reproduction=True)
        self.assertEqual(report['unattempted'], ['resign-payment'])
        self.assertEqual(invoked, ['reproduce'])

    def test_healthy_target_is_nonmatching(self):
        report, _, _ = self.reduce('shielded', partial(advance_variant, healthy=True))
        self.check_outcome(report, 'shielded', 'rejected', 'healthy instead of controlled failure')

    def test_missing_healthy_retry_is_nonmatching_for_both_families(self):
        for family, mutate in (('shielded', partial(advance_variant, retry=True)),
                               ('publication', publication_retry_refusal)):
            with self.subTest(family=family):
                report, _, _ = self.reduce(family, mutate)
                self.check_outcome(report, family, 'rejected', 'lost healthy continuation')

    def test_well_bound_different_provider_site_is_not_the_controlled_target(self):
        report, _, _ = self.reduce('shielded', partial(advance_variant, other_site=True))
        self.check_outcome(report, 'shielded', 'rejected', 'lost target site')

    def test_provider_stop_receipt_is_operational_for_both_families(self):
        for family in ('shielded', 'publication'):
            with self.subTest(family=family):
                report, _, _ = self.reduce(family, capture_stop=True, readback=family == 'publication')
                self.check_outcome(report, family, 'blocked', 'provider unavailable',
                                   classification='operational', stage='capture')


if __name__ == '__main__':
    unittest.main()
