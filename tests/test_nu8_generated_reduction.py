import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from bonsai_session import ProtocolError
import nu8_generated_blocks as blocks
import nu8_generated_campaign as campaign
import nu8_generated_evidence as evidence
import nu8_generated_recipe as grammar
import nu8_generated_reduction as reduction
from nu8_acceptance_exact import exact
from nu8_acceptance_identity import dump, info
from review_transport import load

HISTORIES = Path(os.environ.get('NU8_GENERATED_HISTORIES', 'missing-generated-histories'))
WITNESSES = Path(os.environ.get('NU8_GENERATED_WITNESSES', 'missing-generated-witnesses'))
INPUTS = Path(os.environ.get('NU8_TRANSITION_INPUTS', 'missing-transition-inputs'))


def mutate(folder, index, change):
    """Refresh copied transport receipts, not an authenticated source manifest."""
    frame = folder / f'{index}.json'
    row = load(frame)
    change(row)
    raw = (json.dumps(row, separators=(',', ':')) + '\n').encode()
    frame.write_bytes(raw)
    stream = folder / 'stdout.jsonl'
    lines = stream.read_bytes().splitlines(keepends=True)
    lines[index] = raw
    stream.write_bytes(b''.join(lines))
    path = folder / ('run.json' if folder.name == 'zebra' else 'result.json')
    receipt = load(path)
    receipt['stdout'] = info(stream)
    if folder.name == 'zebra':
        receipt['records'][index]['response'] = info(frame)['sha256']
    path.write_text(json.dumps(receipt))


def wrong_callback(row, message='00' * 32):
    callback, = [e for e in row['operations'] if e['event'] == 'bonsai']
    callback['message'] = message


def wrong_identity(row):
    row['identity']['branch'] = 0
    row['identity']['transactions'][1]['removalBalance'] = 999


class ReductionControls(unittest.TestCase):
    def test_seed_only_not_an_original(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            dump(root / 'generation.json', {'seed': 3, 'choices': blocks.choices(3)})
            with self.assertRaisesRegex(ValueError, 'seed is not evidence'):
                grammar.consume(root, root)

    def test_sibling_partition_and_repair_are_separating_at_both_seed_limits(self):
        for seed in (0, 2**64 - 1):
            options = blocks.choices(seed)
            first, second = [blocks.payouts(100, options[x]) for x in ('first', 'second')]
            self.assertNotEqual(first, second)
            self.assertEqual(sum(int.from_bytes(x[:8], 'little') for x in first), 100)
            self.assertLess(sum(map(len, blocks.payouts(100, options['repair']))),
                            sum(map(len, blocks.payouts(100, options['spend']))))
        for seed in (-1, 2**64, False):
            with self.assertRaisesRegex(ValueError, 'uint64'):
                blocks.choices(seed)

    def test_unrelated_error_and_lost_distinction_never_count(self):
        def predicate(row):
            exact(row['stage'], 'verified', 'parse failure')
            exact(row['published'], True, 'continuation')
        good = {'stage': 'verified', 'published': True}
        with self.assertRaisesRegex(ValueError, 'parse failure'):
            reduction.distinguish('continuation', predicate, good, dict(good, stage='parse'))
        with self.assertRaisesRegex(ValueError, 'distinction lost'):
            reduction.distinguish('continuation', predicate, good, good)

    def test_progress_across_budget_loss_stage_shift_and_timeout(self):
        def lane(length):
            return {'id': 'mixed', 'profile': 'profile', 'origin': 'configured_checkpoint_origin',
                    'steps': [{'rawSha256': str(n)} for n in range(length)]}
        plan = {'lanes': [lane(8)], 'reduction': [lane(6), lane(4)]}

        def captured(current):
            witness = {'prerequisite': 'h601', 'size': [len(current['steps'])], 'site': [1, 'Pq', 0],
                       'referenceStage': 'transaction', 'reached': ['planned'], 'negative': 'rejected'}
            return reduction.failure(current, {'source': 'same'}, 'semantic', {'value': 'wrong'},
                                     family='continuation', witness=witness)

        initial = captured(plan['lanes'][0])
        def clean(name, current):
            return {'failure': captured(current), 'comparisons': {}}

        for budget in (0, 1, 2):
            report = reduction.reduce(plan, initial, clean, budget)
            self.assertEqual((report['status'], report['attempted'], report['accepted'], report['last']),
                             ('reproduced', budget, budget, ('reproduce', 'prune-actions', 'repair-payment')[budget]))
            self.assertEqual(report['unattempted'], list(reduction.PROPOSALS[budget:]))

        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / 'report.json'
            for fault, decision, reason in [('lost', 'rejected', 'healthy or no longer distinguishing'),
                                            ('earlier', 'rejected', 'changed target stage'),
                                            ('timeout', 'blocked', 'operational'),
                                            ('missing', 'blocked', 'unsupported')]:
                def invoke(name, current):
                    if name == 'reproduce':
                        return clean(name, current)
                    pending = load(path)
                    self.assertEqual((pending['status'], pending['running'], pending['last']),
                                     ('pending', 'prune-actions', 'reproduce'))
                    self.assertEqual(pending['experiments']['reproduce']['failure'], initial)
                    if fault == 'timeout':
                        raise ProtocolError('worker timeout')
                    if fault == 'missing':
                        raise FileNotFoundError('missing response')
                    issue = reduction.failure(current, {}, 'harness', {'changedStage': True, 'stage': 'codec'})
                    return {'failure': None if fault == 'lost' else issue, 'comparisons': {}}

                with self.subTest(fault=fault):
                    report = reduction.reduce(plan, initial, invoke, 2, progress=path)
                    self.assertEqual(load(path), report)
                    self.assertEqual((report['status'], report['last'], report['attempted'], report['accepted']),
                                     (decision, 'reproduce', 1, 0))
                    self.assertEqual((report['rejected'], report['blocked']),
                                     (int(decision == 'rejected'), int(decision == 'blocked')))
                    self.assertEqual(report['unattempted'], ['repair-payment'])
                    self.assertEqual(report['experiments']['prune-actions']['reason'], reason)
                    self.assertEqual(report['experiments']['reproduce']['failure'], initial)

        def unstable(name, current):
            return {'failure': dict(captured(current), observations={'value': 'changed'}), 'comparisons': {}}
        report = reduction.reduce(plan, initial, unstable, 2)
        self.assertEqual((report['status'], report['last'], report['attempted'], report['unattempted']),
                         ('nonreproducing', None, 0, list(reduction.PROPOSALS)))

    def test_partial_run_stops_and_records_unexecuted_work(self):
        lane = {'id': 'second', 'profile': 'profile', 'origin': 'configured_checkpoint_origin',
                'control': None, 'steps': [{'rawSha256': 'x'}]}
        record = {'programs': {}, 'source': {}, 'external': {}, 'reference': {'sha256': 'reference'},
                  'decision': 'current', 'contract': 'profile', 'lean': 'lean', 'rust': {}, 'jobs': 1}
        def interrupted(inputs, scenario, programs, mode, path):
            dump(path / '0.json', {'status': 'initialized'})
            (path / 'stdout.jsonl').write_text('{"status":"initialized"}\n')
            raise ProtocolError('worker timeout')

        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            issuer = campaign.Campaign(None, root, record, {}, generation={'signing': []})
            with patch.object(campaign.acceptance, 'run', interrupted):
                report = issuer.evaluate({'lanes': [lane], 'forks': {'forward': {}}}, 'run', 0)
            self.assertEqual((report['status'], report['failure']['classification']), ('failed', 'operational'))
            detail = report['failure']['observations']
            self.assertEqual(detail['diagnostics'][0]['reason'], 'worker timeout')
            self.assertEqual([x['status'] for x in detail['availability'].values()],
                             ['partial', 'unexecuted', 'unexecuted'])
            self.assertEqual(detail['availability']['native']['unobserved'], [1])
            self.assertIn('stdout.jsonl', detail['availability']['native']['members'])
            self.assertEqual(report['sessions']['second'], {})
            detached = campaign.Campaign(None, root, record, generation={'signing': []})
            self.assertEqual(detached.lane('second', lane)['failure'], report['failure'])

    def test_relocation_cannot_ignore_changed_missing_or_extra_raw_observations(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp) / 'issued'
            dump(root / 'producer.json', {'external': {'worker': 'original'}})
            (root / 'stdout.jsonl').write_bytes(b'{"status":"rejected"}\n')
            manifest = evidence.seal(root, 'reduce', 1)
            moved = root.rename(root.parent / 'moved')
            self.assertEqual(evidence.verify(moved, manifest)['budget'], 1)
            raw = moved / 'stdout.jsonl'
            raw.write_bytes(b'{"status":"accepted"}\n')
            with self.assertRaisesRegex(ValueError, 'changed observation'):
                evidence.verify(moved, manifest)
            raw.unlink()
            with self.assertRaisesRegex(ValueError, 'missing'):
                evidence.verify(moved, manifest)
            raw.write_bytes(b'{"status":"rejected"}\n')
            (moved / 'additional').touch()
            with self.assertRaisesRegex(ValueError, 'extra'):
                evidence.verify(moved, manifest)


@unittest.skipUnless((HISTORIES / 'plan.json').is_file(), 'retained generated histories unavailable')
class RetainedCampaignControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = load(HISTORIES / 'plan.json')
        cls.record = load(HISTORIES / 'producer.json')
        cls.mixed, = [s for s in cls.plan['lanes'] if s['id'] == 'mixed']

    def test_all_events_join_consuming_raw_attempts_and_publications(self):
        sessions = load(HISTORIES / 'report.json')['sessions']
        rows = []
        expected = {}
        publications = {}
        for lane in self.plan['lanes']:
            label = lane['id']
            rows.extend(campaign.events(HISTORIES, lane, sessions[label]['native']['steps'],
                                        source='retained', compiler=self.record['lean'], contract=self.record['contract']))
            for n in range(1, len(lane['steps']) + 1):
                reply = load(HISTORIES / 'sessions' / label / 'native' / f'{n}.json')
                publications[label, n] = reply['session'], reply['generation'], reply['status']
                for attempt in reply['attempts']:
                    if 'scope' not in attempt:
                        continue
                    scope = attempt['scope']
                    owner = scope['session'], scope['generation'], scope['fingerprint']
                    for family, sites in attempt.get('transparent', {}).items():
                        for site in sites:
                            key = family, site['occurrence'], site['index']
                            for ordinal, event in enumerate(site['events']):
                                expected[owner, 'transparent', key, ordinal] = n, event.get('accepted', event.get('result'))
                    for job in attempt.get('shielded', []):
                        request = job['request']
                        for ordinal, call in enumerate(job['response']['calls']):
                            key = request['pool'], int(request['scope']['ordinal']), call['role'], call['index']
                            expected[owner, 'shielded', key, ordinal] = n, call['accepted']

        self.assertEqual((len(expected), len(publications)), (93, 32))
        mixed_session = publications['mixed', 1][0]
        mixed = {n: set() for n in (3, 5, 6, 7, 8)}
        for row in rows:
            self.assertNotIn('generation', row)
            if row['stage'] == 'publication':
                self.assertNotIn('attemptGeneration', row)
                self.assertEqual(publications.pop((row['site'], row['step'])),
                                 (row['session'], row['publicationGeneration'], row['outcome']))
            else:
                self.assertNotIn('publicationGeneration', row)
                owner = row['session'], row['attemptGeneration'], row['rawSha256']
                self.assertEqual(expected.pop((owner, row['stage'], tuple(row['site']), row['ordinal'])),
                                 (row['step'], row['outcome']))
                if row['session'] == mixed_session and row['step'] in mixed:
                    mixed[row['step']].add(row['attemptGeneration'])
        self.assertEqual((expected, publications), ({}, {}))
        self.assertEqual(mixed, {3: {2}, 5: {4}, 6: {5}, 7: set(), 8: {7}})

    @unittest.skipUnless((INPUTS / 'Proofs').is_dir(), 'retained transition inputs unavailable')
    def test_nonchallenge_comparison_failure_is_classified_and_retains_all_sides(self):
        generation = load(HISTORIES / 'products/generation.json')
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            base = root / 'sessions/mixed'
            shutil.copytree(HISTORIES / 'sessions/mixed', base)
            reader = campaign.Campaign(INPUTS, root, self.record, generation=generation)
            self.assertIsNone(reader.lane('mixed', self.mixed)['failure'])

            def admit_copy():
                # Test the sealed descriptor boundary on a temporary one-lane
                # capture. It is not a new producer or a distributable run.
                report = reader.evaluate({'lanes': [self.mixed], 'forks': {}}, 'run', 0)
                report['scope'] = 'synthetic copied observations'
                reduction.checkpoint(root / 'report.json', report)
                pin = evidence.seal(root, 'run', 0)
                manifest = evidence.verify(root, pin)
                admitted = campaign._initial(root, manifest, reader.owner)
                self.assertEqual(admitted, report['failure'])
                with self.assertRaisesRegex(ValueError, 'challenge origin'):
                    campaign._initial(root, dict(manifest, challenge=admitted['obligation']), reader.owner)
                return report

            shutil.copyfile(HISTORIES / 'producer.json', root / 'producer.json')
            mutate(base / 'zebra', 5, wrong_callback)
            report = admit_copy()
            self.assertEqual(report['status'], 'failed')
            self.assertEqual(set(report['sessions']['mixed']), {'native', 'local', 'comparison', 'reference'})
            failure = report['failure']
            self.assertEqual((failure['classification'], failure['obligation'], failure['artificial']),
                             ('semantic', 'authorization', False))
            self.assertEqual(failure['witness']['callback']['message'], '00' * 32)
            self.assertEqual(failure['observations']['referenceCheck'], 'complete')
            self.assertEqual(failure['observations']['adjudication']['affected'], ['zebra'])

            shutil.copytree(HISTORIES / 'sessions/mixed/zebra', base / 'zebra', dirs_exist_ok=True)
            prior = load(base / 'native/4.json')['observed']['entries']
            for side in ('native', 'local'):
                mutate(base / side, 6, lambda row: row['observed'].update(entries=prior))
            (root / 'manifest.json').unlink()
            result = admit_copy()
            self.assertIn('reference', result['sessions']['mixed'])
            failure = result['failure']
            self.assertEqual((failure['classification'], failure['obligation'], failure['artificial']),
                             ('semantic', 'continuation', False))
            self.assertEqual(failure['observations']['referenceCheck'], 'complete')
            self.assertEqual(failure['observations']['adjudication']['affected'], ['native', 'local'])


@unittest.skipUnless((WITNESSES / 'plan.json').is_file() and (INPUTS / 'Proofs').is_dir(),
                     'retained generated witnesses or transition inputs unavailable')
class OrdinaryReductionControls(unittest.TestCase):
    """Synthetic observation mutations on copied retained sessions, not producer runs."""

    @classmethod
    def setUpClass(cls):
        # Prefer the independent reviewed sessions when supplied. The original
        # four-session witnesses use the same grammar but a different producer.
        initial = Path(os.environ.get('NU8_AUTHORIZATION_FAILURE', WITNESSES))
        reduced = Path(os.environ.get('NU8_AUTHORIZATION_REDUCED', WITNESSES))
        cls.plan = grammar.plan(INPUTS, initial / 'products')
        exact(cls.plan, load(reduced / 'plan.json'), 'same retained grammar')
        mixed, = [lane for lane in cls.plan['lanes'] if lane['id'] == 'mixed']
        cls.lanes = dict(zip(('initial', 'reproduce', *reduction.PROPOSALS),
                             (mixed, mixed, *cls.plan['reduction']), strict=True))
        cls.sources = {}
        cls.clean = {}
        cls.cases = {}
        for label, lane in cls.lanes.items():
            source = initial if label == 'initial' else reduced
            name = 'mixed' if label == 'initial' and source != WITNESSES else label
            reader = campaign.Campaign(INPUTS, source, load(source / 'producer.json'))
            cls.sources[label] = (reader, source / 'sessions' / name)
            cls.clean[label] = reader.lane(name, lane)
            exact(cls.clean[label]['failure'], None, label + ' clean lane')

    def experiment(self, label, lane, sides=(), fault=None):
        """Only reuse fully adjudicated results for the same immutable proposal and mutations."""
        self.assertEqual(lane, self.lanes[label])
        if not sides and fault is None:
            return self.clean[label]
        key = label, sides, fault
        if key in self.cases:
            return self.cases[key]
        source, original = self.sources[label]
        bad = reduction.target(lane)
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            out = root / 'sessions' / label
            shutil.copytree(original, out)
            if sides == ('zebra',):
                mutate(out / 'zebra', bad, wrong_callback)
            elif sides == ('alternate',):
                other = source.generation['signing'][5 if label == 'repair-payment' else 2]['request']['message']
                mutate(out / 'zebra', bad, lambda row: wrong_callback(row, other))
            else:
                for side in sides:
                    prior = load(out / side / f'{bad-1}.json')['observed']['entries']
                    mutate(out / side, bad + 1, lambda row: row['observed'].update(entries=prior))
            if callable(fault):
                mutate(out / 'zebra', bad, fault)
            elif fault == 'accepted-identity':
                mutate(out / 'zebra', bad + 1, wrong_identity)
            elif fault == 'reference-inventory':
                prior = load(out / 'zebra' / f'{bad-1}.json')['observed']['entries']
                mutate(out / 'zebra', bad + 1, lambda row: row['observed'].update(entries=prior))
            elif fault == 'operations':
                mutate(out / 'zebra', bad + 1, lambda row: row.update(operations=[]))
            elif fault == 'owner':
                mutate(out / 'zebra', bad + 1, lambda row: row.update(requestId='foreign-owner'))
            elif fault == 'backend':
                mutate(out / 'local', bad + 1, lambda row: row.update(height=999))
            elif fault == 'state':
                mutate(out / 'native', bad + 1, lambda row: row['observed'].update(fdldf=999))
            elif fault == 'signature':
                stale = source.generation['signing'][2]['signature']
                def substitute(row):
                    row['attempts'][0]['transparent']['pq'][0]['events'][0]['signature'] = stale
                mutate(out / 'native', bad, substitute)
            else:
                self.assertIsNone(fault)
            reader = campaign.Campaign(INPUTS, root, source.record, generation=source.generation)
            result = reader.lane(label, lane)
        self.cases[key] = result
        return result

    def initial(self, sides):
        return self.experiment('initial', self.lanes['initial'], sides)['failure']

    def semantic(self, failure, sides):
        self.assertEqual((failure['classification'], failure['artificial']), ('semantic', False))
        observations = failure['observations']
        self.assertEqual(observations['referenceCheck'], 'complete')
        relation = observations['adjudication']
        self.assertEqual(relation['affected'], list(sides))
        self.assertEqual(relation['healthySites'], [[0, 'Ironwood', 0], [1, 'Pq', 0]])
        expected = ('authorization', 'refusal.bonsai.message') if sides == ('zebra',) else (
            'continuation', 'observed.entries')
        self.assertEqual((failure['obligation'], relation['failed']), expected)

    def blocked(self, result, reason):
        failure = result['failure']
        self.assertIn(failure['classification'], ('harness', 'unsupported'))
        self.assertIn(reason, [item['reason'] for item in failure['observations']['diagnostics']])

    def test_rejected_identity_required_with_or_without_target(self):
        lane = self.lanes['initial']
        _, original = self.sources['initial']
        block = load(original / 'zebra' / f'{reduction.target(lane)}.json')['identity']
        self.assertEqual((block['branch'], block['transactions'][1]['removalBalance']), (1122054290, -2))
        for ordinal, field, value in ((None, 'branch', 0), (1, 'removalBalance', 999),
                                      (None, 'branch', None), (1, 'removalBalance', None),
                                      (None, 'branch', '1122054290'), (1, 'removalBalance', -2.0),
                                      (0, 'removalBalance', False)):
            def damage(row):
                identity = row['identity']
                target = identity if ordinal is None else identity['transactions'][ordinal]
                if value is None:
                    del target[field]
                else:
                    target[field] = value
            for sides in ((), ('zebra',), ('native', 'local')):
                with self.subTest(ordinal=ordinal, field=field, value=value, sides=sides):
                    result = self.experiment('initial', lane, sides, damage)
                    self.blocked(result, 'refusal decoded identity')
                    self.assertIsNone(result['failure']['witness'])
        self.blocked(self.experiment('initial', lane, fault='accepted-identity'),
                     'reference ordered transaction/authorization identity')

    def test_identity_loss_blocks_reproduction_and_each_dependent_proposal(self):
        for sides in (('zebra',), ('native', 'local')):
            initial = self.initial(sides)
            self.semantic(initial, sides)
            for damaged, last, accepted in (('reproduce', None, 0), ('prune-actions', 'reproduce', 0),
                                            ('repair-payment', 'prune-actions', 1)):
                with self.subTest(sides=sides, damaged=damaged):
                    def invoke(name, lane):
                        return self.experiment(name, lane, sides, wrong_identity if name == damaged else None)
                    report = reduction.reduce(self.plan, initial, invoke, 2)
                    experiment = report['experiments'][damaged]
                    self.blocked(experiment, 'refusal decoded identity')
                    self.assertEqual((report['status'], experiment['disposition']), ('blocked', 'blocked'))
                    self.assertEqual((report['last'], report['accepted'], report['rejected']), (last, accepted, 0))
                    self.assertEqual((report['attempted'], report['blocked']),
                                     (0, 0) if last is None else (accepted + 1, 1))

    def test_joint_inventory_is_unsupported_not_a_majority_vote(self):
        lane = self.lanes['initial']
        alone = self.experiment('initial', lane, fault='reference-inventory')['failure']
        self.assertEqual((alone['classification'], alone['obligation']), ('semantic', 'continuation'))
        self.assertEqual(alone['observations']['adjudication']['affected'], ['zebra'])
        for sides in (('native',), ('local',), ('native', 'local')):
            with self.subTest(sides=sides):
                result = self.experiment('initial', lane, sides, 'reference-inventory')
                self.blocked(result, 'unsupported joint candidate/reference inventory discrepancy')
                self.assertEqual(result['failure']['classification'], 'unsupported')
                self.assertIsNone(result['failure']['witness'])

    def test_inventory_each_backend_and_common_mode(self):
        for sides in (('native',), ('local',), ('native', 'local')):
            with self.subTest(sides=sides):
                initial = self.initial(sides)
                self.semantic(initial, sides)
                self.assertEqual(initial['observations']['adjudication']['backendInventoryAgreement'], len(sides) == 2)
                report = reduction.reduce(self.plan, initial, lambda n, lane: self.experiment(n, lane, sides), 2)
                self.assertEqual((report['status'], report['last'], report['accepted']),
                                 ('reproduced', 'repair-payment', 2))
                for result in report['experiments'].values():
                    self.semantic(result['failure'], sides)
                    self.assertEqual(set(result['comparisons']), {'native', 'local', 'comparison', 'reference'})

    def test_missing_healthy_evidence_never_earns_reduction_credit(self):
        for fault, reason in (('operations', 'missing or surplus operation site'), ('owner', 'h602 request scope')):
            self.blocked(self.experiment('initial', self.lanes['initial'], fault=fault), reason)
            for sides in (('zebra',), ('alternate',), ('native', 'local')):
                with self.subTest(sides=sides, fault=fault):
                    initial = self.initial(sides)
                    self.semantic(initial, ('zebra',) if sides == ('alternate',) else sides)
                    self.blocked(self.experiment('initial', self.lanes['initial'], sides, fault), reason)
                    for budget in (0, 2):
                        report = reduction.reduce(self.plan, initial,
                            lambda n, lane: self.experiment(n, lane, sides, fault), budget)
                        self.blocked(report['experiments']['reproduce'], reason)
                        self.assertEqual((report['status'], report['last'], report['attempted'], report['accepted']),
                                         ('blocked', None, 0, 0))
                    def later(name, lane):
                        return self.experiment(name, lane, sides, fault if name == 'repair-payment' else None)
                    report = reduction.reduce(self.plan, initial, later, 2)
                    self.blocked(report['experiments']['repair-payment'], reason)
                    self.assertEqual((report['last'], report['accepted'], report['attempted'], report['blocked']),
                                     ('prune-actions', 1, 2, 1))

    def test_backend_migration_and_unrelated_errors(self):
        initial = self.initial(('native',))
        def migrate(name, lane):
            return self.experiment(name, lane, ('native',) if name == 'reproduce' else ('local',))
        report = reduction.reduce(self.plan, initial, migrate, 2)
        self.assertEqual((report['last'], report['rejected']), ('reproduce', 1))
        self.assertEqual(report['experiments']['prune-actions']['reason'], 'different affected backend')
        for sides in (('native',), ('zebra',)):
            self.blocked(self.experiment('initial', self.lanes['initial'], sides, 'backend'), 'h602 lifecycle')
        # A second coordinate after the former early typed-inventory exit must still be checked.
        result = self.experiment('initial', self.lanes['initial'], ('native',), 'state')
        self.assertTrue(any(d['side'] == 'native' and d['reason'].startswith('FDLDF:')
                            for d in result['failure']['observations']['diagnostics']))

    def test_constant_callback_fresh_repair_and_lost_or_stale_target(self):
        sides = ('zebra',)
        initial = self.initial(sides)
        self.semantic(initial, sides)
        report = reduction.reduce(self.plan, initial, lambda n, lane: self.experiment(n, lane, sides), 2)
        self.assertEqual((report['last'], report['accepted']), ('repair-payment', 2))
        before, after = [report['experiments'][name]['failure'] for name in reduction.PROPOSALS]
        self.assertEqual(before['witness']['callback']['message'], after['witness']['callback']['message'])
        self.assertNotEqual(before['observations']['expected'], after['observations']['expected'])
        self.assertNotEqual(before['witness']['negative'], after['witness']['negative'])
        self.assertNotEqual(before['witness']['callback']['signature'], after['witness']['callback']['signature'])
        for fault, decision in (('signature', 'blocked'), (None, 'rejected')):
            def repair(name, lane):
                if name != 'repair-payment':
                    return self.experiment(name, lane, sides)
                return self.experiment(name, lane, sides, fault) if fault else self.experiment(name, lane)
            report = reduction.reduce(self.plan, initial, repair, 2)
            result = report['experiments']['repair-payment']
            self.assertEqual((report['last'], report['accepted'], result['disposition']),
                             ('prune-actions', 1, decision))
            if fault:
                self.blocked(result, grammar.WRONG + ' PQ trace')
            else:
                self.assertIsNone(result['failure'])
                self.assertEqual(result['reason'], 'healthy or no longer distinguishing')

    def test_stale_signed_repair_product(self):
        # setUpClass already consumed the complete, valid product set. Replace
        # the actual signing result, not a worker's report about that signature.
        with tempfile.TemporaryDirectory() as temp:
            products = Path(temp) / 'products'
            shutil.copytree(self.sources['initial'][0].out / 'products', products)
            path = products / 'generation.json'
            data = load(path)
            signing = data['signing']
            signing[5]['signature'] = signing[2]['signature']
            path.write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, 'invalid factory result'):
                grammar.consume(INPUTS, products)
            signing[5] = signing[2]
            path.write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, 'stale signing transcript'):
                grammar.consume(INPUTS, products)
