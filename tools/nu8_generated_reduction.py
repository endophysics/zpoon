"""Reduce only a checked violation with an invariant origin and failure site."""
from dataclasses import dataclass
import os
from pathlib import Path
import subprocess
from typing import Literal

from bonsai_session import ProtocolError
from nu8_acceptance_exact import exact
import nu8_acceptance_identity as files
import nu8_acceptance_projection as projection
import nu8_generated_recipe as grammar
import nu8_generated_matrix as matrix
import nu8_transition_operations as operations
from nu8_reports import array, canonical_sha, identical, logical_file
from observations import canonical_hash
from review_transport import archive_files, load, require

TARGETS = {'continuation': 'typed UTXOs', 'authorization': 'refusal callback binding', **matrix.TARGETS}
PROPOSALS = ('prune-actions', 'repair-payment')


class JointInventory(ValueError):
    """Candidate and reference disputes together are not a reducible property."""


class ObservationFailure(ValueError):
    """A supported failure of capture, evidence association or comparison."""

    def __init__(self, detail):
        super().__init__(detail)
        self.detail = detail

    def __str__(self):
        return self.detail['reason']


OPERATIONAL = (ProtocolError, OSError, subprocess.SubprocessError)
UNSUPPORTED = (KeyError, IndexError, TypeError, FileNotFoundError, JointInventory)
OBSERVATION_ERRORS = (*OPERATIONAL, *UNSUPPORTED, ValueError)


@dataclass(frozen=True)
class Failure:
    classification: Literal['semantic', 'harness', 'unsupported', 'operational']
    obligation: str
    predicate: str | None
    identity: dict
    profile: str
    origin: str
    lane: str
    originals: list
    observations: dict
    artificial: bool = False
    witness: dict | None = None


def identity(record, challenge=None):
    # Exclude run-local paths, timings, concurrency and argv, not the binaries.
    backends = ['native'] if challenge in matrix.TARGETS else ['native', 'local']
    return {'programs': {k: v['sha256'] for k, v in record['programs'].items()},
            'backends': backends, 'source': canonical_hash(record['source']),
            'external': canonical_hash(record['external']), 'reference': record['reference']['sha256'],
            'decision': record['decision'], 'contract': record['contract'], 'lean': record['lean'], 'rust': record['rust']}


def failure(lane, owner, category, observations, *, family=None, artificial=False, witness=None):
    return vars(Failure(category, family or lane['id'], TARGETS.get(family), owner, lane['profile'], lane['origin'],
                        canonical_hash(lane), [s.get('rawSha256') for s in lane['steps']], observations,
                        artificial, witness))


def diagnostic(side, exc):
    category = ('unsupported' if isinstance(exc, UNSUPPORTED) else
                'operational' if isinstance(exc, OPERATIONAL) else 'harness')
    reason = str(exc)
    if isinstance(exc, FileNotFoundError) and exc.filename is not None:
        reason = f'{Path(exc.filename).name}: {exc.strerror}'
    return {'side': side, 'classification': category, 'type': type(exc).__name__, 'reason': reason[:512]}


def available(folder, lane, stopped=None, *, sides=('native', 'local', 'zebra')):
    """Count captured frames, not planned requests or guessed worker progress."""
    result = {}
    for side in sides:
        path = folder / side
        members = sorted(archive_files(path)) if path.is_dir() else []
        receipt = 'run.json' if side == 'zebra' else 'result.json'
        frames = [n for n in range(len(lane['steps']) + 1) if f'{n}.json' in members]
        state = 'complete' if receipt in members else 'partial' if members or side == stopped else 'unexecuted'
        result[side] = {'status': state, 'members': members, 'frames': frames,
                        'unobserved': [n for n in range(len(lane['steps']) + 1) if n not in frames]}
    return result


def size(lane):
    raws = [bytes.fromhex(s['frame']['sourceHex']) for s in lane['steps'] if s['frame']]
    return [len(lane['steps']), sum(raw[1487] for raw in raws), sum(map(len, raws)),
            sum(grammar.t.stamp(raw) for raw in raws)]


def target(lane):
    bad, = [i for i, step in enumerate(lane['steps'], 1) if step['case'] == grammar.WRONG]
    return bad


def distinguish(label, compare, clean, poisoned):
    compare(clean)
    try:
        compare(poisoned)
    except ValueError as exc:
        if str(exc) != label:
            raise
        return label
    raise ValueError('artificial distinction lost: ' + label)


class Probe:
    """Only the two named comparisons at their required occurrences can signal a target."""
    def __init__(self, lane, folder, generation, challenge):
        self.bad = target(lane)
        self.good = self.bad + 1
        self.projected = None
        self.disputed = {}
        self.backend_difference = False
        self.folder = folder
        self.challenge = challenge
        self.repaired = lane['steps'][self.bad]['product'] == 'repair'
        self.healthy, self.wrong = generation['signing'][4:6] if self.repaired else generation['signing'][1:3]
        self.violation = None

    def inventory(self, mode, index, entries, projected):
        """Only called on a typed mismatch after all other child checks passed."""
        exact(index, self.good, 'continuation occurrence')
        require(array(entries), 'malformed continuation inventory')
        if self.projected is None:
            self.projected = projected
        else:
            projection._check_inventory('backend source projections', projected, self.projected)
        self.disputed[mode] = entries

    def backend_pair(self, native, local):
        for mode, entries in (('native', native), ('local', local)):
            if mode in self.disputed:
                exact(entries, self.disputed[mode], mode + ' disputed inventory receipt')
            else:
                projection._check_inventory(mode + ' projected inventory', entries, self.projected)
        self.backend_difference = not identical(native, local)

    def continuation(self, candidate, reference):
        """Give later checks the independently derived coins, never the disputed list."""
        expected = self.projected if self.disputed else candidate['observed']['entries']
        reported = reference['observed']['entries']
        require(type(reported) is list, 'malformed reference inventory')
        try:
            projection._check_inventory('typed UTXOs', reported, expected)
        except ValueError:
            if self.disputed:
                raise JointInventory('unsupported joint candidate/reference inventory discrepancy') from None
            # Both candidate readers independently checked this projection.
            # Installed queries still have to corroborate it.
            self.inventory('zebra', self.good, reported, expected)
            reference = dict(reference, observed=dict(reference['observed'], entries=expected))
        if self.disputed:
            require(self.violation is None, 'multiple target discrepancies')
            if 'native' in self.disputed:
                candidate = dict(candidate, observed=dict(candidate['observed'], entries=expected))
            self.violation = ('continuation', False, next(iter(self.disputed.values())))
        return candidate, reference

    def _authorization(self, compare, row):
        site = operations.grouped(row).get((1, 'Pq', 0), ())
        calls = [e for e in site if e['event'] == 'bonsai']
        required = self.healthy['request']['message']
        if len(calls) != 1 or calls[0]['message'] == required:
            return compare(row)
        # Isolate exactly one field. The independent refusal reader still
        # binds the factory message to this occurrence's bytes and spent coins,
        # and verifies every other callback, context, cache and failed verdict.
        callback, = calls
        require(type(callback['message']) is str and len(callback['message']) == 64 and
                len(bytes.fromhex(callback['message'])) == 32, 'malformed callback message')
        checked = [dict(e, message=required) if e is callback else e for e in row['operations']]
        compare(dict(row, operations=checked))
        self.violation = ('authorization', False, row)
        return operations.grouped(row)

    def __call__(self, family, index, compare, observed):
        exact(index, self.bad + int(family == 'continuation'), 'target occurrence')
        if self.challenge is None and family == 'authorization':
            return self._authorization(compare, observed)
        result = compare(observed)
        if family == self.challenge:
            if family == 'continuation':
                pre = logical_file(self.folder / 'native' / f'{self.bad-1}.json')['observed']
                altered = dict(observed, entries=pre['entries'])
            else:
                other = self.wrong['request']['message']
                altered = dict(observed, operations=[dict(e, message=other) if e['event'] == 'bonsai' else e
                                                      for e in observed['operations']])
            # The original comparison passed. The copy must fail *that* relation,
            # not any earlier check. Only a complete clean lane can credit it.
            try:
                compare(altered)
            except ValueError as exc:
                if str(exc) != TARGETS[family]:
                    raise
                self.violation = (family, True, altered)
        return result

    def changed_stage(self):
        for side in ('native', 'local', 'zebra'):
            read = load if side == 'zebra' else logical_file
            failed, healthy = (read(self.folder / side / f'{i}.json') for i in (self.bad, self.bad + 1))
            if failed['status'] != 'rejected' or healthy['status'] != 'ok':
                return True
            if side == 'zebra':
                if failed['stage'] != 'transaction' or 'PqNullFail' not in failed['error']:
                    return True
            elif failed['reason'] != 'pqScript':
                return True
        return False

    def describe(self, lane, owner, results):
        family, artificial, disputed = self.violation
        bad, good = self.bad, self.bad + 1
        require(not self.changed_stage(), 'changed target stage')
        product = 'repair' if self.repaired else 'spend'
        steps = lane['steps']
        exact([(s['case'], s['product']) for s in steps[bad-1:good]],
              [(grammar.WRONG, product + '-wrong'), ('h602', product)], 'repair dependencies')
        native, zebra = self.folder / 'native', self.folder / 'zebra'
        before, rejected, after = (logical_file(native / f'{i}.json') for i in (bad-1, bad, good))
        failed, committed = [load(zebra / f'{i}.json') for i in (bad, good)]
        exact([(r['status'], r['height'], r['reason']) for r in (before, rejected, after)],
              [('ok', 601, ''), ('rejected', 601, 'pqScript'), ('ok', 602, '')], 'target path')
        exact(rejected['observed'], before['observed'], 'rejection not atomic')
        exact([failed['status'], failed['stage'], committed['status'], committed['sha256'], committed['receivedAt']],
              ['rejected', 'transaction', 'ok', steps[bad]['rawSha256'], steps[bad]['frame']['receivedAt']],
              'target reference stage')
        attempt, = rejected['attempts']
        site, = attempt['transparent']['pq']
        positive, = after['attempts'][0]['transparent']['pq']
        message = self.healthy['request']['message']
        for row, receipt, accepted in ((site, self.wrong, False), (positive, self.healthy, True)):
            event, = row['events']
            exact([row['occurrence'], row['index'], row['message'], event['key'], event['signature'], event['accepted']],
                  [1, 0, message, receipt['key'], receipt['signature'], accepted], 'wrong target or stale signature')
        observed = disputed if family == 'authorization' else failed
        script = operations.grouped(observed)[1, 'Pq', 0]
        callback, = [e for e in script if e['event'] == 'bonsai']
        expected = operations.callbacks('Pq', site)[-1]
        exact({k: callback[k] for k in expected if k != 'message'},
              {k: v for k, v in expected.items() if k != 'message'}, 'changed callback rather than message')
        exact(script[-1].get('result'), 'failed', 'missing failed target')
        require(len(bytes.fromhex(callback['message'])) == 32, 'malformed callback message')
        if family == 'continuation':
            actual = disputed['entries'] if artificial else disputed
            required = committed['observed']['entries'] if artificial else self.projected
        else:
            actual, required = callback['message'], message
        got_digest, want_digest = (canonical_sha(v, lf=False) for v in (actual, required))
        require(got_digest != want_digest, 'lost distinction')
        # Raw observations stay in their original streams. Stable comparison
        # identities exclude session randomness and scheduling of cancelled jobs.
        evidence = {'expected': want_digest, 'observed': got_digest,
                    'candidate': canonical_sha(after['observed'], lf=False),
                    'reference': canonical_hash(committed['observed']),
                    'nativeSite': canonical_sha(site, lf=False), 'positiveSite': canonical_sha(positive, lf=False),
                    'rawCallback': next(e for e in failed['operations'] if e['event'] == 'bonsai'),
                    'referenceCheck': 'complete',
                    'injection': ('publication.entries' if family == 'continuation' else 'refusal.bonsai.message')
                                 if artificial else None}
        if not artificial:
            positive = results['reference']['steps'][good]['projection']['consumed']
            evidence['adjudication'] = {
                'affected': list(self.disputed) if self.disputed else ['zebra'],
                'failed': 'observed.entries' if family == 'continuation' else 'refusal.bonsai.message',
                'reported': {mode: canonical_sha(entries, lf=False) for mode, entries in self.disputed.items()}
                            if self.disputed else {'zebra': evidence['observed']},
                'backendInventoryAgreement': not self.backend_difference,
                'passed': ['native and local source projections except the named relation',
                           'backend pairing outside the named relation', 'failed PQ site and nonpublication',
                           'reference request ownership, installed queries and healthy transition'],
                'healthyRequest': committed['requestId'], 'healthySites': [row['site'] for row in positive]}
        witness = {'prerequisite': canonical_hash(before['observed']), 'size': size(lane), 'bad': bad,
                   'continuation': good, 'callback': callback, 'alternateMessage': self.wrong['request']['message'],
                   'generation': attempt['generation'], 'site': [1, 'Pq', 0, 'bonsai'],
                   'reached': [a['attempts'][0]['stages'] for a in (before, rejected, after)],
                   'referenceStage': failed['stage'], 'negative': steps[bad-1]['rawSha256'],
                   'healthy': steps[bad]['rawSha256']}
        return failure(lane, owner, 'semantic', evidence, family=family, artificial=artificial, witness=witness)


def disposition(initial, previous, current, reproduction):
    if current is None:
        return 'rejected', 'healthy or no longer distinguishing'
    if current['classification'] != 'semantic':
        if current['classification'] == 'harness' and current['observations'].get('changedStage') is True:
            return 'rejected', 'changed target stage'
        return 'blocked', current['classification']
    if any(current[k] != initial[k] for k in ('identity', 'origin', 'profile')):
        return 'blocked', 'different producer, prerequisite or domain'
    if any(current[k] != initial[k] for k in ('obligation', 'predicate', 'artificial')):
        return 'rejected', 'different property'
    if (initial['observations'].get('adjudication', {}).get('affected') !=
            current['observations'].get('adjudication', {}).get('affected')):
        return 'rejected', 'different affected backend'
    before, after = previous['witness'], current['witness']
    if any(before[k] != after[k] for k in ('prerequisite', 'site', 'reached', 'referenceStage')):
        return 'rejected', 'different prestate, stage or occurrence'
    if reproduction:
        if current != initial:
            return 'rejected', 'unstable original observations'
        return 'reproduced', 'same original distinction'
    if after['size'] >= before['size']:
        return 'rejected', 'nondecreasing proposal'
    if initial['obligation'] in matrix.TARGETS:
        if any(before[k] != after[k] for k in ('parent', 'published', 'key')):
            return 'rejected', 'changed target ownership or publication'
        if initial['obligation'] == 'publication':
            if any(before[k] != after[k] for k in ('replacement', 'negative', 'message', 'signature', 'continuation')):
                return 'rejected', 'lost private fault or retry'
        elif any(before[k] == after[k] for k in ('negative', 'message', 'signature', 'continuation')):
            return 'rejected', 'stale signed payment repair'
        return 'accepted', 'same associated provider failure and healthy retry, strictly smaller'
    if after['negative'] != before['negative']:
        # The reported message can be consistently wrong. Freshness concerns
        # the signed pair and the required message, never that disputed output.
        def signing(record):
            w, obs = record['witness'], record['observations']
            required = obs['expected'] if record['obligation'] == 'authorization' else w['callback']['message']
            return (w['healthy'], required, w['alternateMessage'], w['callback']['signature'],
                    obs['nativeSite'], obs['positiveSite'])
        if any(a == b for a, b in zip(signing(previous), signing(current), strict=True)):
            return 'rejected', 'stale repair'
    return 'accepted', 'same target, strictly smaller'


def _experiment(lane, owner, invoke, name):
    try:
        return invoke(name, lane)
    except ObservationFailure as exc:
        error = exc.detail
    except OPERATIONAL as exc:
        error = dict(diagnostic('session', exc), stage='capture')
    return {'failure': failure(lane, owner, error['classification'], error), 'comparisons': {}}


def checkpoint(path, report):
    pending = path.with_suffix('.pending')
    files.dump(pending, report)
    os.replace(pending, path)


def reduce(plan, initial, invoke, budget, *, progress=None):
    """A budget counts proposed changes, never the required fresh reproduction."""
    broad = initial['obligation'] in matrix.TARGETS
    if broad:
        original, = plan['lanes']
        transformations = (matrix.REPAIRS[initial['obligation']],)
    else:
        original, = [lane for lane in plan['lanes'] if lane['id'] == 'mixed']
        transformations = PROPOSALS
    exact(canonical_hash(original), initial['lane'], 'failure lane identity')
    require(initial['classification'] == 'semantic' and initial['predicate'] == TARGETS[initial['obligation']],
            'not a supported semantic failure')
    proposals = list(zip(transformations, plan['reduction'], strict=True))
    report = {'status': 'pending', 'initial': initial, 'experiments': {}, 'last': None,
              'attempted': 0, 'accepted': 0, 'rejected': 0, 'blocked': 0, 'budget': budget,
              'unattempted': list(transformations), 'order': ['commands', 'transaction occurrences', 'original bytes', 'header seconds'],
              'limit': ('fixed H0-602, H603 intervention and healthy retry; one bounded proposal, no global minimum'
                        if broad else 'fixed H0-599; H600, H601, failed H602, healthy H602 required; no global minimum')}
    previous = initial
    for name, lane in [('reproduce', original), *proposals[:budget]]:
        reproduction = name == 'reproduce'
        report.update(status='pending', running=name)
        if not reproduction:
            report['attempted'] += 1
            report['unattempted'].remove(name)
        if progress:
            checkpoint(progress, report)
        try:
            experiment = _experiment(lane, initial['identity'], invoke, name)
            current = experiment['failure']
            decision, reason = disposition(initial, previous, current, reproduction)
            if current is None and 'nonmatching' in experiment:
                reason = experiment['nonmatching']['reason']
        except Exception as exc:
            # A programming fault is not an experiment outcome. Clear the
            # running claim before propagating it, without superseding last.
            error = dict(diagnostic('reducer', exc), classification='internal', stage='experiment')
            report['experiments'][name] = {'failure': None, 'comparisons': {}, 'internal': error,
                                           'disposition': 'internal-error', 'reason': error['reason']}
            del report['running']
            report['status'] = 'internal-error'
            if progress:
                checkpoint(progress, report)
            raise
        report['experiments'][name] = dict(experiment, disposition=decision, reason=reason)
        del report['running']
        if not reproduction:
            report[decision] += 1
        if decision in ('reproduced', 'accepted'):
            previous = current
            report.update(last=name, status='reproduced')
        else:
            report['status'] = 'nonreproducing' if reproduction and decision == 'rejected' else decision
        if progress:
            checkpoint(progress, report)
        # The repaired payment is a child of the pruned lane, not an
        # independent proposal against the original session.
        if decision in ('blocked', 'rejected'):
            break
    return report
