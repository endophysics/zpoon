"""Faults are delivered to the real collectors, never overlaid on observed states."""
from contextlib import contextmanager
from dataclasses import replace
from functools import partial
import os
from pathlib import Path

from bonsai_state import compare as compare_nonce
from nu8_acceptance_exact import exact
import nu8_acceptance_identity as files
import nu8_acceptance_stages as stages
import nu8_acceptance_trees as runtime
import nu8_generated_acceptance as acceptance
import nu8_generated_execution as execution
import nu8_generated_forks as forks
from nu8_generated_selection import bound_reply
import nu8_generated_intervention as control
import nu8_generated_reduction as reduction
import nu8_generated_state as state
from nu8_reports import canonical_sha, captured, logical_file, report_file
from review_transport import load, require

SITE = (1, 'orchard', 'binding', None)
REFUSAL_PHASE = {'funding': 1, 'header context': 2, 'pqScript': 3, 'sigops': 3, forks.FAIL: 4}


@contextmanager
def _observation(side, stage):
    """Turn errors at established evidence readers into a typed outcome."""
    try:
        yield
    except reduction.ObservationFailure:
        raise
    except reduction.OBSERVATION_ERRORS as exc:
        raise reduction.ObservationFailure(dict(reduction.diagnostic(side, exc), stage=stage)) from exc


class _Nonmatching(Exception):
    """A bound result that does not exhibit the controlled property."""

    def __init__(self, side, stage, reason):
        self.detail = {'classification': 'nonmatching', 'side': side, 'stage': stage, 'reason': reason}


@contextmanager
def _intervention(run, folder, job):
    trusted = Path(control.__file__).resolve()
    values = {'NU8_VERIFIER':run.ids['shielded']['path'], 'NU8_VERDICT_JOB':str(job),
              'NU8_VERDICT_RECEIPT':str(folder/'native-verdict.json')}
    if run.programs:
        with _observation('native', 'intervention'):
            require(not set(values).intersection(os.environ), 'preexisting control environment')
            files.dump(folder/'control.json', {'wrapper':str(trusted), 'job':job, 'provider':run.ids['shielded']})
        os.environ.update(values)
    try:
        with _observation('native', 'association'):
            record = load(folder/'control.json')
            exact(record, {'wrapper':record['wrapper'], 'job':job, 'provider':run.ids['shielded']}, 'fault target')
            require(Path(record['wrapper']).name == trusted.name, 'unexpected intervention tool')
            ids = dict(run.ids, shielded=dict(path=record['wrapper'], **files.info(trusted)))
        yield (dict(run.programs, shielded=trusted) if run.programs else None), ids
    finally:
        if run.programs:
            for k in values:
                del os.environ[k]


def _receipt(folder, job, attempt):
    with _observation('native', 'association'):
        native = load(folder/'native-verdict.json')
        require(type(native) is dict and type(native.get('request')) is dict, 'malformed intervention receipt')
        require(control.intervene(native, job), 'missing associated intervention')
        row, = [r for r in attempt['shielded'] if r['request']['pool'] == 'orchard']
        exact(row, {'request':native['request'], 'response':native}, 'intervention reached actual collector')
        call, = [c for c in native['calls'] if not c['accepted']]
        return call['args']


def _refusal_site(attempt, clean, session, clean_session, generation, tree_job, clock):
    """Compare reached work against the checked healthy attempt for these same bytes.

    Losing the predicate need not prove the new refusal is justified. It does
    require a bound trace at a recognized stage, with no fabricated work after it.
    """
    reason = attempt['reason']
    phase = REFUSAL_PHASE.get(reason)
    require(phase is not None, 'unsupported refusal stage')
    exact(attempt['stages'], stages.MILESTONES[:phase], 'refusal stage trace')
    exact([attempt['status'], attempt['generation'], attempt['treeJob'], attempt['receivedAt'],
           attempt['sapling'], attempt['action']], ['rejected', generation, tree_job, clock, [], []],
          'refusal attempt ownership and stage')
    fields = stages.BASE | {'reason'}
    site = None
    jobs = (clean['generation'], generation, clean['treeJob'], tree_job)

    def compare(a, b, path):
        compare_nonce(a, b, session, clean_session, path, jobs)
    if phase < 3:
        fields.add('earlySource')
        exact(attempt['earlySource'], clean['scope']['fingerprint'], 'early refusal source')
    else:
        fields.update({'equihash', *stages.PLANNED})
    if phase == 4:
        fields.update(('shielded', 'recovery'))
        failures = []
        for i, (row, old) in enumerate(zip(attempt['shielded'], clean['shielded'], strict=True)):
            request, response = row['request'], row['response']
            origin = ('shielded', i)
            compare({k: v for k, v in row.items() if k != 'response'},
                    {k: v for k, v in old.items() if k != 'response'}, origin)
            compare({k: v for k, v in response.items() if k != 'calls'},
                    {k: v for k, v in old['response'].items() if k != 'calls'}, origin + ('response',))
            for j, (call, previous) in enumerate(zip(response['calls'], old['response']['calls'], strict=True)):
                require(type(call['accepted']) is bool, 'malformed shielded verdict')
                if not call['accepted']:
                    failures.append((int(request['scope']['ordinal']), request['pool'], call['role'], call['index']))
                    call = dict(call, accepted=True)
                compare(call, previous, origin + ('response', 'calls', j))
        site, = failures
    exact(set(attempt), fields, 'refusal attempt fields')
    skipped = {'status', 'reason', 'stages', 'action', 'sapling', 'earlySource', 'receivedAt', 'shielded'}
    for k in fields - skipped:
        compare(attempt[k], clean[k], (k,))
    return site


def _loss(folder, side, label, job, expected, actual, site, attempt):
    if expected == 'fault' and actual == 'rejected' and site == SITE:
        return
    if expected == 'fault' and (folder/'native-verdict.json').exists():
        # A recorded intervention cannot be ignored to claim a lost target.
        _receipt(folder, job, attempt)
    if expected == 'retry':
        reason = 'lost healthy continuation'
    elif actual in ('ok', 'published'):
        reason = 'healthy instead of controlled failure'
    elif site is None:
        reason = 'changed target stage'
    else:
        reason = 'lost target site'
    raise _Nonmatching(side, label, reason)


def _advance_loss(run, folder, dest, variant, transcript, job):
    original = variant['steps'][-1]
    clean_dest = folder / variant['id'] / 'native'
    clean = logical_file(clean_dest / f'{len(variant["steps"])}.json')
    before = logical_file(dest / '3.json')
    for index in (4, 5):
        row = logical_file(dest / f'{index}.json')
        exact(set(row) - {'diagnostics', 'monetary'}, acceptance.FIELDS, 'intervention response fields')
        exact((dest / f'{index}.request.json').read_bytes(), acceptance.wire(acceptance._request(original, before, None)),
              'intervention request ownership')
        status, reason = row['status'], row['reason']
        if (index, status, reason) == (5, 'ok', ''):
            return
        attempt, = row['attempts']
        generation = before['generation']
        installed = status == 'ok'
        exact([row[k] for k in ('session', 'basis', 'generation', 'issued', 'height', 'progress', 'phase', 'announced')],
              [before['session'], before['basis'], generation + 1,
               [generation, *before['issued']] if installed else before['issued'],
               before['height'] + int(installed), int(installed), 'modern', None], 'intervention result ownership')
        exact([attempt['status'], attempt.get('reason', '')], [status, reason], 'intervention attempt result')
        if installed:
            exact(reason, '', 'healthy intervention reason')
            exact(attempt['treeJob'], index, 'healthy intervention tree job')
            state.check_step(run.inputs, variant, original, before, row, transcript, variant['steps'][:3])
            site = None
        else:
            exact(status, 'rejected', 'intervention refusal status')
            exact(row['observed'], before['observed'], 'intervention refusal must not publish')
            site = _refusal_site(attempt, clean['attempts'][0], before['session'], clean['session'],
                                 generation, index, original['frame']['receivedAt'])
        _loss(folder, 'native', 'advance' if index == 4 else 'retry', job,
              'fault' if index == 4 else 'retry', status, site, attempt)
        _receipt(folder, job, attempt)
        before = row


def _advance(run, folder, lane, transcript, programs, ids, states):
    # The unmodified production comparator above checked the *same* mined bytes,
    # including their positive binding, after the genuine negative sibling.
    original = lane['steps'][-1]
    target = dict(original, expect=dict(status='rejected', reason=forks.FAIL))
    variant = dict(lane, steps=[*lane['steps'][:-2], target, original])
    dest = folder / 'intervention'
    if run.programs:
        dest.mkdir()
    with _observation('native', 'capture'):
        execution.capture(run, dest, 'native', partial(acceptance.run, run.inputs, variant, programs, 'native', dest))
    with _observation('native', 'comparison'):
        try:
            checked = acceptance.check(run.inputs, variant, ids, 'native', dest, transcript=transcript)
        except ValueError as exc:
            # These checks run only after the capture and original request
            # bindings, unlike a transport or an arbitrary semantic error.
            if str(exc) in {original['case'] + ' lifecycle', original['case'] + ' orchard response',
                            original['case'] + ' sapling response', original['case'] + ' ironwood response'}:
                try:
                    _advance_loss(run, folder, dest, variant, transcript, 3)
                except reduction.ObservationFailure:
                    raise
                except reduction.OBSERVATION_ERRORS:
                    pass  # The alternate path is not well bound.
            raise
        failed = logical_file(dest / '4.json')
        healthy = logical_file(dest / '5.json')
        exact(failed['observed'], states['h602'], 'binding fault must not publish')
        exact(healthy['observed'], states[original['case']], 'clean continuation must install original')
        attempt, = failed['attempts']
        args = _receipt(folder, 3, attempt)
        retry, = healthy['attempts']
        clean, = [row for row in retry['shielded'] if row['request']['pool'] == 'orchard']
        binding, = [c for c in clean['response']['calls'] if c['role'] == 'binding']
        exact([binding['args'], binding['accepted']], [args, True], 'same-message clean retry')
    return checked, args, attempt['stages'], reduction.size(variant), canonical_sha(healthy['observed'], lf=False)


class _PublicationObservation(forks._ForkObservation):
    """Reuse the selector's ownership and publication checks at a changed refusal."""

    changed_generation = None

    def validate_attempt(self, trace, name, generation, height, status, reason):
        if generation != self.changed_generation:
            return super().validate_attempt(trace, name, generation, height, status, reason)
        exact([name, height, status, reason], [forks.NOTES, 603, 'rejected', trace['reason']],
              'changed private target ownership')
        self.site = _refusal_site(trace, self.clean['attempts'][0], self.session, self.clean['session'],
                                  generation, self.jobs + 1, self.times[name])


def _publication_loss(run, folder, dest, originals, extra, variant, ids, states, lane, job):
    with _observation('selector', 'comparison'):
        exact(load(dest/'run.json'), forks._run_identity(originals, ids, extra, variant), 'fork capture identity')
        script = forks._script(forks._blocks(run.inputs, originals), variant)
        serial = dest/'serial'
        receipt, _ = forks._receipt(run.inputs, serial, script, ids, 'serial')
        with (serial/'requests.jsonl').open('rb') as qs, (serial/'replies.jsonl').open('rb') as rs:
            reports = captured(rs)
            first = bound_reply(reports, receipt['rows'][0], 'genesis-replay', b'')
            observed = _PublicationObservation(run.inputs, script, first, runtime.transcript(run.inputs) + extra, states)
            observed.clean = logical_file(folder / lane['id'] / 'native' / f'{len(lane["steps"])}.json')
            loss = None
            for i, step in enumerate(script.steps, 1):
                q = qs.readline()
                reply = bound_reply(reports, receipt['rows'][i], step.label, q)
                exact(set(reply) - {'diagnostics', 'monetary', 'detailMonetary', 'operation'},
                      forks.observations.REPLY, step.label + ' reply shape')
                if loss is not None:
                    # Later ownership depends on the changed outcome. Keep its
                    # transport evidence, but do not assume the expected branch ran.
                    continue
                exact(q, forks.producer.request(step, observed.owner(), (observed.saved or {}).get('owner'),
                                                observed.tickets), step.label + ' source and owner command')
                if step.label not in (forks.FAULT, forks.RETRY):
                    observed.step(step, reply)
                    continue
                status = reply['status']
                require(status in ('published', 'rejected'), 'private target outcome')
                before = observed.active
                site = None
                if status == 'rejected':
                    _, target = reply['attempts']
                    observed.changed_generation = target['generation']
                    changed = replace(step, status=status, progress=1, reason=target['reason'])
                    observed.step(changed, reply)
                    exact(observed.active, before, 'private refusal must not publish')
                    site = observed.site
                else:
                    observed.step(replace(step, status=status, progress=2, reason=''), reply)
                if step.label == forks.RETRY and status == 'published':
                    continue
                attempt = reply['attempts'][-1]
                try:
                    _loss(folder, 'selector', step.label, job, 'fault' if step.label == forks.FAULT else 'retry',
                          status, site, attempt)
                except _Nonmatching as exc:
                    loss = exc
                else:
                    _receipt(folder, job, attempt)
            require(not qs.read(1) and next(reports, None) is None, 'extra selector frames')
            if loss is not None:
                raise loss


def exercise(run, plan, originals, extra, transcript, label, lane):
    family = run.challenge
    publication = family == 'publication'
    variant = lane['variant']
    job = forks.fault_job(variant) if publication else 3
    folder = run.out / 'sessions' / label
    selected = [lane]
    if publication:
        selected.append(next(s for s in plan['lanes'] if s['id'] == 'chain'))
    clean = {current['id']: execution._session(run, transcript, label+'/'+current['id'], current, serial_only=True)
             for current in selected}
    with _observation('native', 'comparison'):
        states = execution.accepted(folder, selected)
        raw = lane['steps'][-1]['rawSha256']
        comparison = clean[lane['id']]['zebra']['steps'][-1]
        exact([comparison['reference'], comparison['rawSha256']], ['ok', raw], 'healthy full Commit')
    try:
        with _intervention(run, folder, job) as (programs, ids):
            if publication:
                dest = folder/'replacement'
                try:
                    checked = execution.selection(run, dest, originals, extra, variant, states, programs, ids)
                except reduction.ObservationFailure as exc:
                    if exc.detail['stage'] == 'comparison' and exc.detail['classification'] == 'harness':
                        try:
                            _publication_loss(run, folder, dest, originals, extra, variant, ids, states, lane, job)
                        except reduction.ObservationFailure as probe:
                            if probe.detail['stage'] != 'comparison':
                                raise
                    raise
                with _observation('selector', 'association'):
                    attempt, = (a for report in report_file(dest/'serial/replies.jsonl')
                                for a in report.body['attempts'] if a['generation'] == job)
                    args = _receipt(folder, job, attempt)
                reached = attempt['stages']
                size = [checked['commands'], *reduction.size(lane)[1:]]
                continuation = checked['publication']['healthy']['stateSha256']
            else:
                checked, args, reached, size, continuation = _advance(run, folder, lane, transcript, programs, ids, states)
    except _Nonmatching as exc:
        return {'failure': None, 'comparisons': {'clean': clean}, 'nonmatching': exc.detail}
    witness = {'prerequisite':{k: canonical_sha(states[k], lf=False) for k in ('h600', 'h601', 'h602')},
               'site':[603, *SITE, job], 'reached':reached, 'referenceStage':'committed',
               'size':size, 'negative':raw, 'continuation':continuation, 'parent':lane['steps'][-1]['parent'],
               'message':args['message'], 'signature':args['signature'], 'key':args['key'], 'published':False}
    if publication:
        witness['replacement'] = {k:checked[k] for k in ('publication','states','plans','fork','modernAttempts','pqExchanges')}
    observations = {'adjudication':{'affected':'serial native '+('selector publication' if publication else 'advance')},
                    'layer':'associated provider fault, not a consensus defect', 'healthyRetry':True}
    failure = reduction.failure(lane, run.owner, 'semantic', observations, family=family, artificial=True, witness=witness)
    return {'failure':failure, 'comparisons':{'clean':clean, 'intervention':checked}}
