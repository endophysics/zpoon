"""Validate the live/retained fault campaign against its original candidates.

This binds reached tasks and partial provider transcripts, not native truth.
Bounds reserve collector capacity or source-plan visits; they do not measure
work inside a failed process or bound arbitrary work by a fault provider.
"""
from hashlib import sha256

import nu8_acceptance_campaign as campaign
import nu8_acceptance_projection as projection
from nu8_acceptance_exact import exact
from nu8_reports import array, logical_file
from nu8_acceptance_stages import BASE, MILESTONES, PLANNED
import nu8_parallel_model as model
from nu8_parallel_schedule import MARKS, ShieldedSlot, check_schedule
from review_transport import digest, load, require
import v7_legacy_reference as legacy

PROVIDER_FAULTS = {
    **dict.fromkeys(('process', 'malformed', 'cardinality', 'unknown', 'unknown-code', 'provider', 'outside',
                     'wrong-site', 'empty', 'extra', 'legacy', 'contradictory', 'duplicate', 'truncated',
                     'surplus'), ('provider', 'shielded: provider')),
    'capability': ('operational', 'shielded capability'),
    'foreign': ('stale', 'shielded association'),
    'operational': ('operational', 'shielded provider'),
    'unsupported': ('unsupported', 'shielded request'),
    'rejected': ('rejected', 'shielded input'),
    'false-receipt': ('rejected', 'shielded authorization'),
}
ONE_SHOT = {
    'request': ('operational', 'shielded representation'),
    'output': ('operational', 'shielded representation'),
    'timeout': ('operational', 'shielded timeout'),
    'unsupported': ('unsupported', 'shielded request'),
}
_REPLY = {'announced', 'attempts', 'basis', 'generation', 'height', 'issued', 'observed', 'phase',
          'progress', 'reason', 'session', 'status'}
_OUTPUT = 64 * 1024 * 1024
_REQUEST = 32 * 1024 * 1024


def _originals(inputs):
    manifest = 'fixtures/nu8-acceptance/suffix.json'
    exact(digest(campaign.ROOT / manifest), campaign.SOURCES[manifest], 'fault source manifest')
    prefix = 'Prefix-complete/h599.json'
    exact(digest(inputs / prefix), campaign.PINS[prefix], 'fault original parent')
    frames = {}
    for row in load(campaign.ROOT / manifest)['cases']:
        name = row['id']
        if name in ('h600', 'h601', 'h601-bad-legacy-auth'):
            raw = (inputs / 'MixedFixtures' / (name + '.raw')).read_bytes()
            exact(sha256(raw).hexdigest(), row['sha256'], name + ' fault original bytes')
            frames[name] = dict(sourceHex=raw.hex(), receivedAt=row['receivedAt'])
    h600 = frames['h600']
    frames['header-cheap'] = dict(h600, sourceHex=h600['sourceHex'][:200] + '00000000' + h600['sourceHex'][208:])
    return frames


def _vm_execution(job, message):
    return legacy.execute(dict(unlock=job['script'], lock=job['coin']['script'], inputIndex=job['index'],
                               **{k: job[k] for k in ('lockTime', 'sequence', 'outputCount')}, message=message))


def _scripts(plan, raw):
    records = []
    for job in plan['jobs']['legacyV7']:
        execution = _vm_execution(job, job['message'])
        records.append(dict(unlock=job['script'], lock=job['coin']['script'], events=execution['events'],
                            outcome=execution['status'], **{k: job[k] for k in
                                                          ('occurrence', 'index', 'lockTime', 'sequence', 'message')}))
    exact(plan['jobs']['pqV7'], [], 'fault lane PQ inventory')
    old = []
    for job in plan['jobs']['oldScript']:
        tx = plan['occurrences'][job['occurrence']]
        ref = model._LEGACY_LIB[job['version']]
        sighash = ref.signature_tree(ref.parse(raw, *tx['sourceSpan']), {
            'target': 'transparent', 'inputIndex': job['index'], 'hashType': 1,
            'previousOutputs': model._previous(tx)})['digest']
        execution = _vm_execution(job, sighash)
        exact(execution['status'], 'ok', 'fault lane old Script execution')
        old.append(dict(transaction=job['occurrence'], input=job['index'], events=execution['events']))
    return records, old


def _vm_inventory(attempt, all_legacy, workers, name):
    before = len(attempt['transparent']['legacy'])
    expected = all_legacy[:min(len(all_legacy), ((before + workers - 1) // workers) * workers)]
    physical = [row for row in attempt['parallel']['tasks'] if row['family'] == 'legacy']
    exact(len(physical), len(expected), name + ': missing or extra wave member')
    for task, source in zip(physical[before:], expected[before:], strict=True):
        exact([task['occurrence'], task['input'], task['status'], task['extra']],
              [source['occurrence'], source['index'], 'ok' if source['outcome'] == 'ok' else 'rejected', source],
              name + ': retired task source or result')


def _request(job, generation):
    # The retained fault lane reaches only this V7 bundle; older requests are
    # covered by the exact-history reader, not synthesized from this trace.
    exact(job['version'], 7, 'fault lane shielded source format')
    return dict(scope=dict(job['instanceScope'], job=str(generation)),
                **{k: job[k] for k in ('pool', 'revision', 'bundle')})


def _fault_response(mode, q):
    """Derive the expected injection from its source-bound request."""
    failure = dict(kind='invalid', code='field-encoding', site='actions.nf', index=0,
                   detail='operational: untrusted text, not a category')
    codes = {'operational': 'unavailable', 'provider': 'malformed', 'unsupported': 'capability', 'unknown': 'other'}
    if mode in codes:
        failure.update(kind=mode, code=codes[mode], site=None, index=None)
    if mode == 'unknown-code':
        failure['code'] = 'unknown'
    if mode == 'outside':
        failure['index'] = len(q['bundle']['actions'])
    if mode == 'wrong-site':
        failure['site'] = 'outputs.cmu'
    if mode == 'empty':
        failure = {}
    if mode == 'extra':
        failure['extra'] = 1
    if mode == 'foreign':
        q = dict(q, scope=dict(q['scope'], job='999999'))
    response = dict(request=q, failure=failure)
    if mode == 'legacy':
        return dict(request=q, rejected='source-invalid')
    if mode == 'contradictory':
        response.update(derived='00' * 32, calls=[])
    return response


def _shielded(attempt, plan, raw, mode, marks, legacy_wire_counters, name):
    slots = []
    work = dict(observedCalls=0, censoredJobs=0, reservedCensoredPlanCalls=0,
                observedResponseBytes=0, reservedCensoredResponseBufferBytes=0)
    if len(marks) < 3:
        require('shielded' not in attempt, name + ': shielded exchange before prerequisite')
    if not marks:
        return slots, work
    jobs = plan['jobs']['shielded']
    owner = attempt['scope']
    requests = [_request(job, owner['generation']) for job in jobs]
    request_bytes = [len(campaign.wire(q)) for q in requests] if mode != 'bounded-unsupported' else []
    if mode == 'bounded-request':
        require(sum(request_bytes) > 1, name + ': missing request-limit witness')
    elif mode == 'bounded-unsupported':
        require(any(max(len(q['bundle'].get(k, ())) for k in ('spends', 'outputs', 'actions')) >= 1
                    for q in requests), name + ': missing item-limit witness')
    else:
        require(sum(request_bytes) <= _REQUEST, name + ': request reservation')
    if len(marks) < 3:
        return slots, work

    if mode in ('healthy', 'false-receipt'):
        rows = attempt.get('shielded')
        exact(array(rows) and len(rows) == len(jobs), True, name + ': missing shielded observations')
        for job, q, n_request, row in zip(jobs, requests, request_bytes, rows, strict=True):
            exact(set(row), {'request', 'response'}, name + ': shielded exchange fields')
            exact(row['request'], q, name + ': original shielded request')
            response = row['response']
            exact(set(response), {'request', 'derived', 'calls'}, name + ': shielded receipt fields')
            exact(response['request'], q, name + ': shielded receipt echo')
            for call in response['calls']:
                exact(set(call), {'role', 'index', 'args', 'accepted'}, name + ': primitive result fields')
            model._bundle_path(job, row, plan['occurrences'][job['occurrence']], raw, plan['binding'], owner)
            observed = [call['accepted'] for call in response['calls']]
            wanted = [True] * len(job['calls'])
            if mode == 'false-receipt':
                wanted[0] = False
            exact(observed, wanted, name + ': missing false receipt' if mode == 'false-receipt' else name + ': healthy receipts')
            n = len(campaign.wire(response))
            slots.append(ShieldedSlot((job['occurrence'], 0, len(observed), n_request, n, n), 'received'))
            work['observedCalls'] += len(observed)
            work['observedResponseBytes'] += n
        if mode == 'false-receipt':
            require(len(slots) == 1 and work['observedCalls'] > 0, name + ': missing false receipt')
        require(work['observedResponseBytes'] <= _OUTPUT, name + ': response reservation')
        return slots, work

    [job], [q], [n_request] = jobs, requests, request_bytes
    no_stdout = {'process': 'provider', 'capability': 'capability', 'bounded-output': 'limit',
                 'bounded-timeout': 'timeout'}
    n = 0
    if mode in no_stdout:
        require('shielded' not in attempt, name + ': fabricated unavailable transcript')
        status = no_stdout[mode]
        # Zero is the recorded lower bound, not a claim about a dead worker.
        work['reservedCensoredResponseBufferBytes'] = 1 if mode == 'bounded-output' else _OUTPUT
    else:
        expected = _fault_response(mode, q)
        if mode == 'cardinality':
            expected, status = '', 'cardinality'
        elif mode == 'malformed':
            expected, status, n = 'not-json', 'malformed', len(b'not-json\n')
        elif mode in ('duplicate', 'truncated'):
            line = campaign.wire(expected).decode()[:-1]
            expected = line[:-1] if mode == 'truncated' else line.replace('"kind":', '"kind":"invalid","kind":', 1)
            status, n = 'malformed', len(expected.encode()) + 1
        else:
            n = len(campaign.wire(expected))
            status = {'foreign': 'foreign', 'surplus': 'cardinality', 'legacy': 'received'}.get(mode, 'refusal')
        exact(attempt.get('shielded'), [dict(request=q, response=expected)], name + ': shielded failure trace')
        work['observedResponseBytes'] = n
        if status in ('malformed', 'cardinality', 'foreign') and legacy_wire_counters:
            # Use what the retained row really shows, even when the old
            # collector's transport counters did not account for that row.
            if status == 'cardinality':
                work['reservedCensoredResponseBufferBytes'] = _OUTPUT
            n = 0
        elif mode == 'surplus':
            # New accounting exposes the second, non-retained line as well.
            n *= 2
            work['observedResponseBytes'] = n
    work.update(censoredJobs=1, reservedCensoredPlanCalls=len(job['calls']))
    slots.append(ShieldedSlot((job['occurrence'], 0, 0, n_request, n, n), status))
    return slots, work


def check_transport(folder, inputs, workers, *, legacy_wire_counters=False):
    """Consume the same recorded exchanges after issuance or in detached review."""
    frames = _originals(inputs)
    sources, states = {}, {}
    summary = dict(providerFaults=0, oneShotLimits=0, headerRefusals=0, attempts={})

    def read(name):
        return logical_file(folder / (name + '.json'))

    def boot(name):
        previous = read(name)
        exact(set(previous) - {'diagnostics', 'monetary'}, _REPLY, name + ': initial fields')
        exact([previous[k] for k in ('status', 'reason', 'basis', 'generation', 'height', 'issued',
                                    'phase', 'attempts', 'progress', 'announced')],
              ['initialized', '', 'historical', 0, 599, [], 'historical', [], 0, None], name + ': initial lifecycle')
        session = previous['session']
        require(type(session) is int and session >= 0, name + ': invalid session')
        if 599 not in states:
            projection.check_initial(inputs, previous['observed'])
            states[599] = previous['observed']
        else:
            exact(previous['observed'], states[599], name + ': wrong initial state')
        return previous

    def exchange(name, previous, block, mode, outcome):
        frame = frames[block]
        generation, session = previous['generation'], previous['session']
        candidate_height = 600 if block in ('h600', 'header-cheap') else 601
        parent_height = candidate_height - 1
        detach = previous['issued'][:previous['height'] - parent_height]
        exact(read(name + '.request'), dict(session=session, generation=generation, op='switch',
                                            detach=detach, blocks=[frame]), name + ': original dispatch')
        result = read(name)
        exact(set(result) - {'diagnostics', 'monetary'}, _REPLY, name + ': result fields')
        installed = outcome == ('ok', '')
        issued = [generation, *previous['issued'][len(detach):]] if installed else previous['issued']
        height = candidate_height if installed else previous['height']
        exact([result[k] for k in ('status', 'reason', 'session', 'basis', 'generation', 'height', 'issued',
                                   'phase', 'progress', 'announced')],
              [*outcome, session, 'historical', generation + 1, height, issued,
               'modern' if height >= 600 else 'historical', int(installed), None], name + ': lifecycle')
        if not installed:
            exact(result['observed'], previous['observed'], name + ': refusal changed published state')
        exact(len(result['attempts']), 1, name + ': attempt count')
        [a] = result['attempts']
        raw = bytes.fromhex(frame['sourceHex'])
        fingerprint = sha256(raw).hexdigest()
        parent = states[parent_height]
        exact([a[k] for k in ('status', 'generation', 'treeJob', 'height', 'receivedAt', 'parent', 'profile')],
              [outcome[0], generation, generation + 1, candidate_height, frame['receivedAt'], raw[4:36][::-1].hex(),
               parent['historical']['profile']['profileSha256']], name + ': source or attempt owner')
        exact(a.get('reason', ''), outcome[1], name + ': attempt outcome')
        fields = BASE | ({'charges'} if installed else {'reason'})
        if not installed:
            exact([a['sapling'], a['action']], [[], []], name + ': premature tree exchange')
        if mode in ('header-context', 'header-timeout'):
            require('parallel' not in a, name + ': authorization before header')
            exact(set(a), fields | {'earlySource'}, name + ': preflight fields')
            exact([a['earlySource'], a['stages']], [fingerprint, MILESTONES[:2]], name + ': preflight source and stage')
            summary['attempts'][name] = dict(generation=generation, status=a['status'], reason=a['reason'],
                                             stage=a['stages'][-1], collector=None)
            return result

        exact(a['equihash'], dict(request=dict(job=generation, n=200, k=9, raw=raw[:1487].hex()), valid=True),
              name + ': header acceptance')
        if block not in sources:
            plan = model.plan(frame, parent)
            require(plan['inventoryComplete'], name + ': incomplete original inventory')
            sources[block] = (plan, *_scripts(plan, raw))
        plan, all_legacy, old = sources[block]
        exact(a['scope']['session'], session, name + ': original session ownership')
        model._owner(plan, a)
        stop = next((i + 1 for i, row in enumerate(all_legacy) if row['outcome'] != 'ok'), len(all_legacy))
        exact(stop < len(all_legacy), mode == 'legacy-vm', name + ': original legacy stop')
        exact(a['transparent'], dict(legacy=all_legacy[:stop], pq=[]), name + ': original transparent work')
        exact(a['old'], old, name + ': original old work')
        exact(plan['jobs']['recovery'], [], name + ': fault lane recovery inventory')

        marks = MARKS[:{'legacy-vm': 0, 'bounded-request': 1, 'bounded-unsupported': 1,
                        'healthy': 4, 'false-receipt': 4}.get(mode, 3)]
        fields |= PLANNED | {'equihash'}
        if len(marks) == 4:
            exact(a['recovery'], [], name + ': unexpected recovery work')
            fields.add('recovery')
        if 'shielded' in a:
            fields.add('shielded')  # Mandatory presence/absence checked by _shielded.
        if installed:
            fields.add('history')
        slots, work = _shielded(a, plan, raw, mode, marks, legacy_wire_counters, name)
        collector = None
        if workers is not None:
            require('parallel' in a, name + ': missing collector')
            try:
                collector = check_schedule(a, workers, fault_shielded=slots)
            except ValueError as err:
                raise ValueError(f'{name}: {err}') from err
            exact([stage for stage, _ in a['parallel']['stages']], marks, name + ': collector barrier')
            _vm_inventory(a, all_legacy, workers, name)
            collector['barriers'] = marks
            fields.add('parallel')
        exact(set(a), fields, name + ': attempt fields')
        exact(a['stages'], MILESTONES if installed else MILESTONES[:4 if mode == 'false-receipt' else 3],
              name + ': acceptance stage')
        summary['attempts'][name] = dict(generation=generation, status=a['status'], reason=outcome[1],
                                         stage=a['stages'][-1], collector=collector, shielded=work)
        if installed:
            observed = result['observed']
            state = observed['historical']['snapshot'][0]['state']
            exact([state['height'], state['tip']], [height, a['scope']['block']], name + ': installed original')
            if height in states:
                exact(observed, states[height], name + ': continuation state differs')
            else:
                states[height] = observed
        return result

    healthy = ('ok', '')
    previous = exchange('h600', boot('initial'), 'h600', 'healthy', healthy)
    for name, outcome in PROVIDER_FAULTS.items():
        failed = exchange(name, previous, 'h601', name, outcome)
        previous = exchange('healthy-' + name, failed, 'h601', 'healthy', healthy)
        summary['providerFaults'] += 1
        if name == 'process':
            [row] = previous['attempts'][0]['shielded']
            request = row['request']
            [first, *rest] = request['bundle']['actions']
            request = dict(request, bundle=dict(request['bundle'], actions=[dict(first, nf='ff' * 32), *rest]))
            bad = load(folder / 'native-invalid.json')
            exact(bad['request'], request, 'native refusal source request')
            exact(bad['response']['request'], request, 'native refusal echo')
            failure = bad['response']['failure']
            exact([failure[k] for k in ('kind', 'code', 'site', 'index')],
                  ['invalid', 'field-encoding', 'actions.nf', 0], 'native refusal source site')
    failed = exchange('bad-legacy-auth', previous, 'h601-bad-legacy-auth', 'legacy-vm', ('rejected', 'legacyScript'))
    exchange('healthy-after-legacy', failed, 'h601', 'healthy', healthy)

    previous = boot('header-initial')
    for name, block, mode, outcome in (
            ('header-cheap', 'header-cheap', 'header-context', ('rejected', 'header context')),
            ('header-timeout', 'h600', 'header-timeout', ('operational', 'Equihash timeout'))):
        previous = exchange(name, previous, block, mode, outcome)
        summary['headerRefusals'] += 1
    exchange('header-healthy', previous, 'h600', 'healthy', healthy)
    for limit, outcome in ONE_SHOT.items():
        prefix = 'bounded-' + limit
        previous = exchange(prefix + '-h600', boot(prefix + '-initial'), 'h600', 'healthy', healthy)
        failed = exchange(prefix + '-failure', previous, 'h601', prefix, outcome)
        exchange(prefix + '-healthy', failed, 'h601', 'healthy', healthy)
        summary['oneShotLimits'] += 1
    # A cheap header refusal does not reach the independently recorded helper.
    # Timeout and healthy do, as do the three requests per bounded session.
    exact((folder / 'header-calls').read_text().splitlines(), ['call'] * (2 + 3 * summary['oneShotLimits']),
          'header qualification dispatch count')
    return summary
