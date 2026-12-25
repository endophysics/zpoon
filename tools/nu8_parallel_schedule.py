"""Read exact-worker observations; clocks measure tasks, not simultaneous CPUs."""
from collections import Counter
from itertools import groupby
from typing import NamedTuple

from nu8_acceptance_campaign import wire
from nu8_acceptance_exact import exact
from review_transport import require

FAMILIES = ('legacy', 'pq', 'old', 'shielded', 'recovery')
FIELDS = {'family', 'slot', 'occurrence', 'input', 'dispatchNs', 'startNs', 'endNs', 'joinNs',
          'status', 'operations', 'requestBytes', 'responseBytes', 'retainedBytes', 'speculative', 'extra'}
MARKS = ['transparent-checked', 'shielded-encoded', 'shielded-joined', 'shielded-decoded']


class EvidenceError(ValueError):
    """Semantic refusal stage exposed by the detached closure CLI."""

    def __init__(self, stage, message):
        super().__init__(message)
        self.stage = stage


class ShieldedSlot(NamedTuple):
    """An issued exchange, even when no logical receipt survived framing."""
    costs: tuple
    status: str
    speculative: bool = False
    extra: list | None = None


def _nat(n):
    require(type(n) is int and n >= 0, 'expected natural schedule counter')
    return n


def _logical(family, record):
    if family in ('legacy', 'pq', 'old'):
        old = family == 'old'
        site = (record['transaction'], record['input']) if old else (record['occurrence'], record['index'])
        width = len(wire(record['events'] if old else record)) - 1
        return (*site, len(record['events']), 0, 0, width)
    q, r = record['request'], record['response']
    b = len(wire(r))
    if family == 'shielded':
        return (int(q['scope']['ordinal']), 0, len(r.get('calls', [])), len(wire(q)), b, b)
    return (0, 0, len(q['actions']), len(wire(q)), b, 0)


def check_schedule(attempt, workers, *, fault_shielded=None):
    """The acceptance reader checks the underlying source, stages and dynamic replies.

    This checks the additional dispatch/lifecycle obligations. A family may only
    speculate to its last launched wave. A task cannot be missing, counted twice,
    moved across a barrier, or silently made logical by dropping its diagnostic.
    """
    require(1 <= _nat(workers) <= 8 and 'parallel' in attempt and 'scope' in attempt,
            'missing collector or invalid capacity')
    p = attempt['parallel']
    require(type(p) is dict, 'schedule fields')
    exact(set(p), {'session', 'generation', 'workers', 'startedNs', 'finishedNs', 'tasks', 'stages'}, 'schedule fields')
    require(type(p['stages']) is list and all(type(r) is list and len(r) == 2 for r in p['stages']),
            'schedule stage rows')
    require(type(p['tasks']) is list and all(type(r) is dict and set(r) == FIELDS for r in p['tasks']),
            'task fields')
    exact([p['session'], p['generation'], p['workers']],
          [attempt['scope']['session'], attempt['generation'], workers], 'dispatch owner')
    exact(p['generation'], attempt['scope']['generation'], 'generation ownership')
    _nat(p['session'])
    _nat(p['generation'])
    start, end = _nat(p['startedNs']), _nat(p['finishedNs'])
    names = [name for name, _ in p['stages']]
    exact(names, MARKS[:len(names)], 'phase order')
    times = [_nat(t) for _, t in p['stages']]
    require(start <= end and all(a <= b for a, b in zip([start] + times, times + [end])), 'phase clock')
    if 'recovery' in attempt:
        exact(names, MARKS, 'missing barrier')
    records = {**attempt.get('transparent', {}), **{k: attempt.get(k, []) for k in FAMILIES[2:]}}
    if fault_shielded is not None:
        # A joined exchange need not produce a decodable/associated row. The
        # fault checker derives these slots and counters from the original
        # inventory, the exchange result and any available partial transcript.
        records['shielded'] = fault_shielded
    groups = [(family, list(rows)) for family, rows in groupby(p['tasks'], key=lambda x: x['family'])]
    exact([f for f, _ in groups], [f for f in FAMILIES if records.get(f)], 'family omission/order')
    last, physical, logical, marks = start, 0, 0, []
    counts = Counter()
    for family, group in groups:
        prefix = records[family]
        fault = family == 'shielded' and fault_shielded is not None
        require(len(prefix) <= len(group) <= ((len(prefix) + workers - 1) // workers) * workers,
                'unissued or abandoned task')
        if family in ('shielded', 'recovery'):
            exact(len(prefix), len(group), 'extra native task')
        if family in ('legacy', 'pq') and len(group) != len(prefix):
            require(prefix[-1]['outcome'] != 'ok', 'speculation without termination')
        for i in range(0, len(group), workers):
            wave = group[i:i+workers]
            sent = last
            for slot, r in enumerate(wave, i):
                speculative = prefix[slot].speculative if fault else slot >= len(prefix)
                exact([r['slot'], r['speculative']], [slot, speculative], 'misplaced/duplicate result')
                dispatch, begin, finish, join = (_nat(r[k]) for k in ('dispatchNs', 'startNs', 'endNs', 'joinNs'))
                if not (sent <= dispatch <= begin <= finish <= join <= end and join >= last):
                    raise EvidenceError('lifecycle', 'task lifecycle')
                if family in ('legacy', 'pq', 'old') and times:
                    require(join <= times[0], 'late VM')
                if family == 'shielded':
                    require(len(times) >= 3 and times[1] <= dispatch and join <= times[2], 'bundle barrier')
                if family == 'recovery':
                    require(len(times) == 4 and times[3] <= dispatch, 'early recovery')
                sent, last = dispatch, join
                if finish > begin:
                    marks.extend(((begin, 1), (finish, -1)))
                costs = tuple(_nat(r[k]) for k in ('occurrence', 'input', 'operations', 'requestBytes',
                                                   'responseBytes', 'retainedBytes'))
                if fault or not speculative:
                    item = prefix[slot]
                    if costs != (item.costs if fault else _logical(family, item)):
                        raise EvidenceError('accounting', 'task site, charge or wire counter')
                    exact(r['extra'], item.extra if fault else None, 'task diagnostic')
                    if fault:
                        exact(r['status'], item.status, 'shielded fault task status')
                    elif family in ('legacy', 'pq'):
                        exact(r['status'], 'ok' if item['outcome'] == 'ok' else 'rejected', 'VM outcome')
                    elif family == 'old':
                        exact(r['status'], 'ok', 'historical input result')
                    elif family in ('shielded', 'recovery'):
                        exact(r['status'], 'refusal' if 'failure' in item['response'] else 'received', 'reply status')
                    if not speculative:
                        logical += costs[2]
                elif r['status'] in ('ok', 'rejected'):
                    extra = r['extra']
                    exact(list(costs[3:5]), [0, 0], 'speculative VM transport counters')
                    exact(costs[2], len(extra if family == 'old' else extra['events']), 'speculative calls')
                    exact(costs[-1], len(wire(extra)) - 1, 'speculative bytes')
                else:
                    require(r['status'] in ('operational', 'provider', 'worker-error'), 'unattributed extra')
                physical += costs[2]
                counts[family] += 1
            require(sent <= wave[0]['joinNs'], 'wave submitted after reconstruction')
    active = high = 0
    for _, delta in sorted(marks):
        active += delta
        high = max(active, high)
        require(0 <= active <= workers, 'concurrency limit')
    require(active == 0, 'unretired workers')
    return dict(maxLive=high, byFamily=dict(counts), spanNs=end-start, logicalEvents=logical,
                observedEvents=physical, speculativeEvents=physical-logical,
                speculativeTasks=sum(r['speculative'] for r in p['tasks']),
                taskNs=sum(r['endNs']-r['startNs'] for r in p['tasks']),
                nativeFrameBytes={k: sum(r[k] for r in p['tasks']) for k in ('requestBytes', 'responseBytes')},
                retainedBytes=sum(r['retainedBytes'] for r in p['tasks']))
