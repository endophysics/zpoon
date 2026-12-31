"""Read exact-worker observations; clocks measure tasks, not simultaneous CPUs."""
from itertools import groupby, islice, zip_longest
from typing import NamedTuple

from nu8_acceptance_exact import exact
from nu8_reports import array, iter_wire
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


def _width(value, *, lf=True):
    return sum(map(len, iter_wire(value, lf=lf)))


def _logical(family, record):
    if family in ('legacy', 'pq', 'old'):
        old = family == 'old'
        site = (record['transaction'], record['input']) if old else (record['occurrence'], record['index'])
        width = _width(record['events'] if old else record, lf=False)
        return (*site, len(record['events']), 0, 0, width)
    q, r = record['request'], record['response']
    b, a = _width(r), _width(q)
    if family == 'shielded':
        return (int(q['scope']['ordinal']), 0, len(r.get('calls', [])), a, b, b)
    return (0, 0, len(q['actions']), a, b, 0)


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
    require(array(p['stages']) and all(array(r) and len(r) == 2 for r in p['stages']), 'schedule stage rows')
    require(len(p['stages']) <= len(MARKS), 'phase order')
    require(array(p['tasks']), 'task fields')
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

    def task_family(row):
        require(type(row) is dict and set(row) == FIELDS, 'task fields')
        return row['family']

    groups = groupby(p['tasks'], key=task_family)
    families = (f for f in FAMILIES if records.get(f))
    last, physical, logical, high = start, 0, 0, 0
    speculative_tasks = task_ns = request_bytes = response_bytes = retained_bytes = 0
    counts = {}
    for expected_family, entry in zip_longest(families, groups):
        require(entry is not None and entry[0] == expected_family, 'family omission/order')
        family, group = entry
        prefix = records[family]
        length = len(prefix)
        prefix_rows = iter(prefix)
        maximum = ((length + workers - 1) // workers) * workers
        fault = family == 'shielded' and fault_shielded is not None
        i = 0
        while wave := list(islice(group, workers)):
            require(i + len(wave) <= maximum, 'unissued or abandoned task')
            marks = []
            sent = last
            for slot, r in enumerate(wave, i):
                if slot >= length:
                    require(family not in ('shielded', 'recovery'), 'extra native task')
                    if family in ('legacy', 'pq'):
                        require(prefix[-1]['outcome'] != 'ok', 'speculation without termination')
                    item = None
                else:
                    item = next(prefix_rows)
                speculative = item.speculative if fault else slot >= length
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
                    exact(costs[-1], _width(extra, lf=False), 'speculative bytes')
                else:
                    require(r['status'] in ('operational', 'provider', 'worker-error'), 'unattributed extra')
                physical += costs[2]
                speculative_tasks += speculative
                task_ns += finish - begin
                request_bytes += costs[3]
                response_bytes += costs[4]
                retained_bytes += costs[5]
            require(sent <= wave[0]['joinNs'], 'wave submitted after reconstruction')
            # The next wave starts only after this wave's final join.
            active = 0
            for _, delta in sorted(marks):
                active += delta
                high = max(active, high)
                require(0 <= active <= workers, 'concurrency limit')
            require(active == 0, 'unretired workers')
            i += len(wave)
        require(length <= i, 'unissued or abandoned task')
        counts[family] = i
    return dict(maxLive=high, byFamily=counts, spanNs=end-start, logicalEvents=logical,
                observedEvents=physical, speculativeEvents=physical-logical,
                speculativeTasks=speculative_tasks, taskNs=task_ns,
                nativeFrameBytes={'requestBytes': request_bytes, 'responseBytes': response_bytes},
                retainedBytes=retained_bytes)
