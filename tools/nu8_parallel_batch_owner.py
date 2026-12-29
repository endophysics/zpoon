"""Owned, in-process SpendAuth research session; never a consensus publisher."""
from dataclasses import dataclass
from hashlib import sha256
import json
import os
import re
from secrets import token_hex
from threading import Lock

from nu8_acceptance_exact import exact
from review_transport import require

DRAW_BYTES = 16
MAX_MEMBERS = 16
_MODES = {'serial', 'audit', 'conditional'}
_ABORTS = {'allocationSize', 'unavailable', 'transport', 'fillFailure', 'drawCheck',
           'underread', 'overread', 'wrongCall'}


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()


def _hex(value, size):
    return isinstance(value, str) and len(value) == 2 * size and re.fullmatch('[0-9a-f]*', value) is not None


@dataclass(frozen=True, slots=True)
class Plan:
    request: bytes
    parent: str
    lane: str
    source_kind: str

    @property
    def seal(self):
        return sha256(canonical([self.parent, self.lane, self.source_kind, self.request.decode()])).hexdigest()

    @classmethod
    def from_trial(cls, trial, mode, width, quota, lane='local'):
        source = trial.request
        require(source['scope']['owner']['version'] == 7, 'only original-V7 group shape is supported')
        return cls(canonical(trial.issue(mode, width, quota)), source['scope']['cut']['parentId'], lane,
                   'original' if trial.negative is None else 'primitive-control')

    def checked(self):
        require(type(self.request) is bytes, 'plan bytes must be immutable')
        request = json.loads(self.request)
        group, members = request['group'], request['members']
        require(self.request == canonical(request) and set(request) == {'group', 'members', 'mode', 'width', 'quota'},
                'frozen request')
        require(self.lane in {'local', 'compare'} and self.source_kind in {'original', 'primitive-control'}
                and _hex(self.parent, 32), 'plan context')
        require(set(group) == {'session', 'generation', 'occurrence', 'source', 'context', 'pool', 'revision', 'role'}
                and (group['pool'], group['revision'], group['role']) == ('ironwood', 'PostNu6_3', 'actionSignature')
                and _hex(group['source'], 32) and _hex(group['context'], 32)
                and re.fullmatch('0|[1-9][0-9]*', group['session']) is not None
                and all(type(group[k]) is int and group[k] >= 0 for k in ('generation', 'occurrence')), 'group')
        require(request['mode'] in _MODES and (request['mode'] != 'serial' or self.lane == 'local')
                and type(request['width']) is int and 1 <= request['width'] <= MAX_MEMBERS
                and type(request['quota']) is int and request['quota'] >= 0
                and isinstance(members, list) and 1 <= len(members) <= MAX_MEMBERS, 'plan limits')
        for i, member in enumerate(members):
            require(set(member) == {'index', 'key', 'message', 'signature'} and type(member['index']) is int
                    and member['index'] == i and all(_hex(member[k], n) for k, n in
                                                    [('key', 32), ('message', 32), ('signature', 64)]), 'member')
        return request


@dataclass(eq=False, slots=True)
class _Binding:
    handle: object
    plan: Plan
    epoch: int
    width: int
    size: int
    mode: str
    running: bool = False
    ended: bool = False
    offset: int = 0
    pending: '_Ticket | None' = None


@dataclass(eq=False, frozen=True, slots=True)
class _Ticket:
    serial: int
    start: int
    count: int


class Refusal(Exception):
    """Operational refusal, not an invalid signature."""


class WorkerError(Exception):
    """Worker transport failed or its reply did not satisfy the invocation contract."""

    def __init__(self, reason, observation=None):
        super().__init__(reason)
        self.observation = observation


class Session:
    """No caller-provided ticket, entropy or result. The application owns this object.

    A new selection retires the previous binding, even on an ABA return to the
    same parent. Restart creates a new named session, never restores a prior cap.
    The lock spans check+debit and check+record, not entropy or subprocess work.
    """

    def __init__(self, cap):
        require(type(cap) is int and 0 <= cap <= 1024, 'session cap must be in 0..1024')
        self._id = token_hex(16)
        self._cap = cap
        self._lock = Lock()
        self._active = None
        self._epoch = 0
        self._closed = False
        self._plans = []
        self._issued = []
        self._reports = []

    def _retire(self):
        if self._active is not None and self._active.pending is not None:
            record = self._issued[self._active.pending.serial]
            record['outcome'] = 'abandoned'
            self._active.pending = None
        self._active = None

    def select(self, plan):
        request = plan.checked()
        seal = plan.seal
        with self._lock:
            if self._closed:
                raise Refusal('session-closed')
            self._retire()
            self._epoch += 1
            handle = object()
            self._active = _Binding(handle, plan, self._epoch, request['width'], len(request['members']), request['mode'])
            self._plans.append(dict(epoch=self._epoch, plan=seal, request=request, parent=plan.parent,
                                    lane=plan.lane, sourceKind=plan.source_kind))
            return handle

    def close(self):
        with self._lock:
            self._closed = True
            self._retire()

    def transcript(self):
        with self._lock:
            # Snapshot before releasing the lock; never expose ledger references.
            snapshot = json.loads(canonical(dict(session=self._id, cap=self._cap, closed=self._closed,
                                                 plans=self._plans, issued=self._issued)))
            snapshot['reports'] = [json.loads(report) for report in self._reports]
            return snapshot

    def _check(self, binding):
        if self._active is not binding or binding.ended:
            raise Refusal('stale-binding')

    def _issue(self, binding):
        with self._lock:
            self._check(binding)
            if len(self._issued) == self._cap:
                raise Refusal('attempt-budget')
            if (binding.pending is not None or not binding.running or binding.mode == 'serial'
                    or binding.offset >= binding.size):
                raise Refusal('unavailable-chunk')
            start = binding.offset
            ticket = _Ticket(len(self._issued), start, min(binding.width, binding.size - start))
            self._issued.append(dict(session=self._id, plan=self._plans[binding.epoch - 1]['plan'], epoch=binding.epoch,
                                     serial=ticket.serial, start=ticket.start, count=ticket.count,
                                     lane=binding.plan.lane, outcome='issued', equation=None,
                                     trial=None, aggregateReply=None))
            binding.pending = ticket
            return ticket

    def _checkpoint(self, binding, ticket, **observation):
        with self._lock:
            self._check(binding)
            if binding.pending is not ticket:
                raise Refusal('wrong-ticket')
            self._issued[ticket.serial].update(observation)

    def _finish(self, binding, ticket, outcome, equation):
        with self._lock:
            self._check(binding)
            if binding.pending is not ticket:
                raise Refusal('wrong-ticket')
            record = self._issued[ticket.serial]
            record.update(outcome=outcome, equation=equation)
            binding.pending = None
            binding.offset += ticket.count

    def _owns(self, binding):
        with self._lock:
            self._check(binding)

    def run(self, handle, lean, native=None):
        """`lean`/`native` are the application's authenticated worker transports.

        Only aggregate work uses tickets; serial coverage is independent of budget.
        A failed/retired run cannot restart with the old binding. Call select with
        an explicit new plan to retry; this never restores prior capacity.
        """
        with self._lock:
            binding = self._active
            if binding is None or binding.handle is not handle or binding.ended:
                raise Refusal('stale-binding')
            if binding.running:
                raise Refusal('binding-in-flight')
            binding.running = True
        try:
            report = self._run(binding, lean, native)
            with self._lock:
                if self._active is not binding:
                    report.update(status='operational', reason='stale-binding', conditionalRanges=[])
                binding.ended = True
                self._reports.append(canonical(report))
            return report
        finally:
            with self._lock:
                if binding.pending is not None:
                    self._issued[binding.pending.serial]['outcome'] = 'abandoned'
                    binding.pending = None
                binding.ended = True

    def _run(self, binding, lean, native):
        plan = binding.plan
        request = json.loads(plan.request)
        members, mode, width = (request[k] for k in ('members', 'mode', 'width'))
        quota = min(request['quota'], MAX_MEMBERS)
        identity = dict(session=self._id, epoch=binding.epoch, plan=plan.seal)
        report = dict(**identity, request=request, parent=plan.parent, lane=plan.lane, sourceKind=plan.source_kind,
                      status='accepted', reason=None, chunks=[], conditionalRanges=[], publication='none')

        def stop(reason):
            report.update(status='operational', reason=reason)
            if reason == 'stale-binding':
                report['conditionalRanges'].clear()
            return report

        if mode != 'conditional' and quota < len(members):
            return stop('quota')

        try:
            # Admit only the roster keys before reserving signature decoding.
            keys = [dict(index=m['index'], key=m['key']) for m in members]
            admitted = bound_result(lean_frame(identity, 'keys', keys), lean)
            if set(admitted) != {'admitted'} or admitted['admitted'] is not True:
                raise WorkerError('lean-keys')
            if plan.lane == 'compare':
                self._owns(binding)
                opening = dict(**identity, request=request)
                if native is None or canonical(native(opening)) != canonical(opening):
                    raise WorkerError('native-open')
        except (Refusal, WorkerError) as err:
            return stop(str(err))

        history = b''
        for start in range(0, len(members), width):
            part = members[start:start + width]
            count = len(part)
            chunk = dict(start=start, count=count, ticket=None, aggregate=None, individual=[],
                         individualError=None, fallback=False, discrepancy=False)
            try:
                self._owns(binding)
                if mode != 'serial':
                    # No chunk-dependent draw or invocation ahead of the linearization point.
                    ticket = self._issue(binding)
                    chunk['ticket'] = ticket.serial
                    report['chunks'].append(chunk)
                    step = dict(**identity, serial=ticket.serial, start=start, count=count)

                    def checkpoint(**observation):
                        self._checkpoint(binding, ticket, **observation)

                    try:
                        equation = _equation(lean, native if plan.lane == 'compare' else None,
                                             step, part, history, checkpoint)
                    except WorkerError as err:
                        self._finish(binding, ticket, str(err), err.observation)
                        return stop(str(err))
                    self._finish(binding, ticket, equation['reason'] or 'equation', equation)
                    chunk['aggregate'] = equation['aggregate']
                    if equation['reason'] is not None:
                        return stop(equation['reason'])
                    history += bytes.fromhex(equation['allocation'])
                else:
                    report['chunks'].append(chunk)
                aggregate = chunk['aggregate']
                if mode != 'conditional' or not aggregate:
                    if quota < count:
                        return stop('quota')
                    self._owns(binding)
                    try:
                        actual = _individual(lean, identity, part, chunk['ticket'])
                    except WorkerError as err:
                        chunk['individualError'] = str(err)
                        raise
                    quota -= count
                    chunk.update(individual=actual, fallback=mode == 'conditional',
                                 discrepancy=aggregate is not None and aggregate != all(actual))
                    if mode != 'serial' and plan.lane == 'compare' and actual != equation['native']['chunk']['individual']:
                        raise WorkerError('individual-mismatch')
                    if not all(actual):
                        report['status'] = 'rejected'
                else:
                    report['conditionalRanges'].append([start, count, ticket.serial])
                self._owns(binding)
            except (Refusal, WorkerError) as err:
                return stop(str(err))
        return report


def lean_frame(identity, operation, members, *, serial=None, **data):
    invocation = {k: identity[k] for k in ('session', 'epoch', 'plan')}
    invocation.update(operation=operation, serial=serial, start=members[0]['index'], count=len(members))
    return dict(invocation=invocation, request=dict(operation=operation, members=members, **data))


def checked_result(frame, response):
    if (type(response) is not dict or set(response) != {'invocation', 'result'}
            or type(response['result']) is not dict):
        raise WorkerError('lean-association')
    try:
        exact(response['invocation'], frame['invocation'], 'lean-association')
    except ValueError as err:
        raise WorkerError(str(err)) from err
    return response['result']


def bound_result(frame, lean):
    return checked_result(frame, lean(frame))


def _prefix(lean, step, members):
    reply = bound_result(lean_frame(step, 'prefix', members, serial=step['serial']), lean)
    if set(reply) != {'prefix'} or type(reply['prefix']) is not int or not 0 <= reply['prefix'] <= len(members):
        raise WorkerError('lean-prefix')
    return reply['prefix']


def _individual(lean, identity, members, serial):
    reply = bound_result(lean_frame(identity, 'individual', members, serial=serial), lean)
    if (set(reply) != {'individual'} or not isinstance(reply['individual'], list)
            or len(reply['individual']) != len(members) or any(type(x) is not bool for x in reply['individual'])):
        raise WorkerError('lean-individual')
    return reply['individual']


def _equation(lean, native, step, members, history, checkpoint):
    prefix = _prefix(lean, step, members)
    checkpoint()  # Check the ticket again before requesting an allocation.
    expected = DRAW_BYTES * prefix
    observed = None
    if native is None:
        try:
            allocation = os.urandom(expected).hex() if expected else ''
        except OSError:
            allocation = None
    else:
        observed = native(step)
        if (set(observed) != {'step', 'chunk', 'prefix', 'allocation', 'rngBytes', 'reason'}
                or canonical(observed['step']) != canonical(step) or type(observed['prefix']) is not int
                or observed['prefix'] != prefix or not isinstance(observed['chunk'], dict)
                or set(observed['chunk']) != {'start', 'count', 'aggregate', 'individual', 'fallback',
                                             'discrepancy', 'randomBytes', 'aggregateNs', 'individualNs'}
                or canonical([observed['chunk']['start'], observed['chunk']['count']])
                != canonical([step['start'], step['count']])):
            raise WorkerError('native-association')
        allocation = observed['allocation']
    equation = dict(prefix=prefix, allocation=allocation, randomBytes=0, aggregate=None, reason='entropy',
                    native=observed)
    try:
        if allocation is not None:
            if not isinstance(allocation, str) or len(allocation) % 2 or re.fullmatch('[0-9a-f]*', allocation) is None:
                raise WorkerError('allocation-size')
        prior = history.hex()
        checkpoint(trial=dict(prefix=prefix, allocation=allocation, history=prior))
        if allocation is not None:
            if len(allocation) != 2 * expected:
                raise WorkerError('allocation-size')
            equation['randomBytes'] = expected
            if observed is not None and observed['reason'] == 'rng-contract':
                raise WorkerError('rng-contract')
            frame = lean_frame(step, 'aggregate', members, serial=step['serial'], allocation=allocation, history=prior)
            result = bound_result(frame, lean)
            if set(result) == {'error'} and type(result['error']) is str:
                checkpoint(aggregateReply=result)
                raise WorkerError('lean-equation')
            if set(result) != {'aggregate', 'randomBytes', 'abort'}:
                raise WorkerError('lean-allocation')
            aggregate, count, abort = (result[k] for k in ('aggregate', 'randomBytes', 'abort'))
            if not ((abort is None and type(aggregate) is bool)
                    or (type(abort) is str and abort in _ABORTS and aggregate is None)):
                raise WorkerError('lean-equation')
            if count is not None and (type(count) is not int or count < 0):
                raise WorkerError('lean-allocation')
            checkpoint(aggregateReply=result)
            if count != expected:
                raise WorkerError('lean-allocation')
            if abort is None and type(aggregate) is bool and (prefix == len(members) or not aggregate):
                equation.update(aggregate=aggregate, reason=None)
            elif abort == 'drawCheck' and aggregate is None:
                equation['reason'] = 'draw-check'
            else:
                raise WorkerError('lean-equation')
        if observed is not None and (
                observed['chunk']['aggregate'] is not equation['aggregate']
                or observed['chunk']['randomBytes'] != equation['randomBytes']
                or observed['rngBytes'] != (equation['randomBytes'] if equation['reason'] is None else 0)
                or (None if observed['reason'] == 'quota' else observed['reason']) != equation['reason']):
            raise WorkerError('native-equation-mismatch')
    except WorkerError as err:
        equation.update(aggregate=None, reason=str(err))
        err.observation = equation
        raise
    return equation
