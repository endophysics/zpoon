"""Focused owned-runtime controls, with deterministic coins only in this test file."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from dataclasses import replace
from io import BytesIO
import json
import os
from pathlib import Path
from select import select
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Barrier, Event, local
import unittest
from unittest.mock import patch

from nu8_parallel_batch_focus import _original
from nu8_parallel_batch_owner import Plan, Refusal, Session, WorkerError, _Ticket, canonical
from nu8_parallel_batch_session import Frames, ROOT, WORKER, _ReadFrames, _check_session, _launch


class OwnedSessionTests(unittest.TestCase):
    def setUp(self):
        self.stack = ExitStack()
        self.addCleanup(self.stack.close)
        self.out = Path(self.stack.enter_context(TemporaryDirectory()))
        self.lean = None
        self.original = _original(RETAINED)

    def worker(self):
        if self.lean is None:
            self.lean = _launch(self.stack, self.out, 'lean',
                                ['lake', '--offline', 'env', 'lean', '--run', str(WORKER)], ROOT / 'lean')
        return self.lean

    def plan(self, mode='conditional', width=2, quota=0):
        return Plan.from_trial(self.original, mode, width, quota)

    def run_group(self, owner, plan):
        return owner.run(owner.select(plan), self.worker())

    def test_zero_budget_and_strict_underquota_do_not_enter_draws(self):
        owner = Session(0)
        with patch('nu8_parallel_batch_owner.os.urandom', side_effect=AssertionError('unexpected draw')):
            self.assertEqual(self.run_group(owner, self.plan())['reason'], 'attempt-budget')
            self.assertEqual(self.run_group(owner, self.plan('audit', 1, 1))['reason'], 'quota')
            result = self.run_group(owner, self.plan('serial', 1, 2))
        self.assertEqual([c['individual'] for c in result['chunks']], [[True], [True]])
        self.assertEqual(owner.transcript()['issued'], [])
        sent = [json.loads(row)['request'] for row in (self.out / 'lean.requests').read_bytes().splitlines()]
        self.assertEqual([r['operation'] for r in sent], ['keys', 'keys', 'individual', 'individual'])
        self.assertTrue(all(set(m) == {'index', 'key'} for r in sent[:2] for m in r['members']))

    def test_last_slot_is_atomic_and_wrong_ticket_cannot_complete(self):
        owner = Session(1)
        owner.select(self.plan())
        binding = owner._active
        binding.running = True
        race = Barrier(2)

        def contend():
            race.wait(timeout=5)
            try:
                return owner._issue(binding)
            except Refusal as err:
                return str(err)

        with ThreadPoolExecutor(2) as pool:
            result = [f.result(timeout=5) for f in [pool.submit(contend), pool.submit(contend)]]
        ticket, = [r for r in result if isinstance(r, _Ticket)]
        self.assertIn('attempt-budget', result)
        with self.assertRaisesRegex(Refusal, 'wrong-ticket'):
            owner._finish(binding, replace(ticket), 'unexpected', None)
        owner._finish(binding, ticket, 'transport-eof', None)
        with self.assertRaisesRegex(Refusal, 'wrong-ticket'):
            owner._finish(binding, ticket, 'unexpected', None)
        self.assertEqual([(rec['serial'], rec['outcome']) for rec in owner.transcript()['issued']], [(0, 'transport-eof')])

    def test_timeout_retry_and_owner_restart(self):
        owner = Session(2)
        self.stack.enter_context(patch('nu8_parallel_batch_owner.os.urandom', return_value=bytes(range(1, 33))))
        with ExitStack() as stack:
            read_end, write_end = os.pipe()
            stack.callback(os.close, write_end)
            try:
                # The child forwards a genuine reply only after the parent releases it.
                command = ('import os, sys; sys.stdin.buffer.readline(); '
                           'out = sys.stdout.buffer; out.write(os.fdopen(int(sys.argv[1]), "rb").readline()); '
                           'out.flush(); sys.stdin.buffer.read()')
                p = subprocess.Popen([sys.executable, '-c', command, str(read_end)], pass_fds=(read_end,),
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE)
            finally:
                os.close(read_end)
            sent, received = BytesIO(), BytesIO()
            frames = Frames(p, sent, received)
            stack.callback(frames.close)
            delayed = None

            def timeout_aggregate(request):
                nonlocal delayed
                response = self.worker()(request)
                if request['invocation']['operation'] != 'aggregate':
                    return response
                delayed = response
                with patch('nu8_parallel_batch_session.TIMEOUT', 0.05):
                    return frames(request)

            plan = self.plan()
            lost = owner.run(owner.select(plan), timeout_aggregate)
            self.assertEqual((lost['reason'], lost['conditionalRanges']), ('transport-timeout', []))
            os.write(write_end, canonical(delayed) + b'\n')
            self.assertTrue(select([p.stdout], [], [], 5)[0], 'late reply did not reach retired pipe')
            with self.assertRaisesRegex(WorkerError, 'transport-retired'):
                frames(dict(invocation=delayed['invocation'], request={}))
            self.assertEqual(len(sent.getvalue().splitlines()), 1)
            self.assertEqual(received.getvalue(), b'')
        retried = self.run_group(owner, plan)
        self.assertEqual(retried['conditionalRanges'], [[0, 2, 1]])
        self.assertEqual(self.run_group(owner, plan)['reason'], 'attempt-budget')
        owner.close()
        with self.assertRaisesRegex(Refusal, 'session-closed'):
            owner.select(plan)
        fresh = Session(1)
        self.assertNotEqual(fresh.transcript()['session'], owner.transcript()['session'])
        transcript = owner.transcript()
        lost_record, _ = transcript['issued']
        self.assertEqual((lost_record['outcome'], lost_record['equation']['randomBytes']),
                         ('transport-timeout', 32))
        self.assertEqual(lost_record['trial']['allocation'], lost_record['equation']['allocation'])
        self.assertIsNone(lost_record['aggregateReply'])
        self.assertEqual(transcript['reports'][0], lost)
        self.assertEqual(lost['chunks'][0]['ticket'], lost_record['serial'])

    def test_abandon_rollback_and_same_tip_return(self):
        owner = Session(1)
        plan = self.plan()
        original = owner.select(plan)
        inflight, release = Event(), Event()
        lean = self.worker()

        def blocked(request):
            if request['invocation']['operation'] == 'aggregate':
                inflight.set()
                if not release.wait(5):
                    raise AssertionError('missing completion release')
            return lean(request)

        with ThreadPoolExecutor(1) as pool:
            suspended = pool.submit(owner.run, original, blocked)
            try:
                self.assertTrue(inflight.wait(15))
                other = json.loads(plan.request)
                other['group']['generation'] += 1
                owner.select(replace(plan, request=canonical(other), parent='ab' * 32, source_kind='primitive-control'))
                restored = owner.select(plan)
            finally:
                release.set()
            stale = suspended.result(timeout=15)
        self.assertEqual((stale['reason'], stale['conditionalRanges']), ('stale-binding', []))
        self.assertEqual(owner.run(restored, lean)['reason'], 'attempt-budget')
        with self.assertRaisesRegex(Refusal, 'stale-binding'):
            owner.run(original, lean)
        self.assertEqual([e['outcome'] for e in owner.transcript()['issued']], ['abandoned'])

    def test_overlapping_selections_cannot_consume_each_others_replies(self):
        owner = Session(2)
        plan = self.plan()
        old_handle = owner.select(plan)
        lean = self.worker()
        wrong = json.loads(plan.request)
        wrong['quota'] = 2
        wrong['members'][0]['message'] = wrong['members'][1]['message']
        control = replace(plan, request=canonical(wrong), source_kind='primitive-control')
        pending, contending, release = Event(), Event(), Event()
        delayed = local()

        def gate_read(incoming, outgoing, errors, timeout):
            if incoming and getattr(delayed, 'active', False):
                pending.set()
                if not release.wait(5):
                    raise AssertionError('missing overlap release')
            return select(incoming, outgoing, errors, timeout)

        def old(frame):
            delayed.active = frame['invocation']['operation'] == 'aggregate'
            return lean(frame)

        def new(frame):
            contending.set()
            return lean(frame)

        with (patch('nu8_parallel_batch_session.select.select', side_effect=gate_read),
              patch('nu8_parallel_batch_owner.os.urandom', return_value=bytes(range(1, 33))),
              ThreadPoolExecutor(2) as pool):
            first = pool.submit(owner.run, old_handle, old)
            try:
                self.assertTrue(pending.wait(15))
                second = pool.submit(owner.run, owner.select(control), new)
                self.assertTrue(contending.wait(5))
                self.assertTrue(lean.lock.locked())
            finally:
                release.set()
            abandoned = first.result(timeout=15)
            rejected = second.result(timeout=15)
        self.assertEqual((abandoned['reason'], abandoned['conditionalRanges']), ('stale-binding', []))
        self.assertEqual((rejected['status'], rejected['conditionalRanges']), ('rejected', []))
        self.assertEqual(rejected['chunks'][0]['individual'], [False, True])
        retired, current = owner.transcript()['issued']
        self.assertEqual((retired['outcome'], retired['trial']['allocation'], retired['aggregateReply']),
                         ('abandoned', bytes(range(1, 33)).hex(), None))
        self.assertIs(current['aggregateReply']['aggregate'], False)

        previous_keys = json.loads((self.out / 'lean.replies').read_bytes().splitlines()[0])
        other = Session(1)
        mismatched = other.run(other.select(plan), lambda _: previous_keys)
        self.assertEqual(mismatched['reason'], 'lean-association')
        self.assertEqual(other.transcript()['issued'], [])

    def test_offline_reader_rejects_integral_aggregate_boolean_and_boolean_ticket(self):
        owner = Session(1)
        plan = self.plan()
        with patch('nu8_parallel_batch_owner.os.urandom', return_value=bytes(range(1, 33))):
            report = self.run_group(owner, plan)
        owner.close()
        (self.out / 'native.requests').touch()
        (self.out / 'native.replies').touch()

        def readback(ledger):
            return _check_session(ledger, [dict(name='offline', report=report)],
                                  [('offline', plan, [True, True], [2], None)],
                                  _ReadFrames(self.out, 'lean'), _ReadFrames(self.out, 'native'))

        self.assertEqual(readback(owner.transcript())['aggregateOpportunities'], 1)
        mutated_ledger = owner.transcript()
        mutated_ledger['issued'][0]['epoch'] = True
        with self.assertRaisesRegex(ValueError, 'linearized ticket and exact result association'):
            readback(mutated_ledger)

        reply_path = self.out / 'lean.replies'
        replies = [json.loads(row) for row in reply_path.read_bytes().splitlines()]
        aggregate, = [r for r in replies if r['invocation']['operation'] == 'aggregate']
        aggregate['result']['aggregate'] = 1
        reply_path.write_bytes(b''.join(canonical(r) + b'\n' for r in replies))
        with self.assertRaisesRegex(ValueError, 'same Lean equation receipt'):
            readback(owner.transcript())

    def test_live_native_compare_accepts_genuine_exchange_and_refuses_mutations(self):
        plan = Plan.from_trial(self.original, 'audit', 2, 2, 'compare')
        with (RETAINED / 'native.requests').open('rb') as stream:
            opening = json.loads(stream.readline())
        lean_replies = {}

        def record_lean(frame):
            response = self.worker()(frame)
            lean_replies[canonical(frame)] = response
            return response

        def exchange(lean, path=(), value=None):
            replay = _ReadFrames(RETAINED, 'native')

            def native(frame):
                reply = replay(frame)
                if path and 'step' in reply:
                    target = reply
                    for key in path[:-1]:
                        target = target[key]
                    target[path[-1]] = value
                return reply

            with patch('nu8_parallel_batch_owner.token_hex', return_value=opening['session']):
                owner = Session(1)
            report = owner.run(owner.select(plan), lean, native)
            replay.end()
            return report

        accepted = exchange(record_lean)
        self.assertEqual((accepted['status'], accepted['reason'], accepted['publication']),
                         ('accepted', None, 'none'))
        self.assertEqual(accepted['chunks'][0]['individual'], [True, True])

        for path, value, reason in (
                (('reason',), 'quota', 'native-equation-mismatch'),
                (('reason',), 'rng-contract', 'native-equation-mismatch'),
                (('chunk', 'individual', 0), 1, 'native-equation-mismatch'),
                (('chunk', 'individual', 0), False, 'native-equation-mismatch'),
                (('chunk', 'fallback'), True, 'native-equation-mismatch'),
                (('chunk', 'fallback'), 0, 'native-equation-mismatch'),
                (('chunk', 'discrepancy'), True, 'native-equation-mismatch'),
                (('chunk', 'discrepancy'), 0, 'native-equation-mismatch'),
                (('chunk', 'aggregate'), 1, 'native-equation-mismatch'),
                (('chunk', 'randomBytes'), 32.0, 'native-equation-mismatch'),
                (('rngBytes',), 32.0, 'native-equation-mismatch'),
                (('chunk', 'aggregateNs'), True, 'native-equation-mismatch'),
                (('chunk', 'individualNs'), -1, 'native-equation-mismatch'),
                (('prefix',), 2.0, 'native-association'),
                (('step', 'serial'), False, 'native-association'),
                (('chunk', 'start'), False, 'native-association'),
                (('allocation',), '', 'allocation-size')):
            with self.subTest(path=path, value=value):
                declined = exchange(lambda frame: lean_replies[canonical(frame)], path, value)
                self.assertEqual((declined['status'], declined['reason'], declined['conditionalRanges']),
                                 ('operational', reason, []))

    def test_live_native_compare_checks_remaining_fallback_quota(self):
        plan = Plan.from_trial(self.original, 'conditional', 1, 1, 'compare')
        request = json.loads(plan.request)
        first, second = request['members']
        first['message'], second['message'] = second['message'], first['message']
        control = replace(plan, request=canonical(request), source_kind='primitive-control')

        for second_reason, expected in (('quota', 'quota'), (None, 'native-equation-mismatch')):
            with self.subTest(second_reason=second_reason):
                def native(frame):
                    if 'request' in frame:
                        return frame
                    start = frame['start']
                    fallback = start == 0
                    chunk = dict(start=start, count=1, aggregate=False,
                                 individual=[False] if fallback else [], fallback=fallback, discrepancy=False,
                                 randomBytes=16, aggregateNs=1, individualNs=int(fallback))
                    return dict(step=frame, chunk=chunk, prefix=1, allocation=f'{start + 1:02x}' * 16,
                                rngBytes=16, reason=None if fallback else second_reason)

                owner = Session(2)
                report = owner.run(owner.select(control), self.worker(), native)
                first_chunk, last_chunk = report['chunks']
                self.assertEqual((report['status'], report['reason'], report['conditionalRanges']),
                                 ('operational', expected, []))
                self.assertEqual((first_chunk['individual'], first_chunk['fallback']), ([False], True))
                self.assertEqual(last_chunk['individual'], [])
                first_ticket, last_ticket = owner.transcript()['issued']
                self.assertEqual(first_ticket['outcome'], 'equation')
                self.assertEqual(last_ticket['outcome'], 'equation' if expected == 'quota' else expected)
                if expected == 'quota':
                    self.assertIs(last_chunk['aggregate'], False)
                    self.assertEqual(last_ticket['equation']['native']['reason'], 'quota')

    def test_live_native_compare_checks_skipped_individual_and_preserves_aborts(self):
        plan = Plan.from_trial(self.original, 'conditional', 2, 0, 'compare')
        _, good = map(json.loads, (RETAINED / 'native.replies').read_bytes().splitlines())

        for reason, unexpected_individual in (
                (None, False), (None, True), ('entropy', False), ('draw-check', False),
                ('rng-contract', False), ('transport-eof', False)):
            with self.subTest(reason=reason, unexpected_individual=unexpected_individual):
                def native(frame):
                    if 'request' in frame:
                        return frame
                    if reason == 'transport-eof':
                        raise WorkerError(reason)
                    allocation = {'entropy': None, 'draw-check': '00' * 32}.get(reason, good['allocation'])
                    chunk = dict(good['chunk'], aggregate=True if reason is None else None, individualNs=0,
                                 individual=[True, True] if unexpected_individual else [],
                                 randomBytes=0 if allocation is None else 32)
                    return dict(good, step=frame, chunk=chunk, allocation=allocation,
                                rngBytes={None: 32, 'rng-contract': 24}.get(reason, 0), reason=reason)

                owner = Session(1)
                report = owner.run(owner.select(plan), self.worker(), native)
                expected = 'native-equation-mismatch' if unexpected_individual else reason
                self.assertEqual((report['status'], report['reason'], report['conditionalRanges']),
                                 ('operational', expected, []) if expected else ('accepted', None, [[0, 2, 0]]))
                [ticket] = owner.transcript()['issued']
                self.assertEqual(ticket['outcome'], expected or 'equation')
                self.assertEqual(report['chunks'][0]['individual'], [])

    def test_individual_reports_hold_exact_delivery_or_failure(self):
        owner = Session(1)
        plan = self.plan('audit', 2, 2)

        def lose_individual(frame):
            if frame['invocation']['operation'] == 'individual':
                raise WorkerError('transport-eof')
            return self.worker()(frame)

        with patch('nu8_parallel_batch_owner.os.urandom', return_value=bytes(range(1, 33))):
            lost = owner.run(owner.select(plan), lose_individual)
        delivered = self.run_group(owner, self.plan('serial', 2, 2))
        snapshot = owner.transcript()
        self.assertEqual(snapshot['reports'], [lost, delivered])
        failed, = lost['chunks']
        [issued] = snapshot['issued']
        self.assertEqual((lost['reason'], failed['individualError'], failed['individual'], failed['ticket']),
                         ('transport-eof', 'transport-eof', [], issued['serial']))
        self.assertTrue(issued['aggregateReply']['aggregate'])
        delivered['chunks'][0]['individual'][0] = False
        snapshot['reports'][1]['chunks'][0]['individual'].clear()
        snapshot['issued'][0]['trial']['allocation'] = None
        reread = owner.transcript()
        self.assertEqual(reread['reports'][1]['chunks'][0]['individual'], [True, True])
        self.assertEqual(reread['issued'][0]['trial']['allocation'], issued['equation']['allocation'])

    def test_zero_and_repeated_allocations_within_and_across_chunks(self):
        for width, fills, expected, reasons in (
                (2, [bytes(32)], [32], ['draw-check']),
                (2, [bytes([3]) * 32], [32], ['draw-check']),
                (1, [bytes([7]) * 16] * 2, [16, 16], ['equation', 'draw-check'])):
            with self.subTest(width=width, reasons=reasons):
                owner = Session(2)
                with patch('nu8_parallel_batch_owner.os.urandom', side_effect=fills) as provider:
                    result = self.run_group(owner, self.plan(width=width))
                records = owner.transcript()['issued']
                self.assertEqual(result['reason'], 'draw-check')
                self.assertEqual([c.args[0] for c in provider.call_args_list], expected)
                self.assertEqual([r['outcome'] for r in records], reasons)
                self.assertEqual([r['equation']['randomBytes'] for r in records], expected)
                self.assertIsNone(records[-1]['equation']['aggregate'])
                self.assertEqual(result['chunks'][-1]['individual'], [])

    def test_entropy_unavailable_and_serial_continuation(self):
        owner = Session(1)
        with patch('nu8_parallel_batch_owner.os.urandom', side_effect=OSError('provider unavailable')) as provider:
            failed = self.run_group(owner, self.plan())
            healthy = self.run_group(owner, self.plan('serial', 2, 2))
        provider.assert_called_once_with(32)
        self.assertEqual((failed['status'], failed['reason']), ('operational', 'entropy'))
        self.assertEqual((healthy['status'], healthy['publication']), ('accepted', 'none'))
        [ticket] = owner.transcript()['issued']
        self.assertEqual(ticket['outcome'], 'entropy')
        equation = ticket['equation']
        self.assertEqual((equation['randomBytes'], equation['allocation'], equation['aggregate']), (0, None, None))

    def test_bad_middle_charges_only_prefix_not_valid_suffix(self):
        plan = self.plan('audit', 3, 3)
        q = json.loads(plan.request)
        first, second = q['members']
        malformed = dict(second, signature=second['signature'][:64] + 'ff' * 32)
        q['members'] = [first, malformed, dict(second, index=2)]
        control = replace(plan, request=canonical(q), source_kind='primitive-control')
        owner = Session(1)
        with patch('nu8_parallel_batch_owner.os.urandom', return_value=bytes([9]) * 16) as provider:
            result = self.run_group(owner, control)
        provider.assert_called_once_with(16)
        [entry] = owner.transcript()['issued']
        self.assertEqual((entry['equation']['prefix'], entry['equation']['randomBytes']), (1, 16))
        self.assertEqual((result['status'], result['chunks'][0]['individual']), ('rejected', [True, False, True]))

    def test_publication_barrier_and_toy_nonimplication(self):
        residuals, coefficients = [1, 2], [1, 2]
        self.assertEqual(sum(r * c for r, c in zip(residuals, coefficients, strict=True)) % 5, 0)
        self.assertTrue(all(r != 0 for r in residuals))
        report = self.run_group(Session(1), self.plan())
        self.assertEqual(report['conditionalRanges'], [[0, 2, 0]])
        self.assertEqual((report['chunks'][0]['individual'], report['publication']), ([], 'none'))


if __name__ == '__main__':
    RETAINED = Path(sys.argv.pop(1))
    unittest.main()
