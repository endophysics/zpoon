"""Focused owned-runtime controls, with deterministic coins only in this test file."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from dataclasses import replace
from io import BytesIO
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Barrier, Event
import unittest
from unittest.mock import patch

from nu8_parallel_batch_focus import _original
from nu8_parallel_batch_owner import Plan, Refusal, Session, _Ticket, canonical
from nu8_parallel_batch_session import Frames, ROOT, WORKER, _launch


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
        p = subprocess.Popen([sys.executable, '-c', 'import sys; sys.stdin.buffer.read()'],
                             stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        frames = Frames(p, BytesIO(), BytesIO())
        try:
            def timeout_aggregate(request):
                return (frames if request['operation'] == 'aggregate' else self.worker())(request)

            plan = self.plan()
            self.worker()(dict(operation='prefix', members=json.loads(plan.request)['members']))
            with patch('nu8_parallel_batch_session.TIMEOUT', 0.05):
                lost = owner.run(owner.select(plan), timeout_aggregate)
            self.assertEqual((lost['reason'], lost['conditionalRanges']), ('transport-timeout', []))
        finally:
            frames.close()
        retried = self.run_group(owner, plan)
        self.assertEqual(retried['conditionalRanges'], [[0, 2, 1]])
        self.assertEqual(self.run_group(owner, plan)['reason'], 'attempt-budget')
        owner.close()
        with self.assertRaisesRegex(Refusal, 'session-closed'):
            owner.select(plan)
        fresh = Session(1)
        self.assertNotEqual(fresh.transcript()['session'], owner.transcript()['session'])
        lost_record, _ = owner.transcript()['issued']
        self.assertEqual((lost_record['outcome'], lost_record['equation']['randomBytes']),
                         ('transport-timeout', 32))

    def test_abandon_rollback_and_same_tip_return(self):
        owner = Session(1)
        plan = self.plan()
        original = owner.select(plan)
        inflight, release = Event(), Event()
        lean = self.worker()

        def blocked(request):
            if request['operation'] == 'aggregate':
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
        equation = owner.transcript()['issued'][0]['equation']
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
