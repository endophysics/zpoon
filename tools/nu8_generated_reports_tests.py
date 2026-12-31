#!/usr/bin/env python3
"""Focused regressions for generated selection and Script report consumers."""
from hashlib import sha256
from io import BytesIO
from types import SimpleNamespace
import unittest

from nu8_generated_forks import _paired
from nu8_generated_challenges import _observation
from nu8_generated_reduction import ObservationFailure
from nu8_generated_selection import bound_reply
from nu8_parallel_history import _dispatch
from nu8_parallel_schedule import check_schedule
from nu8_reports import IncompleteReport, PAYLOAD_BYTES, PROTOCOL, SpoolArray, captured
from nu8_script_read import history_reports
from nu8_transition_state import validate_installed
from v7_digest_json import encoded


def frames(invocation, body, *, committed=False, operation=None):
    logical = encoded(body)
    payload = logical[:-1]
    envelope = dict(protocol=PROTOCOL, invocation=invocation)
    owner = body['owner'] if 'owner' in body else [body['session'], body['generation']]
    result = dict(envelope, event='outcome', owner=owner, status=body['status'],
                  progress=body['progress'], committed=committed)
    if operation is not None:
        result['operation'] = operation
    outcome = encoded(result)
    chunks = [encoded(dict(envelope, event='chunk', offset=i, hex=payload[i:i + PAYLOAD_BYTES].hex()))
              for i in range(0, len(payload), PAYLOAD_BYTES)]
    complete = encoded(dict(envelope, event='complete', bytes=len(payload),
                            highWater=dict(inputFrameBytes=0, outputPayloadBytes=min(len(payload), PAYLOAD_BYTES),
                                           outputFrameBytes=max(map(len, [outcome, *chunks])))))
    return outcome + b''.join(chunks), complete, sha256(logical).hexdigest()


class ReportConsumers(unittest.TestCase):
    def test_receipt_is_logical_and_pair_compares_last_spooled_row(self):
        def stream(session, last):
            body = dict(owner=[session, 0, 0], status='checked', progress=0,
                        state={'entries': list(range(33)) + [last]},
                        attempts=[{'shielded': [{'request': {'scope': {'owner': {'session': session}}}}]}])
            physical, complete, expected = frames(0, body)
            row = ['genesis-replay', sha256(b'').hexdigest(), expected]
            got = bound_reply(captured(BytesIO(physical + complete)), row, row[0], b'')
            self.assertIsInstance(got['state']['entries'], SpoolArray)
            wrong = [*row[:2], sha256(physical.split(b'\n', 1)[0] + b'\n').hexdigest()]
            with self.assertRaisesRegex(ValueError, 'case binding'):
                bound_reply(captured(BytesIO(physical + complete)), wrong, row[0], b'')
            yield None, got, None
            yield None, None, session

        roster = SimpleNamespace(steps=[])
        self.assertEqual(_paired(roster, [stream(7, 42), stream(8, 42)]), [7, 8])
        with self.assertRaisesRegex(ValueError, 'value mismatch'):
            _paired(roster, [stream(7, 42), stream(8, 41)])

    def test_script_and_challenge_truncation_is_not_an_outcome(self):
        startup = dict(session=7, generation=0, progress=0, status='initialized')
        start, start_end, pin = frames(0, startup)
        published = dict(session=7, generation=1, progress=1, status='ok')
        tail, tail_end, tail_pin = frames(1, published, committed=True)
        truncated = start + start_end + tail
        self.assertEqual(list(history_reports(BytesIO(truncated + tail_end), [pin, tail_pin])), [startup, published])
        script = history_reports(BytesIO(truncated), [pin, tail_pin])
        self.assertEqual(next(script), startup)
        with self.assertRaises(IncompleteReport) as err:
            next(script)
        self.assertTrue(err.exception.committed)
        self.assertEqual(err.exception.invocation, 1)
        q = encoded({'op': 'advance'})
        report = captured(BytesIO(truncated))
        bound_reply(report, ['genesis-replay', sha256(b'').hexdigest(), pin], 'genesis-replay', b'')
        with self.assertRaises(ObservationFailure) as error, _observation('selector', 'association'):
            bound_reply(report, ['advance', sha256(q).hexdigest(), tail_pin], 'advance', q)
        self.assertEqual(error.exception.detail['classification'], 'operational')
        self.assertIn('publication committed', error.exception.detail['reason'])

    def test_selection_receipt_binds_reported_publication_operation(self):
        reply = dict(owner=[7, 1, 0], status='checked', progress=0, operation='detach')
        physical, complete, pin = frames(0, reply, operation='detach', committed=True)
        for op in ('detach', 'policy'):
            with self.subTest(op=op):
                q = encoded(dict(op=op))
                evidence = captured(BytesIO(physical + complete))
                row = ['command', sha256(q).hexdigest(), pin]
                if op == 'detach':
                    self.assertEqual(bound_reply(evidence, row, row[0], q), reply)
                else:
                    with self.assertRaisesRegex(ValueError, 'reported operation'):
                        bound_reply(evidence, row, row[0], q)

    def test_legacy_script_is_explicit_and_needs_no_stream_receipts(self):
        reply = dict(session=7, generation=0, progress=0, status='initialized')
        self.assertEqual(list(history_reports(BytesIO(encoded(reply)), None)), [reply])
        physical, complete, _ = frames(0, reply)
        with self.assertRaisesRegex(ValueError, 'missing streamed Script report receipts'):
            next(history_reports(BytesIO(physical + complete), None))

    def test_reference_join_rejects_missing_spooled_coin_and_nonboolean_membership(self):
        coins = [dict(hash='ab', index=i, created=1, payload={'kind': 'pq'}) for i in range(34)]
        pools = ('sprout', 'sapling', 'orchard', 'ironwood')
        maps = {p + kind: [['aa', 'aa']] if kind == 'Anchors' else []
                for p in pools for kind in ('Anchors', 'Nullifiers')}
        utxos = [dict(hash=c['hash'], index=c['index'], expected=c, value=c,
                      spent=False, probeSpent=False, probeCreated=True, exclusion=None) for c in coins]
        ref = dict(footprint=dict(utxos=utxos, anchors=[{'aa': True, 'bb': False} for _ in pools],
                                 nullifiers=[{} for _ in pools]), height=1, headerWork=[2, 3],
                   installedWork=dict(finalizedHeight=0, firstNonFinalized=1, partial='3'))

        def state(entries):
            reply = dict(session=7, generation=0, progress=0, status='initialized',
                         observed=dict(entries=entries, historical={'maps': maps}))
            physical, complete, _ = frames(0, reply)
            return next(captured(BytesIO(physical + complete))).body['observed']

        validate_installed(state(coins), ref)
        with self.assertRaisesRegex(ValueError, 'footprint versus candidate UTXO'):
            validate_installed(state(coins[:-1]), ref)
        ref['footprint']['anchors'][1]['bb'] = 0
        with self.assertRaisesRegex(ValueError, 'incorrect installed sapling anchor membership'):
            validate_installed(state(coins), ref)

    def test_schedule_reads_spooled_waves_without_dropping_last_task(self):
        old = [dict(transaction=i, input=0, events=[]) for i in range(34)]
        tasks = [dict(family='old', slot=i, occurrence=i, input=0, operations=0, status='ok',
                      requestBytes=0, responseBytes=0, retainedBytes=2, speculative=False, extra=None,
                      dispatchNs=i // 2 * 4, startNs=i // 2 * 4 + 1, endNs=i // 2 * 4 + 2,
                      joinNs=i // 2 * 4 + 3) for i in range(len(old))]
        collector = dict(session=7, generation=1, workers=2, startedNs=0, finishedNs=70, tasks=tasks, stages=[])
        attempt = dict(generation=1, scope={'session': 7, 'generation': 1}, old=old, parallel=collector)

        def report():
            physical, complete, _ = frames(0, dict(session=7, generation=1, status='ok', progress=1,
                                                    attempts=[attempt]), committed=True)
            return next(captured(BytesIO(physical + complete))).body['attempts'][0]

        spooled = report()
        self.assertIsInstance(spooled['parallel']['tasks'], SpoolArray)
        self.assertEqual(check_schedule(spooled, 2), check_schedule(attempt, 2))
        self.assertEqual(check_schedule(spooled, 2)['maxLive'], 2)
        plan = dict(jobs=dict(legacyV7=[], pqV7=[], shielded=[], recovery=[],
                              oldScript=[{'occurrence': i, 'index': 0} for i in range(len(old))]))
        _dispatch(plan, spooled, spooled['parallel'], 2)
        plan['jobs']['oldScript'][-1]['occurrence'] -= 1
        with self.assertRaisesRegex(ValueError, 'scheduled foreign input'):
            _dispatch(plan, spooled, spooled['parallel'], 2)
        tasks[-1]['occurrence'] -= 1
        with self.assertRaisesRegex(ValueError, 'task site, charge or wire counter'):
            check_schedule(report(), 2)


if __name__ == '__main__':
    unittest.main()
