#!/usr/bin/env python3
"""Targeted reader controls using genuine exchanges from the publication packet.

Usage: python3 tools/nu8_parallel_batch_publication_tests.py PACKET
Default: apply local semantic overlays to complete captures without running actors.
The separate actor subcommand runs original and deliberately altered provider
exchanges in one real worker session with local RedPallas comparison.
Set NU8_TRANSITION_PACKET and select TypedTransitionReadback to exercise
schema-1 overlays on the original transition-query captures.
"""
import argparse
from copy import deepcopy
import os
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from bonsai_session import Session
from nu8_acceptance_projection import _patch
from nu8_reports import captured, iter_wire
from nu8_parallel_batch_publication import (
    LOCK, Block, Group, LANES, RECOVERY_CONTROL, RECOVERY_REFUSAL, ROOT, attempt, batch_report,
    check_attempt, check_failure, check_lane, check_publication_ticket, check_recovery_control, checked_inputs,
    decode, equal, header, hx, positive, read_report, recovery, seal, state_check, steps, wire,
)
from report_transport import cause_schema


def lane_reports(packet, lane):
    with (packet / 'lanes' / lane / 'replies.jsonl').open('rb') as stream:
        reports = captured(stream)
        read_report(reports)
        for step, report in zip(steps(lane), reports, strict=True):
            yield step, report.body


class PublicationReadback(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inputs = checked_inputs(PACKET / 'inputs')
        for lane in ('serial', 'selection'):
            check_lane(PACKET / 'lanes' / lane, lane, cls.inputs['legacy'], {})
        for step, body in lane_reports(PACKET, 'mixed'):
            if step.label == 'late-abort':
                cls.positive_step = step
                cls.residual = body['attempts'][1]
                cls.residual_schema = cause_schema(body, None)
            elif step.label == 'exhausted-replacement':
                cls.exhausted, = body['attempts']
                cls.exhausted_expectation, = step.attempts
                cls.exhausted_schema = cause_schema(body, None)
        for step, body in lane_reports(PACKET, 'serial'):
            if step.label == 'original-h601':
                cls.original, = body['attempts']
            elif step.label == 'healthy-h602':
                cls.pq, = body['attempts']
                cls.pq_schema = cause_schema(body, None)

    def read_attempt(self, observed, genuine, expected):
        blocks, _, _, consensus, ancestry = self.inputs['legacy']
        if genuine is self.exhausted:
            schema = self.exhausted_schema
        elif genuine is self.pq:
            schema = self.pq_schema
        else:
            schema = self.residual_schema
        check_attempt(observed, expected, blocks[expected.name], LANES['mixed'],
                      genuine['scope']['session'], genuine['generation'], ancestry[expected.name][0],
                      consensus, schema=schema)

    def reject(self, genuine, expected, mutate, reason):
        with self.assertRaisesRegex(ValueError, reason):
            self.read_attempt(mutate(genuine), genuine, expected)

    def test_lane_rejects_review_tampering_even_without_file_seals(self):
        def omit_instances(at):
            return _patch(at, ('shielded', 0, 'response', 'residual', 'calls', 0, 'args', 'instances'), [])

        def consistent_binding_message(at):
            frame, = at['shielded']
            other = frame['request']['bundle']['actions'][0]['auth']['message']
            changed = _patch(frame, ('request', 'bundle', 'binding', 'message'), other)
            changed = _patch(changed, ('response', 'request'), changed['request'])
            changed = _patch(changed, ('response', 'residual', 'calls', -1, 'args', 'message'), other)
            return _patch(at, ('shielded', 0), changed)

        def null_legacy(at):
            return _patch(at, ('transparent', 'legacy'), [None, None])

        def null_old(at):
            return _patch(at, ('old',), [None])

        path = PACKET / 'lanes/mixed'
        check_lane(path, 'mixed', self.inputs['legacy'], {})
        for mutate, reason in ((omit_instances, 'reached proof instances'),
                               (consistent_binding_message, 'original shielded request'),
                               (null_legacy, 'legacy trace'),
                               (null_old, 'old script trace')):
            with self.subTest(mutation=mutate.__name__):
                def change(step, body):
                    return _patch(body, ('attempts', 1), mutate) if step.label == 'late-abort' else body

                with self.assertRaisesRegex(ValueError, 'mixed/late-abort: .*' + reason):
                    check_lane(path, 'mixed', self.inputs['legacy'], {}, control=change)

    def test_residual_cannot_replace_instances_binding_or_source_sites(self):
        expected = self.positive_step.attempts[1]
        self.read_attempt(self.residual, self.residual, expected)
        for control in ('reordered-instances', 'binding-key', 'omitted-binding', 'extra-individual',
                        'leaked-local-individual', 'duplicate', 'omitted', 'reordered', 'message', 'span', 'foreign-owner'):
            with self.subTest(control=control):
                row = self.residual
                frame, = row['shielded']
                request, residual = frame['request'], frame['response']['residual']
                actions = request['bundle']['actions']
                spans = request['scope']['records']
                reason = 'original shielded request'
                if control == 'reordered-instances':
                    residual = _patch(residual, ('calls', 0, 'args', 'instances'), lambda x: x[::-1])
                    reason = 'reached proof instances'
                elif control == 'binding-key':
                    other = actions[0]['rk']
                    residual = _patch(dict(residual, derived=other), ('calls', -1, 'args', 'key'), other)
                    reason = 'Binding key'
                elif control == 'omitted-binding':
                    residual = dict(residual, calls=residual['calls'][:-1])
                    reason = 'Binding key'
                elif control == 'extra-individual':
                    calls = residual['calls']
                    residual = dict(residual, calls=[calls[0], self.original['shielded'][0]['response']['calls'][1], *calls[1:]])
                    reason = 'individual decisions'
                elif control == 'leaked-local-individual':
                    row = dict(row, redpallas=[*row['redpallas'], {'role': 'actionSignature', 'index': 0}])
                    reason = 'local signature dispatch'
                elif control == 'duplicate':
                    request = _patch(request, ('bundle', 'actions', 1), actions[0])
                elif control == 'omitted':
                    request = _patch(request, ('bundle', 'actions'), actions[:-1])
                elif control == 'reordered':
                    request = _patch(request, ('bundle', 'actions'), actions[::-1])
                elif control == 'message':
                    request = _patch(request, ('bundle', 'actions', 1, 'auth', 'message'), actions[0]['auth']['message'])
                elif control == 'span':
                    request = _patch(request, ('scope', 'records', 1), spans[0])
                else:
                    request = _patch(request, ('scope', 'owner', 'generation'), lambda n: n + 1)
                row = _patch(row, ('shielded', 0), dict(frame, request=request,
                                                       response=dict(frame['response'], request=request, residual=residual)))
                with self.assertRaisesRegex(ValueError, reason):
                    self.read_attempt(row, self.residual, expected)

    def test_economics_trees_and_history_require_independent_expectations(self):
        def wrong_parent_and_spent(at):
            parent = at['resolution']['parent']
            spend = at['resolution']['rows'][1]['spent'][0]
            i = next(i for i, r in enumerate(parent['entries']) if r['coin']['hash'] == spend['hash'])
            changing = str(int(spend['value']) + 1)
            changed = _patch(at, ('resolution', 'parent', 'entries', i, 'coin', 'value'), changing)
            return _patch(changed, ('resolution', 'rows', 1, 'spent', 0, 'value'), changing)

        def changed_tree_operand_and_echo(at):
            changed = _patch(at, ('action', 0, 'request', 'left'), '00' * 32)
            return _patch(changed, ('action', 0, 'replies', 0, 'request', 'left'), '00' * 32)

        for mutate, reason in (
            (wrong_parent_and_spent, 'checked resolver parent'),
            (lambda at: _patch(at, ('resolution', 'childReserve'), '0'), 'resolution childReserve'),
            (lambda at: dict(at, sapling=[]), 'sapling tree trace'),
            (changed_tree_operand_and_echo, 'action tree trace'),
            (lambda at: _patch(at, ('history', 'root'), '00' * 32), 'independently reconstructed MMR'),
        ):
            with self.subTest(reason=reason):
                self.reject(self.residual, self.positive_step.attempts[1], mutate, reason)

    def test_pq_charges_and_recovered_plaintext_are_checked(self):
        def substituted_pq_message(at):
            return _patch(at, ('transparent', 'pq', 0, 'message'), '00' * 32)

        def forged_recovery(at):
            exchange, = at['recovery']
            response = _patch(exchange['response'], ('recoveredOutputs', 0, 'value'), lambda value: value + 1)
            # This control must also update the native response's one framed
            # scalar. The genuine response here has exactly two original notes.
            frame = b''.join(iter_wire(response))
            return _patch(at, ('recovery', 0),
                          dict(exchange, response=response, responseFrame=frame.decode(), responseBytes=len(frame)))

        self.read_attempt(self.pq, self.pq, attempt('h602'))
        for mutate, reason in (
            (substituted_pq_message, 'PQ trace'),
            (lambda at: _patch(at, ('charges', 'dynamic'), 0), 'exact script charges'),
            (forged_recovery, 'recovered output mismatch'),
        ):
            with self.subTest(reason=reason):
                self.reject(self.pq, attempt('h602'), mutate, reason)

    def test_live_stage_failure_cannot_be_read_as_authorized_or_constructed(self):
        self.read_attempt(self.exhausted, self.exhausted, self.exhausted_expectation)
        stages = self.residual['stages']
        self.reject(self.exhausted, self.exhausted_expectation, lambda at: dict(at, stages=stages),
                    'authorization/construction barrier')

    def test_allocation_history_and_failed_prefix_are_immutable(self):
        lane = LANES['quota']
        session, generation = 93, 7
        a, b = bytes([1] * 16).hex(), bytes([2] * 16).hex()
        row = dict(sequence=0, generation=generation, mode='conditional', invocation=6, group=0,
                   chunk=0, members=[0], prefix=1, history='', allocation=a, randomBytes=16,
                   aggregate=False, abort=None, loss=None, individual=[False])
        rows = [row, dict(row, sequence=1, chunk=1, members=[1], history=a, allocation=b, individual=None)]
        report = dict(session=session, mode='conditional', entropy='os-after-freeze', cap=2,
                      width=1, quota=1, attempts=2, pending=0, aggregateCalls=2, individualCalls=1,
                      logicalCoefficientBytes=32, rows=rows)
        plan = [(generation, (Group((0,), False, 1, (False,)), Group((1,), False, 1)))]
        batch_report(report, lane, session, 'conditional', [], plan, 'two ordered chunks')
        for control in ('repeated', 'zero', 'fresh-history', 'forged-truth', 'other-group'):
            with self.subTest(control=control):
                damaged = deepcopy(report)
                next_row = damaged['rows'][1]
                if control == 'repeated':
                    next_row['allocation'] = a
                elif control == 'zero':
                    next_row['allocation'] = '00' * 16
                elif control == 'fresh-history':
                    next_row['history'] = b
                elif control == 'forged-truth':
                    next_row['individual'] = [True]
                    damaged['individualCalls'] = 2
                else:
                    next_row['invocation'] += 1
                with self.assertRaisesRegex(ValueError, 'coefficient screening|batch row|unrelated invocation'):
                    batch_report(damaged, lane, session, 'conditional', [], plan, control)
        with self.assertRaisesRegex(ValueError, 'immutable charged rows'):
            batch_report(dict(report, rows=rows[1:], attempts=1, aggregateCalls=1), lane, session,
                         'conditional', rows, [], 'refunding a negative opportunity')
        with self.assertRaisesRegex(ValueError, 'batch totals'):
            batch_report(dict(report, pending=False), lane, session, 'conditional', [], plan,
                         'replacing a count with a boolean')
        with self.assertRaisesRegex(ValueError, 'duplicate JSON key'):
            decode(b'{"attempts":2,"attempts":0}\n')


@unittest.skipUnless(os.environ.get('NU8_TRANSITION_PACKET'), 'requires the recorded transition packet')
class TypedTransitionReadback(unittest.TestCase):
    """Reuse the original block and stage records; overlay only new wire coordinates."""
    root = Path(os.environ.get('NU8_TRANSITION_PACKET', ''))

    def recorded(self, stem):
        return decode((self.root / 'Campaign' / (stem + '.json')).read_bytes())

    def typed(self, body, raw, cause):
        row, = body['attempts']
        trace = dict(row, raw=hx(raw), phase='modern', session=body['session'])
        if cause is None:
            trace['block'] = header(raw)
        else:
            trace.update(cause=cause, reason='diagnostic intentionally rewritten')
        return dict(body, causeSchema=1, cause=cause, reason='different terminal diagnostic', attempts=[trace])

    def test_full_batch_attempt_success_and_subsidy_refusal(self):
        co = decode((ROOT / 'profiles/configured-regtest-nu7.json').read_bytes())['consensus']
        co['activations']['nu8'] = 600
        for stem, name, parent, cause in (
            ('cold-01-h601', 'h601', 'h600', None),
            ('expired-10-h602-wrong-subsidy', 'h602-wrong-subsidy', 'h601',
             dict(category='rejected', code='subsidy', txIndex=0)),
        ):
            original = self.recorded(stem)
            raw = (self.root / 'MixedFixtures' / (name + '.raw')).read_bytes()
            row, = original['attempts']
            specimen = Block(raw, row['receivedAt'], parent)
            expected = attempt(name, status='ok' if cause is None else 'rejected',
                               reason='' if cause is None else 'funding', code=cause and cause['code'])
            session, generation, height = original['session'], row['generation'], row['height']
            check_attempt(row, expected, specimen, LANES['serial'], session, generation, height, co, schema=0)
            typed, = self.typed(original, raw, cause)['attempts']
            check_attempt(typed, expected, specimen, LANES['serial'], session, generation, height, co, schema=1)
            for key, value in (('session', session + 1), ('phase', 'historical'), ('raw', '00' * 32),
                               ('block', '00' * 32) if cause is None else
                               ('cause', dict(cause, code='coinbase-deposits'))):
                with self.subTest(case=name, key=key), self.assertRaisesRegex(ValueError, 'identity|typed cause'):
                    check_attempt(dict(typed, **{key: value}), expected, specimen, LANES['serial'],
                                  session, generation, height, co, schema=1)
            if cause is not None:
                for wrong in (dict(cause, txIndex=1), dict(cause, category='operational'), None):
                    with self.assertRaisesRegex(ValueError, 'typed cause'):
                        check_attempt(dict(typed, cause=wrong, reason='funding'), expected, specimen,
                                      LANES['serial'], session, generation, height, co, schema=1)

    def test_historical_phase_is_bound_to_the_original_occurrence(self):
        selector = self.root / 'Proofs/Selector'
        cases = {
            'timeDeferred': (attempt('light506', status='local-future', code='time', category='deferred'),
                             dict(category='deferred', code='time')),
            'checked': (attempt('light506'), None),
        }
        with (selector / 'replies.jsonl').open('rb') as replies, (selector / 'requests.jsonl').open('rb') as sent:
            next(replies)  # startup is not a request
            for line, reply in zip(sent, replies):
                report = decode(reply)
                if not report['attempts'] or report['status'] not in cases:
                    continue
                want, cause = cases.pop(report['status'])
                row, = report['attempts']
                frame = decode(line)['block']
                block = Block(bytes.fromhex(frame['request']['sourceHex']), frame['receivedAt'])
                args = (want, block, LANES['fork'], report['owner'][0], row['generation'], 506, {})
                check_attempt(row, *args, schema=0)
                typed = dict(row, phase='historical', cause=cause)
                check_attempt(typed, *args, schema=1)
                with self.assertRaisesRegex(ValueError, 'attempt session, phase or raw identity'):
                    check_attempt(dict(typed, phase='modern'), *args, schema=1)
                with self.assertRaisesRegex(ValueError, 'historical attempt fields'):
                    check_attempt(typed, *args, schema=0)
                if cause is not None:
                    with self.assertRaisesRegex(ValueError, 'typed cause'):
                        check_attempt(dict(typed, cause=dict(category='operational', code='provider')), *args, schema=1)
                if not cases:
                    break
        self.assertFalse(cases, 'missing historical selector attempts')

    def test_sapling_binding_and_lifetime_distinguish_typed_refusals(self):
        import nu8_local_sapling_cases as sapling

        original = self.recorded('cold-03-h603')
        raw = (self.root / 'MixedFixtures/h603.raw').read_bytes()
        original_attempt, = original['attempts']
        target = next(r for r in sapling.original_rows(raw, 603) if r['spends'])['ordinal']
        # Reuse the original source and owner; the local refusal observations
        # are controlled overlays, not a claim that this accepted block failed.
        local = dict(original_attempt, stages=sapling.FINAL_STAGES[:3], sapling=[], action=[], shielded=[],
                     saplingProofMode='local-sapling', localSapling=[dict(transaction=target, role='binding', accepted=False)])
        session, generation = original['session'], original_attempt['generation']
        binding = dict(category='rejected', code='local-sapling-binding', txIndex=target)
        lifetime = dict(category='quota', code='spend-auth-lifetime', requested=1, available=0, reached=2)
        for status, cause, legacy, site, wrong in (
            ('rejected', binding, 'local-sapling-binding', ('binding', None),
             [dict(binding, txIndex=target + 1), dict(binding, code='local-sapling-spend')]),
            ('operational', lifetime, sapling.CAP, None,
             [dict(lifetime, code='spend-auth-fallback'), dict(lifetime, category='operational')]),
        ):
            body = dict(original, attempts=[dict(local, status=status, reason=legacy)])
            sapling.attempt(body['attempts'][0], raw, 603, generation, 'local', schema=0, session=session,
                            status=status, reason=legacy, failure_site=site)
            typed, = self.typed(body, raw, cause)['attempts']
            sapling.attempt(typed, raw, 603, generation, 'local', schema=1, session=session,
                            status=status, reason=legacy, failure_site=site)
            for other in wrong:
                with self.assertRaisesRegex(ValueError, 'typed cause'):
                    sapling.attempt(dict(typed, cause=other, reason=legacy), raw, 603, generation, 'local',
                                    schema=1, session=session, status=status, reason=legacy, failure_site=site)

    def test_recovery_refusal_binds_the_original_note(self):
        import nu8_transition as transition
        from nu8_transition_reader import candidate

        lane = next(l for l in transition.ALL if l.name == 'funded')
        case = 'live-h602-invalid-note'
        previous = self.recorded('funded-02-live-h601')
        original = self.recorded('funded-03-' + case)
        raw = (self.root / 'MixedFixtures' / (case + '.raw')).read_bytes()
        job = original['attempts'][0]['treeJob'] - 1
        self.assertEqual(candidate(self.root, lane, case, previous, original, job, None), job + 1)
        previous = dict(previous, causeSchema=1, cause=None)
        recovery = dict(category='rejected', code='invalid-note', txIndex=0, itemIndex=0)
        typed = self.typed(original, raw, recovery)
        self.assertEqual(candidate(self.root, lane, case, previous, typed, job, None), job + 1)
        for cause in (dict(recovery, itemIndex=1), dict(category='operational', code='provider')):
            with self.assertRaisesRegex(ValueError, 'typed cause'):
                candidate(self.root, lane, case, previous, self.typed(original, raw, cause), job, None)

    def test_sapling_anchor_deployment_and_ironwood_freshness(self):
        import nu8_transition as transition
        from nu8_transition_reader import candidate
        from nu8_v7_freshness import check_duplicate

        lane = next(l for l in transition.ALL if l.name == 'a500')
        case, = lane.cases[:1]
        previous = self.recorded('a500-boot')
        original = self.recorded('a500-00-a500-unknown-anchors')
        raw = (self.root / 'MixedFixtures/a500-unknown-anchors.raw').read_bytes()
        self.assertEqual(candidate(self.root, lane, case, previous, original, 0, None), 1)
        previous = dict(previous, causeSchema=1, cause=None)
        anchor = dict(category='rejected', code='shielded anchor', pool='sapling')
        typed = self.typed(original, raw, anchor)
        self.assertEqual(candidate(self.root, lane, case, previous, typed, 0, None), 1)
        for cause in (dict(anchor, pool='orchard'), dict(anchor, code='duplicate nullifier'),
                      dict(anchor, revision='postNu63')):
            with self.assertRaisesRegex(ValueError, 'typed cause'):
                candidate(self.root, lane, case, previous, self.typed(original, raw, cause), 0, None)

        original = self.recorded('expired-13-h602-reused-nullifier')
        raw = (self.root / 'MixedFixtures/h602-reused-nullifier.raw').read_bytes()
        owner = [original['session'], original['attempts'][0]['generation']]
        duplicate = dict(category='rejected', code='duplicate nullifier', pool='ironwood')
        check_duplicate(original, owner, hx(raw), 'legacy original nullifier')
        check_duplicate(self.typed(original, raw, duplicate), owner, hx(raw), 'typed original nullifier')
        for cause in (dict(duplicate, pool='sapling'), dict(duplicate, code='shielded anchor')):
            with self.assertRaisesRegex(ValueError, 'typed cause'):
                check_duplicate(self.typed(original, raw, cause), owner, hx(raw), 'wrong freshness cause')


class JointObservationReadback(unittest.TestCase):
    def reply(self, lane, label):
        for step, body in lane_reports(PACKET, lane):
            if step.label == label:
                return body
        self.fail(f'missing recorded {lane}/{label}')

    def test_controlled_recovery_preserves_genuine_exchange_and_nonempty_input(self):
        from nu8_acceptance_projection import _parsed

        block = (PACKET / 'inputs/legacy/h602.raw').read_bytes()
        source = self.reply('serial', 'healthy-h602')['attempts'][0]
        original, = source['recovery']
        frame = wire(RECOVERY_REFUSAL)
        exchange = dict(original, response=RECOVERY_REFUSAL, responseFrame=frame.decode(),
                        responseBytes=len(frame))
        receipt = dict(control=RECOVERY_CONTROL, request=original['request'],
                       originalFrame=original['responseFrame'], deliveredFrame=frame.decode())
        occurrences = _parsed(block)['occurrences']
        recovery(source, 'h602', block, occurrences)
        recovery({'recovery': [exchange]}, 'h602', block, occurrences, refused=True)
        self.assertEqual(check_recovery_control(receipt, exchange, block), original['response'])
        empty = dict(exchange['request'], actions=[])
        for name, trace in [('missing', []), ('success', [original]),
                            ('empty', [dict(exchange, request=empty, requestBytes=len(wire(empty)))])]:
            with self.subTest(control=name):
                with self.assertRaisesRegex(ValueError, 'exact controlled recovery refusal'):
                    recovery({'recovery': trace}, 'h602', block, occurrences, refused=True)
        with self.assertRaisesRegex(ValueError, 'recorded vs delivered'):
            check_recovery_control(dict(receipt, deliveredFrame=original['responseFrame']), exchange, block)
        with self.assertRaisesRegex(ValueError, 'recovery response'):
            check_recovery_control(dict(receipt, originalFrame=frame.decode()), exchange, block)

    def test_publication_rank_and_ticket_ownership(self):
        for lane in ('selection', 'fork'):
            plans = {}
            for step, row in lane_reports(PACKET, lane):
                if step.op == 'plan':
                    plans[step.label] = {k: row[k] for k in ('ticket', 'rank')}
                if step.op != 'publish':
                    continue
                with self.subTest(lane=lane, command=step.label):
                    check_publication_ticket(step, row, plans)
                    issued = plans[step.fields['ticket']]['ticket']
                    if step.fields['stale_owner'] or step.fields['stale_ticket']:
                        reason = 'preserve the fresh plan'
                        wrong_rank, wrong_ticket = issued['rank'], None
                    else:
                        reason = 'issued rank and retire the ticket'
                        wrong_rank, wrong_ticket = 0, issued
                        if step.label == 'switch-across-activation':
                            wrong_rank = plans['only-longer-light']['rank']
                    for wrong in (dict(row, rank=wrong_rank), dict(row, ticket=wrong_ticket)):
                        with self.assertRaisesRegex(ValueError, reason):
                            check_publication_ticket(step, wrong, plans)

    def test_monetary_tickets_cannot_be_substituted_between_checked_and_installed(self):
        path = PACKET / 'lanes/selection'
        published = self.reply('selection', 'installed-spend-state')
        if 'monetary' not in published:
            self.skipTest('the bounded legacy packet did not emit monetary images')
        inputs = checked_inputs(PACKET / 'inputs')['legacy']
        check_lane(path, 'selection', inputs, {})

        def changed(step, row):
            if step.label != 'installed-spend-state':
                return row
            tip = next(t for t in row['checked'] if t['rank'] == row['rank'])
            tickets = tip['monetary']['modernEdges'][-1]['attemptTickets']
            self.assertNotEqual(tickets, row['monetary']['modernEdges'][-1]['attemptTickets'])
            return _patch(row, ('monetary', 'modernEdges', -1, 'attemptTickets'), tickets)

        with self.assertRaisesRegex(ValueError, 'installed-spend-state: .*edge and ticket owner'):
            check_lane(path, 'selection', inputs, {}, control=changed)

    def test_strict_cap_preflight_refuses_even_one_valid_charged_prefix(self):
        strict = self.reply('mixed', 'rechecked-strict')['batch']
        first = strict['rows'][-1]
        gen = first['generation']
        left, right = first['allocation'][:32], first['allocation'][32:]
        full = (Group((0,), prefix=1, individuals=(True,)), Group((1,), prefix=1, individuals=(True,)))

        def chunk(generation, sequence, index, history, allocation):
            return dict(first, sequence=sequence, generation=generation, invocation=first['invocation'] + generation - gen,
                        chunk=index, members=[index], prefix=1, history=history, allocation=allocation,
                        randomBytes=16, individual=[True])

        def report(lane, rows):
            n = len(rows)
            return dict(strict, cap=lane.cap, width=1, quota=2, attempts=n, aggregateCalls=n,
                        individualCalls=n, logicalCoefficientBytes=16 * n, rows=rows)

        audited = [chunk(gen, 0, 0, '', left), chunk(gen, 1, 1, left, right)]
        equal_cap = LANES['strict-cap-equal']
        batch_report(report(equal_cap, audited), equal_cap, strict['session'], 'audit', [],
                     [(gen, full)], 'exact fit')
        for label, earlier in (('initial', []), ('depleted', audited)):
            with self.subTest(label=label):
                lane = LANES['strict-cap-' + label]
                good = report(lane, earlier)
                batch_report(good, lane, strict['session'], 'audit', earlier, [(gen + 1, ())], label)
                prefix = chunk(gen + 1, len(earlier), 0, '', left)
                with self.assertRaisesRegex(ValueError, 'charged extent'):
                    batch_report(report(lane, [*earlier, prefix]), lane, strict['session'], 'audit', earlier,
                                 [(gen + 1, ())], label)


# These controls mutate only responses from the selected real native actor.
# Invocation is a temporary wrapper, never an alternate production backend.
FAULTS = {
    'duplicate-call': ('provider', 'shielded: residual cardinality'),
    'omitted-binding': ('provider', 'shielded: residual cardinality'),
    'reordered-calls': ('provider', 'shielded: residual roles'),
    'substituted-message': ('provider', 'shielded association'),
    'foreign-echo': ('stale', 'shielded association'),
}


def mutate_native(real, mode_file, evidence):
    mode = mode_file.read_text()
    sent = sys.stdin.buffer.read()
    run = subprocess.run([str(real)], input=sent, stdout=subprocess.PIPE, check=True, timeout=30)
    received = run.stdout
    if mode:
        row = decode(received)
        request = row['request']
        equal([request['skipSpendAuth'], request['pool']], [True, 'ironwood'], 'controlled residual exchange')
        calls = row['residual']['calls']
        if mode == 'duplicate-call':
            calls.append(deepcopy(calls[0]))
        elif mode == 'omitted-binding':
            calls.pop()
        elif mode == 'reordered-calls':
            calls.reverse()
        elif mode == 'substituted-message':
            calls[1]['args']['message'] = request['bundle']['actions'][0]['auth']['message']
        elif mode == 'binding-bit':
            equal([(c['role'], c['accepted']) for c in calls],
                  [('aggregateProof', True), ('binding', True)], 'unmodified valid proof and Binding')
            calls[1]['accepted'] = False
        elif mode == 'foreign-echo':
            request['scope']['owner']['generation'] -= 1
        else:
            raise ValueError('unknown residual mutation')
        delivered = wire(row)
        with (evidence / 'exchanges.jsonl').open('ab') as log:
            log.write(wire(dict(control=mode, sent=decode(sent), original=decode(received), delivered=row)))
    else:
        delivered = received
    sys.stdout.buffer.write(delivered)


def run_worker_controls(args):
    """One real acceptance session: atomic refusals, then healthy continuation."""
    source, packet, output = (getattr(args, k).resolve() for k in ('source', 'packet', 'out'))
    inputs = checked_inputs(packet / 'inputs')['legacy']
    blocks = inputs[0]
    output.mkdir(parents=True, exist_ok=False)
    with TemporaryDirectory() as temp:
        mode = Path(temp) / 'mode'
        wrapper = Path(temp) / 'shielded-mutator'
        command = [sys.executable, '-B', str(Path(__file__).resolve()), '--mutator', str(args.shielded.resolve()),
                   str(mode), str(output)]
        wrapper.write_text('#!/bin/sh\nexec ' + shlex.join(command) + '\n')
        wrapper.chmod(0o755)
        paths = {k: getattr(args, k).resolve() for k in ('acceptance', 'sha', 'blake', 'native', 'pq', 'shielded')}
        originals = packet / 'inputs/legacy'
        argv = [str(paths['acceptance']), '--spend-batch', 'conditional', '3', '2', '2', '--local-redpallas', '--legacy-h600',
                *(str(originals / n) for n in ('profile.json', 'initialize.jsonl', 'advance.jsonl')),
                *(str(paths[k]) for k in ('sha', 'blake', 'native', 'pq')),
                seal(paths['pq'])['sha256'], seal(source / LOCK)['sha256'], str(wrapper)]
        captures = {k: seal(p) for k, p in paths.items()}
        (output / 'launch.json').write_bytes(wire(dict(actors=captures, argv=argv, controls=[*FAULTS, 'binding-bit'])))
        mode.write_text('')
        with (output / 'requests.jsonl').open('xb') as sent:
            with Session(argv, cwd=source, env={**os.environ, 'LEAN_NUM_THREADS': '1'}, timeout=None, step_timeout=600,
                         stdout_path=output / 'replies.jsonl', stderr_path=output / 'stderr.log') as worker:
                def send(parent, **fields):
                    return worker.exchange_json(dict(session=parent['session'], generation=parent['generation'],
                                                     **fields), capture=sent)

                def extend(parent, name, detach=0):
                    return send(parent, op='switch', detach=parent['issued'][:detach], blocks=[blocks[name].frame()])

                def select(parent, name):
                    out = send(parent, op='batchMode', mode=name)
                    equal([out['status'], out['observed'], out['batch']['rows']],
                          ['ok', parent['observed'], parent['batch']['rows']], 'mode change preserves history')
                    return out

                # The independently checked original H601 receipt binds every operand.
                with (packet / 'lanes/serial/replies.jsonl').open('rb') as original:
                    reports = captured(original)
                    next(reports)
                    next(reports)
                    body = next(reports).body
                    valid = body['attempts'][0]
                check_attempt(valid, attempt('h601'), blocks['h601'], LANES['serial'],
                              valid['scope']['session'], valid['generation'], 601, inputs[3], schema=cause_schema(body, None))
                binding = valid['shielded'][0]['response']['calls'][-1]['args']
                expected = dict(job=0, transaction=3, pool='ironwood', version=7, role='binding',
                                index=None, accepted=True, key=binding['key'], message=binding['message'],
                                signature=binding['signature'])
                variant = int(valid['shielded'][0]['request']['scope']['key'][-1])

                boot = worker.receive()
                current = extend(boot, 'h600')
                equal(current['status'], 'ok', 'controlled original H600 installed')
                active = current['observed']
                for mutation, (status, reason) in FAULTS.items():
                    mode.write_text(mutation)
                    current = extend(current, 'h601')
                    equal([current['status'], current['progress'], current['height'],
                           current['batch']['attempts'], current['observed']],
                          [status, 0, 600, 0, active], mutation + ' no authorization or publication')
                    failure, = current['attempts']
                    schema = cause_schema(current, None)
                    category, code = ('ownership', 'stale') if status == 'stale' else ('operational', 'provider')
                    check_failure(current, reason, code, mutation, schema=schema, category=category)
                    check_failure(failure, reason, code, mutation, schema=schema, category=category)
                    equal(failure['stages'], ['admitted', 'prepared', 'planned'], mutation + ' reached collector')
                mode.write_text('binding-bit')
                for name in ('conditional', 'audit'):
                    if name == 'audit':
                        current = select(current, name)
                    current = extend(current, 'h601')
                    equal([current['status'], current['progress'], current['height'],
                           current['batch']['attempts'], current['observed']],
                          ['provider', 0, 600, 0, active], name + ' Binding comparison')
                    failure, = current['attempts']
                    schema = cause_schema(current, None)
                    for row in (current, failure):
                        check_failure(row, 'RedPallas disagreement', 'provider', name + ' Binding comparison',
                                      schema=schema, category='operational')
                    equal([failure['stages'], failure['redpallas']],
                          [['admitted', 'prepared', 'planned'], [dict(expected, native=False, variant=variant)]],
                          name + ' exact reached Binding and zero eligible individual work')

                mode.write_text('')
                strict = extend(current, 'invalid')
                check_failure(strict, 'shielded authorization', 'local-action-spend', 'strict',
                              schema=cause_schema(strict, None), tx=3, item=1, pool='ironwood')
                equal([strict['status'], strict['height'], strict['observed'],
                       strict['batch']['attempts'], strict['batch']['rows'][0]['individual']],
                      ['rejected', 600, active, 1, [True, False]], 'strict reached negative')
                serial = extend(select(strict, 'individual'), 'invalid')
                check_failure(serial, 'RedPallas signature', 'RedPallas signature', 'individual',
                              schema=cause_schema(serial, None), tx=3)
                equal([serial['status'], serial['height'], serial['observed'],
                       serial['batch']['rows']],
                      ['rejected', 600, active, strict['batch']['rows']],
                      'same member rejected by the ordinary local verifier')
                decisions = serial['attempts'][0]['redpallas']
                equal([(r['index'], r['accepted'], r['native']) for r in decisions],
                      [(0, True, True), (1, False, False)], 'same two ordered individual decisions')
                current = serial
                states = {}
                for name, count, work in [('audit', 2, 4), ('conditional', 3, 4)]:
                    current = select(current, name)
                    healthy = extend(current, 'h601', detach=int(count == 3))
                    equal([healthy['status'], healthy['height'], healthy['batch']['attempts'],
                           healthy['batch']['individualCalls']], ['ok', 601, count, work],
                          name + ' healthy continuation and individual work')
                    trace, = healthy['attempts']
                    check_attempt(trace, positive(audit=name == 'audit'), blocks['h601'], LANES['mixed'],
                                  healthy['session'], current['generation'], 601, inputs[3],
                                  schema=cause_schema(healthy, None),
                                  local_pallas=[dict(expected, native=True, variant=variant)])
                    state_check(healthy['observed'], LANES['mixed'], inputs, 'h601', states)
                    current = healthy
                worker.finish()
    return dict(controlledRefusals=FAULTS, bindingDisagreement=['conditional', 'audit'],
                negative=['audit', 'individual'], healthyContinuation=601)


if __name__ == '__main__':
    if len(sys.argv) == 5 and sys.argv[1] == '--mutator':
        mutate_native(*map(Path, sys.argv[2:]))
    elif len(sys.argv) > 1 and sys.argv[1] == 'actor':
        parser = argparse.ArgumentParser(description=run_worker_controls.__doc__)
        parser.add_argument('--source', type=Path, default=ROOT)
        for k in ('packet', 'out', 'acceptance', 'sha', 'blake', 'native', 'pq', 'shielded'):
            parser.add_argument('--' + k, type=Path, required=True)
        print(wire(run_worker_controls(parser.parse_args(sys.argv[2:]))).decode(), end='')
    else:
        PACKET = Path(sys.argv.pop(1)).resolve()
        unittest.main()
