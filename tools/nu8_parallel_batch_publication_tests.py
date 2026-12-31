#!/usr/bin/env python3
"""Targeted reader controls using genuine exchanges from the publication packet.

Usage: python3 tools/nu8_parallel_batch_publication_tests.py PACKET
Default: mutate temporary copies, without running actors or using file seals.
The separate actor subcommand runs original and deliberately altered provider
exchanges in one real worker session with local RedPallas comparison.
"""
import argparse
from copy import deepcopy
from io import BytesIO
import os
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from bonsai_session import Session
from nu8_reports import captured, report_file
from nu8_parallel_batch_publication import (
    LOCK, Group, LANES, RECOVERY_CONTROL, RECOVERY_REFUSAL, ROOT, attempt, batch_report,
    check_attempt, check_lane, check_publication_ticket, check_recovery_control, checked_inputs,
    decode, equal, positive, recovery, seal, state_check, steps, wire,
)


def mutable_report(report):
    with BytesIO() as data:
        report.copy_logical(data)
        return decode(data.getvalue())


class PublicationReadback(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inputs = checked_inputs(PACKET / 'inputs')
        cls.mixed = list(report_file(PACKET / 'lanes/mixed/replies.jsonl'))
        offers = {step.label: (i, step) for i, step in enumerate(steps('mixed'), 1)}
        cls.positive_line, cls.positive_step = offers['late-abort']
        cls.residual = mutable_report(cls.mixed[cls.positive_line])['attempts'][1]
        failed_line, failed_step = offers['exhausted-replacement']
        cls.exhausted, = mutable_report(cls.mixed[failed_line])['attempts']
        cls.exhausted_expectation, = failed_step.attempts
        with (PACKET / 'lanes/serial/replies.jsonl').open('rb') as f:
            reports = captured(f)
            next(reports)  # startup
            accepted = [mutable_report(next(reports))['attempts'][0] for _ in range(3)]
        _, cls.original, cls.pq = accepted

    def read_attempt(self, observed, genuine, expected):
        blocks, _, _, consensus, ancestry = self.inputs['legacy']
        check_attempt(observed, expected, blocks[expected.name], LANES['mixed'],
                      genuine['scope']['session'], genuine['generation'], ancestry[expected.name][0], consensus)

    def reject(self, genuine, expected, mutate, reason):
        row = deepcopy(genuine)
        mutate(row)
        with self.assertRaisesRegex(ValueError, reason):
            self.read_attempt(row, genuine, expected)

    def test_lane_rejects_review_tampering_even_without_file_seals(self):
        def omit_instances(at):
            at['shielded'][0]['response']['residual']['calls'][0]['args']['instances'] = []

        def consistent_binding_message(at):
            frame, = at['shielded']
            request, reply = frame['request'], frame['response']
            other = request['bundle']['actions'][0]['auth']['message']
            request['bundle']['binding']['message'] = other
            reply['request']['bundle']['binding']['message'] = other
            reply['residual']['calls'][-1]['args']['message'] = other

        def null_legacy(at):
            at['transparent']['legacy'] = [None, None]

        def null_old(at):
            at['old'] = [None]

        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            (out / 'requests.jsonl').symlink_to(PACKET / 'lanes/mixed/requests.jsonl')
            check_lane(PACKET / 'lanes/mixed', 'mixed', self.inputs['legacy'], {})
            for mutate, reason in ((omit_instances, 'reached proof instances'),
                                   (consistent_binding_message, 'original shielded request'),
                                   (null_legacy, 'legacy trace'),
                                   (null_old, 'old script trace')):
                with self.subTest(mutation=mutate.__name__):
                    changed = mutable_report(self.mixed[self.positive_line])
                    mutate(changed['attempts'][1])
                    with (out / 'replies.jsonl').open('wb') as replies:
                        for i, original in enumerate(self.mixed):
                            if i == self.positive_line:
                                replies.write(wire(changed))
                            else:
                                original.copy_logical(replies)
                    with self.assertRaisesRegex(ValueError, 'mixed/late-abort: .*' + reason):
                        check_lane(out, 'mixed', self.inputs['legacy'], {})

    def test_residual_cannot_replace_instances_binding_or_source_sites(self):
        expected = self.positive_step.attempts[1]
        self.read_attempt(self.residual, self.residual, expected)
        for control in ('reordered-instances', 'binding-key', 'omitted-binding', 'extra-individual',
                        'leaked-local-individual', 'duplicate', 'omitted', 'reordered', 'message', 'span', 'foreign-owner'):
            with self.subTest(control=control):
                row = deepcopy(self.residual)
                frame, = row['shielded']
                request, residual = frame['request'], frame['response']['residual']
                actions = request['bundle']['actions']
                spans = request['scope']['records']
                reason = 'original shielded request'
                if control == 'reordered-instances':
                    residual['calls'][0]['args']['instances'].reverse()
                    reason = 'reached proof instances'
                elif control == 'binding-key':
                    other = actions[0]['rk']
                    residual['derived'] = residual['calls'][-1]['args']['key'] = other
                    reason = 'Binding key'
                elif control == 'omitted-binding':
                    residual['calls'].pop()
                    reason = 'Binding key'
                elif control == 'extra-individual':
                    residual['calls'].insert(1, self.original['shielded'][0]['response']['calls'][1])
                    reason = 'individual decisions'
                elif control == 'leaked-local-individual':
                    row['redpallas'].append({'role': 'actionSignature', 'index': 0})
                    reason = 'local signature dispatch'
                elif control == 'duplicate':
                    actions[1] = deepcopy(actions[0])
                elif control == 'omitted':
                    actions.pop()
                elif control == 'reordered':
                    actions.reverse()
                elif control == 'message':
                    actions[1]['auth']['message'] = actions[0]['auth']['message']
                elif control == 'span':
                    spans[1] = deepcopy(spans[0])
                else:
                    request['scope']['owner']['generation'] += 1
                frame['response']['request'] = request
                with self.assertRaisesRegex(ValueError, reason):
                    self.read_attempt(row, self.residual, expected)

    def test_economics_trees_and_history_require_independent_expectations(self):
        def wrong_parent_and_spent(at):
            parent = at['resolution']['parent']
            spend = at['resolution']['rows'][1]['spent'][0]
            entry = next(r['coin'] for r in parent['entries'] if r['coin']['hash'] == spend['hash'])
            entry['value'] = spend['value'] = str(int(spend['value']) + 1)

        def changed_tree_operand_and_echo(at):
            tree = at['action'][0]
            tree['request']['left'] = tree['replies'][0]['request']['left'] = '00' * 32

        for mutate, reason in (
            (wrong_parent_and_spent, 'checked resolver parent'),
            (lambda at: at['resolution'].update(childReserve='0'), 'resolution childReserve'),
            (lambda at: at.update(sapling=[]), 'sapling tree trace'),
            (changed_tree_operand_and_echo, 'action tree trace'),
            (lambda at: at['history'].update(root='00' * 32), 'independently reconstructed MMR'),
        ):
            with self.subTest(reason=reason):
                self.reject(self.residual, self.positive_step.attempts[1], mutate, reason)

    def test_pq_charges_and_recovered_plaintext_are_checked(self):
        def substituted_pq_message(at):
            at['transparent']['pq'][0]['message'] = '00' * 32

        def forged_recovery(at):
            exchange, = at['recovery']
            exchange['response']['recoveredOutputs'][0]['value'] += 1
            exchange['responseFrame'] = wire(exchange['response']).decode()
            exchange['responseBytes'] = len(exchange['responseFrame'].encode())

        self.read_attempt(self.pq, self.pq, attempt('h602'))
        for mutate, reason in (
            (substituted_pq_message, 'PQ trace'),
            (lambda at: at['charges'].update(dynamic=0), 'exact script charges'),
            (forged_recovery, 'recovered output mismatch'),
        ):
            with self.subTest(reason=reason):
                self.reject(self.pq, attempt('h602'), mutate, reason)

    def test_live_stage_failure_cannot_be_read_as_authorized_or_constructed(self):
        self.read_attempt(self.exhausted, self.exhausted, self.exhausted_expectation)
        stages = self.residual['stages']
        self.reject(self.exhausted, self.exhausted_expectation, lambda at: at.update(stages=stages),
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


class JointObservationReadback(unittest.TestCase):
    def reply(self, lane, label):
        with (PACKET / 'lanes' / lane / 'replies.jsonl').open('rb') as f:
            next(f)
            for step, line in zip(steps(lane), f):
                if step.label == label:
                    return decode(line)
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
            with (PACKET / 'lanes' / lane / 'replies.jsonl').open('rb') as stream:
                next(stream)
                for step, line in zip(steps(lane), stream, strict=True):
                    if step.op == 'plan':
                        plans[step.label] = decode(line)
                    if step.op != 'publish':
                        continue
                    with self.subTest(lane=lane, command=step.label):
                        row = decode(line)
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
                    valid = next(reports).body['attempts'][0]
                check_attempt(valid, attempt('h601'), blocks['h601'], LANES['serial'],
                              valid['scope']['session'], valid['generation'], 601, inputs[3])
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
                    equal([current['status'], current['reason'], current['progress'], current['height'],
                           current['batch']['attempts'], current['observed']],
                          [status, reason, 0, 600, 0, active], mutation + ' no authorization or publication')
                    failure, = current['attempts']
                    equal(failure['stages'], ['admitted', 'prepared', 'planned'], mutation + ' reached collector')
                mode.write_text('binding-bit')
                for name in ('conditional', 'audit'):
                    if name == 'audit':
                        current = select(current, name)
                    current = extend(current, 'h601')
                    equal([current['status'], current['reason'], current['progress'], current['height'],
                           current['batch']['attempts'], current['observed']],
                          ['provider', 'RedPallas disagreement', 0, 600, 0, active], name + ' Binding comparison')
                    failure, = current['attempts']
                    equal([failure['stages'], failure['redpallas']],
                          [['admitted', 'prepared', 'planned'], [dict(expected, native=False, variant=variant)]],
                          name + ' exact reached Binding and zero eligible individual work')

                mode.write_text('')
                strict = extend(current, 'invalid')
                equal([strict['status'], strict['reason'], strict['height'], strict['observed'],
                       strict['batch']['attempts'], strict['batch']['rows'][0]['individual']],
                      ['rejected', 'shielded authorization', 600, active, 1, [True, False]], 'strict reached negative')
                serial = extend(select(strict, 'individual'), 'invalid')
                equal([serial['status'], serial['reason'], serial['height'], serial['observed'],
                       serial['batch']['rows']],
                      ['rejected', 'RedPallas signature', 600, active, strict['batch']['rows']],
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
