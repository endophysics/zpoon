#!/usr/bin/env python3
"""Targeted reader controls using the frozen original H601 check exchange.

Usage: python3 tools/nu8_parallel_batch_publication_tests.py RETAINED_H601_DIR
These mutations challenge evidence readback, not the live worker; the separate
publication capture runs the genuine accept/reject/continue operations.
"""
import argparse
from copy import deepcopy
import os
from pathlib import Path
import shlex
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from nu8_parallel_batch_publication import (
    LOCK, Group, LANES, Pipe, ROOT, attempt, batch_report, check_attempt, checked_inputs,
    decode, equal, make_block, positive, seal, state_check, wire,
)


class PublicationReadback(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.block = make_block((RETAINED / 'h601.raw').read_bytes(), 'h600')
        cls.original, = decode((RETAINED / 'original.reply').read_bytes())['attempts']
        cls.generation = cls.original['generation']
        cls.session = cls.original['scope']['session']

    def read(self, observed, expected):
        check_attempt(observed, expected, self.block, LANES['mixed'], self.session, self.generation, 601)

    def residual(self):
        row = deepcopy(self.original)
        frame, = row['shielded']
        original = frame['response']
        request = dict(frame['request'], skipSpendAuth=True)
        frame.update(request=request, response={'request': request, 'residual': {
            'derived': original['derived'], 'calls': [original['calls'][0], original['calls'][-1]],
        }})
        row['redpallas'] = [r for r in row.get('redpallas', []) if r['role'] == 'binding']
        return row

    def test_positive_cannot_hide_individual_or_omit_binding(self):
        expected = attempt('h601', omitted=True)
        self.read(self.original, attempt('h601'))
        self.read(self.residual(), expected)
        for control in ('extra-individual', 'omitted-binding', 'leaked-local-individual'):
            with self.subTest(control=control):
                row = self.residual()
                calls = row['shielded'][0]['response']['residual']['calls']
                if control == 'extra-individual':
                    calls.insert(1, self.original['shielded'][0]['response']['calls'][1])
                elif control == 'omitted-binding':
                    calls.pop()
                else:
                    row['redpallas'].append({'role': 'actionSignature', 'index': 0})
                with self.assertRaisesRegex(ValueError, 'reached proof|unexpected local individual'):
                    self.read(row, expected)

    def test_distinct_source_sites_and_messages_do_not_collapse(self):
        for control in ('duplicate', 'omitted', 'reordered', 'message', 'span', 'foreign-owner'):
            with self.subTest(control=control):
                row = self.residual()
                request = row['shielded'][0]['request']  # Same object in echoed response.
                actions = request['bundle']['actions']
                spans = request['scope']['records']
                if control == 'duplicate':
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
                with self.assertRaisesRegex(ValueError, 'grouping domain|original Action occurrence|candidate owner'):
                    self.read(row, attempt('h601', omitted=True))

    def test_live_stage_failure_cannot_be_read_as_authorized_or_constructed(self):
        row = self.residual()
        row.update(status='operational', reason='SpendAuth batch attempt cap')
        expected = attempt('h601', status='operational', reason=row['reason'], omitted=True)
        with self.assertRaisesRegex(ValueError, 'authorization/construction barrier'):
            self.read(row, expected)
        row['stages'] = row['stages'][:3]
        self.read(row, expected)

    def test_allocation_history_and_failed_prefix_are_immutable(self):
        lane = LANES['quota']
        session, generation = 93, 7
        a, b = bytes([1] * 16).hex(), bytes([2] * 16).hex()
        row = dict(sequence=0, generation=generation, mode='conditional', invocation=6, group=0,
                   chunk=0, members=[0], prefix=1, history='', allocation=a, randomBytes=16,
                   aggregate=True, abort=None, loss=None, individual=None)
        rows = [row, dict(row, sequence=1, chunk=1, members=[1], history=a, allocation=b, aggregate=False)]
        report = dict(session=session, mode='conditional', entropy='os-after-freeze', cap=2,
                      width=1, quota=0, attempts=2, pending=0, aggregateCalls=2, individualCalls=0,
                      logicalCoefficientBytes=32, rows=rows)
        plan = [(generation, (Group((0,), True, 1), Group((1,), False, 1)))]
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
                    damaged['individualCalls'] = 1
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
        argv = [str(paths['acceptance']), '--spend-batch', 'conditional', '1', '2', '0', '--legacy-h600',
                *(str(originals / n) for n in ('profile.json', 'initialize.jsonl', 'advance.jsonl')),
                *(str(paths[k]) for k in ('sha', 'blake', 'native', 'pq')),
                seal(paths['pq'])['sha256'], seal(source / LOCK)['sha256'], str(wrapper)]
        captures = {k: seal(p) for k, p in paths.items()}
        (output / 'launch.json').write_bytes(wire(dict(actors=captures, argv=argv, controls=list(FAULTS))))
        mode.write_text('')
        with (output / 'requests.jsonl').open('xb') as sent, (output / 'replies.jsonl').open('xb') as received, \
                (output / 'stderr.log').open('xb') as errors, subprocess.Popen(
                    argv, cwd=source, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=errors,
                    start_new_session=True, env={**os.environ, 'LEAN_NUM_THREADS': '1'}) as proc:
            try:
                pipe = Pipe(proc, received, 600)

                def extend(parent, *names):
                    line = wire(dict(op='switch', session=parent['session'], generation=parent['generation'],
                                     detach=[], blocks=[blocks[n].frame() for n in names]))
                    sent.write(line)
                    sent.flush()
                    proc.stdin.write(line)
                    proc.stdin.flush()
                    return pipe.read()

                boot = pipe.read()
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
                mode.write_text('')
                healthy = extend(current, 'h601')
                equal([healthy['status'], healthy['height'], healthy['batch']['attempts']],
                      ['ok', 601, 1], 'healthy same-session continuation')
                session = healthy['session']
                trace, = healthy['attempts']
                check_attempt(trace, positive(), blocks['h601'], LANES['mixed'], session, current['generation'], 601)
                state_check(healthy['observed'], LANES['mixed'], inputs, 'h601', {})
                equal(pipe.finish(), 0, 'controlled worker exit')
            finally:
                if proc.poll() is None:
                    os.killpg(proc.pid, signal.SIGKILL)
    return dict(controlledRefusals=FAULTS, healthyContinuation=601)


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
        RETAINED = Path(sys.argv.pop(1))
        unittest.main()
