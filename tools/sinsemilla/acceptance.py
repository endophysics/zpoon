#!/usr/bin/env python3
"""Fresh local compression on the pinned, source-derived RedPallas history.

First run tools/redpallas/history.py stage and run in the output directory.
The native-compression actor is a differential oracle, not the source of the
local trees. An allowlisted subprocess launcher denies it on the local route.
"""

import argparse
from collections import Counter
from copy import deepcopy
from dataclasses import replace
from hashlib import blake2b
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'redpallas'))
import history_reader as baseline
from history_plan import attempts, variants
from history_source import INITIALIZE, LAST, block_coordinates, frame, identity, load, raw_block, require, same, wire
from history_cases import CampaignError
from mixed_block_context import _assert_note_installation
from historical_script_reference import compact
from qualification import QualificationError

MODE = '--sinsemilla-history'
COMMAND = ['local', 'sha', 'blake', MODE, INITIALIZE, '--note-tree', 'observer']
CHANNELS = ['sinsemilla.' + channel for channel in ('stdin.raw', 'stdout.raw', 'stderr.raw', 'children')]
REPORT = 'sinsemilla.json'
POOLS = ('orchard', 'ironwood')
FAULTS = {424: ('orchard', 'Root'), 429: ('ironwood', 'Frontier')}


def schedule(directory, history):
    cases = variants(history)
    observed = baseline.check_native(directory, history, cases)
    plan = attempts(history, cases, observed, local=True)
    number = 0
    for attempt in plan:
        if attempt.kind is None and attempt.height in FAULTS:
            pool, field = FAULTS[attempt.height]
            other = 'ironwood' if pool == 'orchard' else 'orchard'
            message = deepcopy(attempt.message)
            receipts = message['finalize']['receipts']
            target, = (r for r in receipts if r['job']['kind'] == (12 if pool == 'orchard' else 16))
            foreign, = (r for r in receipts if r['job']['kind'] == (12 if other == 'orchard' else 16))
            require(target[pool + field] != foreign[other + field], 'indistinguishable append receipt')
            target[pool + field] = foreign[other + field]
            number += 1
            message['request'].update(id=f'foreign-{pool}-{field.lower()}', job=number)
            yield replace(attempt, message=message, kind='note-tree', code='receipt-disagreement',
                          detail={'pool': pool}, input_origin='cross-pool receipt substitution')
        number += 1
        yield replace(attempt, message={**attempt.message, 'request': {**attempt.message['request'], 'job': number}})


def capture(directory, programs, timeout):
    history = load(directory)
    pinned = frame((directory / baseline.REPORT).read_bytes())['programs']
    for key, program in programs.items():
        if key != 'observer':
            same(identity(program), pinned[key], f'changed {key} executable since baseline')
    with (directory / CHANNELS[0]).open('xb') as sent:
        for attempt in schedule(directory, history):
            sent.write(wire(attempt.message))
    environment = {**os.environ, 'ZPOON_SINSEMILLA_REFERENCE': str(programs['native'])}
    with ((directory / CHANNELS[0]).open('rb') as sent, (directory / CHANNELS[1]).open('xb') as received,
          (directory / CHANNELS[2]).open('xb') as diagnostics):
        subprocess.run([str(programs.get(k, k)) for k in COMMAND], cwd=directory, env=environment,
                       stdin=sent, stdout=received, stderr=diagnostics, timeout=timeout, check=True)


def pools(modern):
    return {pool + field[0].upper() + field[1:]: state[field]
            for pool, state in modern['pools'].items() if state['active']
            for field in ('root', 'frontier', 'leafCount')}


def check_children(lines):
    same(sorted(set(lines)), ['--sapling-tree-lines', '--script-primitive-lines'],
         'unapproved or missing provider on local route')
    return dict(Counter(lines))


def check_mmr(records, installed, height, job):
    if installed['historyRoot'] is None:
        require(not records, f'H{height}: history before activation')
        return
    require(records and records[-1]['request']['stage'] == 'historyRoot', f'H{height}: missing MMR root')
    for call in records:
        req = call['request']
        digest = blake2b(bytes.fromhex(req['input']), person=bytes.fromhex(req['personalization']), digest_size=32)
        same([req['job'], call['replies']], [job, [{**req, 'digest': digest.hexdigest()}]],
             f'H{height}: MMR request, echo or digest')
    same(bytes.fromhex(records[-1]['replies'][0]['digest'])[::-1].hex(), installed['historyRoot'],
         f'H{height}: MMR root not installed')


def check_leaf(row, after, height):
    """Read the actual MMR hash preimage, independently of the paired actor.

    A reset hashes the leaf alone. Otherwise it is the right child of
    the first carry, or of the last left-to-right bag if no carry occurs.
    """
    active = [p for p in POOLS if after['pools'][p]['active']]
    if not active:
        return
    records = row['historyTrace']
    require(records, f'H{height}: missing modern history')
    leaves = row['installed']['historyLeaves']
    phase = records[-1]['request']['occurrence']
    current = [r for r in records if r['request']['occurrence'] == phase]
    if leaves == 1:
        target, stage = current[-1], 'historyRoot'
    elif leaves % 2 == 0:
        target, stage = current[0], 'historyCarry'
    else:
        require(len(current) >= 2, f'H{height}: missing peak bag')
        target, stage = current[-2], 'historyBag'
    same([target['format'], target['request']['stage']], [1 + len(active), stage], f'H{height}: leaf hash site')
    block = row['block']
    txs = block['transactions']
    sapling = sum(bool(tx['saplingSpends'] or tx['saplingCommitments']) for tx in txs)
    suffix = compact(height) * 2 + compact(sapling)
    for pool in active:
        count = sum(pool in tx and bool(tx[pool]['actions']) for tx in txs)
        suffix += bytes.fromhex(after['pools'][pool]['root'])[::-1] * 2 + compact(count)
    # 32-byte subtree hash, four u32s, two Sapling roots, 32-byte work.
    width = 144 + len(suffix)
    raw = bytes.fromhex(target['request']['input'])
    require(len(raw) == width if leaves == 1 else len(raw) > width, f'H{height}: history node width')
    leaf = raw[-width:]
    same(leaf[:32].hex(), bytes.fromhex(block['hash'])[::-1].hex(), f'H{height}: wrong history leaf')
    same(leaf[144:].hex(), suffix.hex(), f'H{height}: history leaf heights, installed roots or pool counts')


def check_rounds(attempt, row, reference, before, after):
    label = attempt.label
    job = attempt.message['request']['job']
    parent, candidate, digest = block_coordinates(raw_block(attempt.message))
    block = reference['block']
    same([block[k] for k in ('parentHash', 'hash', 'rawSha256')], [parent, candidate, digest],
         f'{label}: original block context')
    trace = row['noteTreeTrace']
    streams = _assert_note_installation(block, attempt.message['finalize']['receipts'], pools(before),
                                        pools(after), trace, label)
    expected = reference['noteTreeTrace']
    same(len(trace), len(expected), f'{label}: incomplete native compression comparison')
    for index, (actual, native) in enumerate(zip(trace, expected, strict=True)):
        request = native['request']
        same(native['replies'][0]['request'], request, f'{label}: native echo at {index}')
        rebound = {**request, 'job': job}
        same(actual, {'request': rebound, 'replies': [{'request': rebound, 'result': native['replies'][0]['result']}]},
             f'{label}: native/local compression differs at {index}')
    return streams


def challenge(target, change, check, report):
    changed = deepcopy(target)
    change(changed)
    try:
        check(changed)
    except (CampaignError, QualificationError) as error:
        report.append(str(error))
        return
    raise CampaignError('semantic substitution survived')


def controls(attempt, row, reference, before, after, report):
    def check(changed):
        return check_rounds(attempt, changed, reference, before, after)

    def mutate(name):
        def change(changed):
            trace = changed['noteTreeTrace']
            index = next(i for i, t in enumerate(trace) if t['request']['pool'] == 'orchard')
            if name == 'omit':
                del trace[index]
                for i, pair in enumerate(trace):
                    for request in (pair['request'], pair['replies'][0]['request']):
                        request['round'] = i
            elif name == 'output':
                trace[index]['replies'][0]['result'] = trace[0]['replies'][0]['result']
            else:
                for request in (trace[index]['request'], trace[index]['replies'][0]['request']):
                    if name == 'pool':
                        request['pool'] = 'ironwood'
                    else:
                        request['rawSha256'] = request['parent']
        return change

    if attempt.height == 429:
        challenge(row, mutate('omit'), check, report)
    else:
        for name in ('pool', 'source', 'output'):
            challenge(row, mutate(name), check, report)
        challenge(after, lambda state: state['pools']['orchard'].update(root=before['pools']['orchard']['root']),
                  lambda changed: check_rounds(attempt, row, reference, before, changed), report)
        # The dual-pool H424 has a tested transaction with two Orchard Actions.
        # Test the pool association directly, before any digest comparison.
        def foreign_root(state):
            state['pools']['orchard']['root'] = state['pools']['ironwood']['root']
        challenge(after, foreign_root, lambda state: check_leaf(row, state, attempt.height), report)
        challenge(row, lambda rec: rec['historyTrace'][-1]['replies'][0].update(digest='00' * 32),
                  lambda changed: check_mmr(changed['historyTrace'], changed['installed'], attempt.height,
                                            attempt.message['request']['job']), report)


def reconsume(directory):
    baseline.verify(directory)
    history = load(directory)
    require(not (directory / CHANNELS[2]).stat().st_size, 'local actor diagnostics')
    children = (directory / CHANNELS[3]).read_text().splitlines()
    launches = check_children(children)
    reports = []
    challenge(children, lambda lines: lines.append('--note-tree-lines'), check_children, reports)
    sent, received = (baseline.records(directory, 'sinsemilla', kind) for kind in ('stdin', 'stdout'))
    comparator = baseline.records(directory, 'local', 'stdout')
    init = baseline.take(received, 'local initialization')
    same(init, {**baseline.take(comparator, 'native initialization'), 'noteMode': 'local-sinsemilla'}, 'initialization')
    seen, counts, witnesses = [], Counter(), []
    previous, pending = init['modern'], None
    for index, attempt in enumerate(schedule(directory, history), 1):
        height, label = attempt.height, attempt.label
        same(baseline.take(sent, label), attempt.message, f'{label}: exact scheduled input')
        row = baseline.take(received, label)
        same([row[k] for k in ('noteMode', 'request', 'receivedAt', 'provider', 'before', 'preparedJobs')],
             ['local-sinsemilla', attempt.message['request'], attempt.message['receivedAt'], 'lean-staged',
              history.states[height - 1]['installed'], attempt.prepared], f'{label}: source and parent')
        fault = attempt.kind == 'note-tree'
        if pending is None:
            pending = baseline.take(comparator, label)
        reference = pending
        if not fault:
            pending = None
        same(row['redPallas'], reference['redPallas'], f'{label}: authorization')
        if attempt.kind is None or fault:
            after = history.states[height]['modern']
            streams = check_rounds(attempt, row, reference, previous, after)
            if attempt.kind is None:
                same([row[k] for k in baseline.ACCEPTANCE], [reference[k] for k in baseline.ACCEPTANCE],
                     f'{label}: accepted source and header')
                same(baseline.state_projection(row), history.states[height], f'{label}: publication')
                same(row['pureFinish'], baseline.PURE, f'{label}: pure staged equality')
                expected = deepcopy(reference['historyTrace'])
                for call in expected:
                    call['request']['job'] = index
                    for reply in call['replies']:
                        reply['job'] = index
                same(row['historyTrace'], expected, f'{label}: complete MMR input sequence')
                check_mmr(row['historyTrace'], row['installed'], height, index)
                check_leaf(row, after, height)
                if height in FAULTS:
                    controls(attempt, row, reference, previous, after, reports)
                for pair in row['noteTreeTrace']:
                    req = pair['request']
                    counts[req['pool'] + '/' + req['phase']] += 1
                if height in (108, 413, 420, 424, 428, 429):
                    witnesses.append({'id': label, 'source': row['block']['rawSha256'], 'job': index,
                                      'actions': streams, 'installed': row['installed'], 'trees': pools(after),
                                      'compressions': len(row['noteTreeTrace'])})
                seen.append(height)
                previous = after
                continue
        else:
            same(row['noteTreeTrace'], [], f'{label}: unexpected compression before authorization')
        same([row[k] for k in ('status', 'kind', 'code', 'retained', 'before', 'modern', 'historyTrace', 'pureFinish')],
             ['refused', attempt.kind, attempt.code, True, row['installed'], previous, [], {'status': 'staged-refused'}],
             f'{label}: refusal stage and retained publication')
        same(row['detail'], attempt.detail if fault else reference['detail'], f'{label}: refusal coordinate')
        if fault:
            witnesses.append({'id': label, 'job': index, 'kind': row['kind'], 'detail': row['detail'],
                              'retainedTip': previous['tip'], 'compressions': len(row['noteTreeTrace'])})
    for stream in (sent, received, comparator):
        baseline.done(stream, 'exact history inventory')
    same(seen, list(range(1, LAST + 1)), 'original inventory')
    return {'accepted': len(seen), 'tip': previous['tip'], 'attempts': index, 'observed': dict(counts),
            'children': launches, 'witnesses': witnesses, 'readerRefusals': reports}


def receipt(directory, outcomes):
    return {'command': COMMAND, 'observer': identity(HERE / 'observer.py'),
            'baseline': identity(directory / baseline.REPORT),
            'captures': {key: identity(directory / key) for key in CHANNELS}, 'outcomes': outcomes}


def verify(directory):
    outcomes = reconsume(directory)
    same(frame((directory / REPORT).read_bytes()), receipt(directory, outcomes), 'history evidence identity')
    return outcomes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    modes = parser.add_subparsers(dest='mode', required=True)
    run = modes.add_parser('capture')
    keys = ('native', 'local', 'sha', 'blake')
    for key in keys:
        run.add_argument('--' + key, type=Path, required=True)
    run.add_argument('--timeout', type=float, default=1800)
    modes.add_parser('verify')
    args = parser.parse_args()
    directory = args.output.resolve()
    if args.mode == 'capture':
        programs = {key: getattr(args, key).resolve(strict=True) for key in keys}
        capture(directory, {**programs, 'observer': HERE / 'observer.py'}, args.timeout)
        outcomes = reconsume(directory)
        with (directory / REPORT).open('xb') as output:
            output.write(wire(receipt(directory, outcomes)))
    else:
        outcomes = verify(directory)
    print(json.dumps(outcomes, sort_keys=True))


if __name__ == '__main__':
    main()
