"""Capture and reconsume configured NU5/NU7 old-format spending histories.

Every parent is installed by the actual worker. The prefix provider is used
only on its declared pre-NU5 domain; the production provider handles NU5 and
later. Original transactions and previous-output vectors are independently
recovered and every Script event and signing request is checked.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path

from historical_capture import records, require
from historical_native_mutation import _provider_argv
from historical_v5_bytes import _strict_equal
from observations import identity
from script_sigops_exchange import Exchanges, SCHEMA, wire
from script_sigops_jobs import execute, projection
from script_sigops_route import prefix_projection, source_counts, source_request
from script_vm_history import Replay
from utxo_provenance_reference import read_original
import historical_script_history as expected
from historical_script_history_runner import _check_script, _get, source_dependencies

ROOT = Path(__file__).resolve().parents[1]
LAST = {'nu5': 34, 'nu7': 482}


def schedule(report, io):
    for item in report['dependencies']:
        _get(item)
    name = report['name']
    corpus, profile = Path(report['corpus']), Path(report['profile'])
    manifest, index, blocks, consensus, trace = expected.load(corpus, profile, name, LAST[name])
    selected = expected.OCCURRENCES[name]
    for h, n, fmt, txid in selected:
        tx = trace.blocks[h].transactions[n]
        require((tx.format, tx.txid) == (fmt, txid), 'selected source occurrence changed')
    same = trace.contexts[34, 2][0].origin if name == 'nu5' else trace.contexts[110, 2][0].origin
    require(same == ((34, 1, 1, 0) if name == 'nu5' else (110, 1, 1, 0)),
            'missing earlier-in-block origin')
    retirement = None
    if name == 'nu7':
        controls_bytes = (corpus / 'controls.index.jsonl').read_bytes()
        require(expected.sha(controls_bytes) == manifest['controlsSha256'], 'foreign controls index')
        controls = [json.loads(line) for line in controls_bytes.splitlines()]
        control, = [row for row in controls if row.get('name') == 'nu7-v4-post-activation']
        require(control['parentHeight'] == 481 and control['parentHash'] == index[481]['blockHash'] and
                control['sourceDetail'] == 'Transaction(UnsupportedByNetworkUpgrade(4, Nu7))',
                'foreign V4 retirement control')
        retirement = (corpus / control['path']).read_bytes()
        require(expected.sha(retirement) == control['rawSha256'], 'changed V4 retirement block')
        require(trace.contexts[281, 2][0].origin == (281, 1, 1, 0), 'missing NU6 same-block origin')
        lock = trace.contexts[396, 1][0].output[1]
        require(len(lock) == 23 and lock[:2] == b'\xa9\x14' and lock[-1] == 0x87,
                'missing original V4 P2SH')
    ex = report['executables']
    for item in ex.values():
        _get(item)
    path = lambda key: ex[key]['path']
    argv = _provider_argv(Path(path('native')), profile, corpus / 'prefix.index.jsonl', None)
    early_argv = [argv[0], '--sigops-prefix', *argv[2:]]
    env = {**os.environ, 'ZPOON_HISTORY_BLAKE2B': path('blake')}
    received = manifest['receivedAt']
    frames, finals = [], {}
    with (io.session('worker', [path('worker')], env=env) as worker,
          io.session('prefix', early_argv) as early,
          io.session('native', argv) as provider):
        hello, _ = early.call(dict(**SCHEMA, command='hello'))
        require(hello.get('outcome') == 'ok' and hello.get('profileSha256') == manifest['profileSha256'] and
                hello.get('prefixBlocks') == consensus['activations']['nu5'], 'foreign prefix provider')
        hello, _ = provider.call(dict(**SCHEMA, command='hello'))
        require(hello.get('outcome') == 'ok' and hello.get('profileSha256') == manifest['profileSha256'] and
                hello.get('sourcePin') == manifest['sourcePin'], 'foreign production provider')
        projected, _ = early.call(dict(**SCHEMA, command='project', rawBlock=blocks[0].hex()))
        genesis = projection(projected, trace.blocks[0])
        job = dict(kind=0, height=0, parentHash=genesis['parentHash'], blockHash=index[0]['blockHash'],
                   rawSha256=index[0]['rawSha256'], profileSha256=manifest['profileSha256'], txIndex=0,
                   joinSplitIndex=0, previousOutputs=[], sproutFrontier='', saplingFrontier='',
                   sproutAnchorTrees=[], history=None)
        receipt = execute(early, worker, [job], genesis, 0, manifest, consensus['activations'], trace)[0]
        init = dict(**SCHEMA, command='initialize', profileId=manifest['profileId'],
                    profileSha256=manifest['profileSha256'], consensus=consensus,
                    zebraCompatible=json.loads(profile.read_bytes())['network']['zebraCompatible'],
                    block=prefix_projection(genesis), receipt=receipt)
        initial, _ = worker.call(init)
        require(initial.get('outcome') == 'initialized' and initial.get('height') == 0, 'genesis failed')
        for h in range(1, LAST[name]+1):
            current = early if h < consensus['activations']['nu5'] else provider
            if retirement is not None and h == 482:
                projected, _ = current.call(dict(**SCHEMA, command='project', rawBlock=retirement.hex()))
                retired_block = projection(projected, read_original(retirement))
                refused, _ = worker.call(dict(**SCHEMA, command='prepare', block=retired_block, receivedAt=received))
                require(refused.get('outcome') == 'rejected' and refused.get('stage') == 'prepare' and
                        refused.get('reasonCode') == 'transaction_version', 'retired V4 failed at wrong stage')
            projected, _ = current.call(dict(**SCHEMA, command='project', rawBlock=blocks[h].hex()))
            block = projection(projected, trace.blocks[h])
            if current is early:
                prefix_projection(block)
            plan, _ = worker.call(dict(**SCHEMA, command='prepare', block=block, receivedAt=received))
            require(plan.get('outcome') == 'prepared', f'H{h}: worker prepare refused')
            receipts = execute(current, worker, plan['jobs'], block, h, manifest, consensus['activations'], trace)
            source_counts(trace, h, receipts, block)
            final = dict(**SCHEMA, command='finalize', receipts=receipts)
            answer, _ = worker.call(final)
            require(answer.get('outcome') == 'accepted' and answer.get('blockHash') == index[h]['blockHash'],
                    f'H{h}: worker/native history rejected')
            finals[h] = final
            frames.append(dict(request=source_request(f'original-{h}', h, blocks[h]), receivedAt=received, finalize=final))
    init_path = io.artifact('initialize.jsonl', wire(init))
    command = [path('probe'), path('sha'), path('blake'), '--script-history', str(init_path), '--note-tree', path('native')]
    rows = io.probe('checked-history', command, frames, [init_path])
    require(len(rows) == len(frames)+1 and rows[0]['initialization'] == initial, 'incomplete checked history')
    state = rows[0]['installed']
    for h, (frame, row) in enumerate(zip(frames, rows[1:], strict=True), 1):
        _strict_equal([row['request'], row['before']], [frame['request'], state], 'checked history parent')
        require(row.get('status') == 'ok' and row['installed']['tip'] == trace.blocks[h].block_hash,
                f'H{h}: checked history rejected')
        _strict_equal(row['preparedJobs'], [r['job'] for r in finals[h]['receipts']], 'checked prepared jobs')
        _check_script(row, finals[h]['receipts'], trace, consensus, h)
        state = row['installed']
    if retirement is not None:
        bad = dict(request=source_request('retired-v4', 482, retirement), receivedAt=received,
                   finalize=dict(**SCHEMA, command='finalize', receipts=[]))
        retry = dict(frames[-1])
        retry['request'] = dict(frames[-1]['request'], job=483)
        retirement_frames = frames[:-1] + [bad, retry]
        retirement_rows = io.probe('retirement-history', command, retirement_frames, [init_path])
        require(len(retirement_rows) == len(retirement_frames)+1, 'incomplete V4 retirement replay')
        denied, restored = retirement_rows[-2:]
        require(denied.get('status') == 'refused' and denied.get('kind') == 'prepare' and
                denied.get('code') == 'transaction-version' and denied.get('retained') is True and
                denied['installed'] == denied['before'] and restored.get('status') == 'ok' and
                restored['before'] == denied['installed'] and restored['installed']['tip'] == trace.blocks[-1].block_hash,
                'V4 retirement refusal/healthy retry failed')
    branch_height = 423 if name == 'nu7' else LAST[name]
    commands = [dict(op='advance', generation=h-1, blocks=[frames[h-1]], observe=False)
                for h in range(1, branch_height+1)]
    commands += [dict(op='detach', generation=branch_height, blocks=[], undo=[branch_height], observe=True),
                 dict(op='advance', generation=branch_height+1, blocks=[frames[branch_height-1]], observe=True)]
    branch_command = [path('branch'), path('sha'), path('blake'), path('native'), str(init_path), 'native']
    branched = io.probe('retained-branch', branch_command, commands, [init_path])
    require(len(branched) == len(commands)+1 and branched[0].get('status') == 'initialized', 'branch genesis failed')
    for h, row in enumerate(branched[1:branch_height+1], 1):
        require(row.get('status') == 'ok' and row.get('height') == h, f'branch H{h} failed')
    detached, replayed = branched[-2:]
    require(detached.get('status') == 'ok' and detached.get('tip') == trace.blocks[branch_height-1].block_hash and
            replayed.get('status') == 'ok' and replayed.get('tip') == trace.blocks[branch_height].block_hash,
            'retained V4 replay failed')
    return dict(name=name, through=LAST[name], tip=trace.blocks[-1].block_hash,
                occurrences=[[h, n, fmt] for h, n, fmt, _ in selected], sameBlock=list(same))


def run(args):
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    corpus, profile = args.corpus.resolve(strict=True), args.profile.resolve(strict=True)
    index = [json.loads(x) for x in (corpus / 'prefix.index.jsonl').read_bytes().splitlines()]
    deps = [corpus/'manifest.json', corpus/'prefix.index.jsonl', profile,
            *[corpus/x['path'] for x in index[:LAST[args.name]+1]], Path(__file__), *source_dependencies()]
    if args.name == 'nu7':
        controls = [json.loads(line) for line in (corpus/'controls.index.jsonl').read_bytes().splitlines()]
        retired, = [row for row in controls if row.get('name') == 'nu7-v4-post-activation']
        deps += [corpus/'controls.index.jsonl', corpus/retired['path']]
    ex = {key: identity(getattr(args, key).resolve(strict=True), executable=True)
          for key in ('worker', 'probe', 'branch', 'native', 'sha', 'blake', 'fhs')}
    report = dict(name=args.name, corpus=str(corpus), profile=str(profile),
                  dependencies=[identity(x.resolve(strict=True)) for x in deps], executables=ex)
    io = Exchanges(ROOT, output, probe_timeout=3600)
    report['result'] = schedule(report, io)
    report.update(sessions=io.sessions, probes=io.probes)
    (output/'report.json').write_bytes(wire(report))
    return report['result']


def check(output):
    output = output.resolve(strict=True)
    report, = records((output/'report.json').read_bytes())
    io = Replay(ROOT, output, report, lambda p: Path(p))
    result = schedule(report, io)
    _strict_equal(result, report['result'], 'later history replay result')
    require(len(io.sessions) == len(report['sessions']) and len(io.probes) == len(report['probes']),
            'unused saved exchange')
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode', choices=('run', 'check'))
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--name', choices=tuple(LAST))
    for name in ('corpus', 'profile', 'worker', 'probe', 'branch', 'native', 'sha', 'blake', 'fhs'):
        p.add_argument('--' + name, type=Path)
    a = p.parse_args()
    if a.mode == 'run':
        for name in ('name', 'corpus', 'profile', 'worker', 'probe', 'branch', 'native', 'sha', 'blake', 'fhs'):
            if getattr(a, name) is None:
                p.error('--' + name + ' is required for run')
        result = run(a)
    else:
        result = check(a.output)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
