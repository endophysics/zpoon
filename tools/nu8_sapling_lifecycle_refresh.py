#!/usr/bin/env python3
"""Refresh historical receipts for immutable A600 inputs with current providers."""
import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path

from orchard_action_context import _session
from nu8_sapling_lifecycle_issue import load, save
from nu8_sapling_lifecycle_reference import need, original_blocks, same, sha, wire
from utxo_provenance_reference import read_original
from nu8_route_inputs import program


def command(op, **fields):
    return dict(schemaVersion=2, command=op, **fields)


def execute(inputs, output, worker, native, blake):
    output.mkdir()
    profile = inputs / 'profile.json'
    document = load(profile)
    consensus = document['consensus']
    pin = sha(profile.read_bytes())
    init_path = inputs / 'initialize.jsonl'
    advance_path = inputs / 'advance.jsonl'
    source = list(original_blocks(init_path, advance_path))
    blocks = [read_original(raw) for raw in source]
    same(len(blocks), 600, 'expected original H599 prefix')
    index = output / 'prefix.index.jsonl'
    index.write_bytes(b''.join(wire(dict(height=i, path=f'blocks/{i:010}.raw', rawSha256=b.raw_sha256,
                                         blockHash=b.block_hash)) for i, b in enumerate(blocks)))
    environment = dict(ZPOON_HISTORY_BLAKE2B=str(blake), LEAN_NUM_THREADS='1', RAYON_NUM_THREADS='2', TOKIO_WORKER_THREADS='2')
    launches = []
    with (ExitStack() as stack, (output / 'advance.jsonl').open('xb') as advanced,
          advance_path.open('rb') as previous):
        def launch(label, argv):
            args = list(map(str, argv))
            return stack.enter_context(_session(output, output, label, args, launches, env=os.environ | environment))

        w = launch('worker', [worker])
        args = ['--profile', profile, '--prefix-index', index]
        indexed = launch('indexed', [native, '--sigops-prefix', *args])
        modern = launch('modern', [native, '--primitives', *args])
        for p in (indexed, modern):
            hello, _ = p.call(command('hello'))
            same((hello['outcome'], hello['profileSha256']), ('ok', pin), 'native profile')

        for i, (raw, block) in enumerate(zip(source, blocks, strict=True)):
            provider = indexed if i < consensus['activations']['nu5'] else modern
            result, _ = provider.call(command('project', rawBlock=raw.hex()))
            same(result['outcome'], 'ok', f'H{i} source projection')
            projection = result['block']
            info = block.record(i)
            same((projection['hash'], projection['parentHash'], projection['rawSha256']),
                 (info['blockHash'], info['parentHash'], info['rawSha256']), 'original projection owner')
            for tx, row in zip(block.transactions, projection['transactions'], strict=True):
                if not tx.version_word & 0x80000000:
                    same(row['versionGroupId'], None, 'unflagged representation')
                    row['versionGroupId'] = 0  # historical worker's unflagged transport sentinel
            if i:
                request = json.loads(next(previous))
                original, = request['blocks']
                prepared, _ = w.call(command('prepare', block=projection, receivedAt=original['receivedAt']))
                same(prepared['outcome'], 'prepared', f'H{i} worker prepare')
                jobs = prepared['jobs']
            else:
                jobs = [info | dict(kind=0, profileSha256=pin, txIndex=0, joinSplitIndex=0, previousOutputs=[],
                                    sproutFrontier='', saplingFrontier='', sproutAnchorTrees=[], history=None)]
            got, _ = provider.call(command('execute', jobs=jobs))
            same(got['outcome'], 'ok', f'H{i} native transport')
            receipts = got['receipts']
            provider.jobs_submitted += len(jobs)
            provider.receipts_observed += len(receipts)
            same([r['job'] for r in receipts], jobs, f'H{i} native job echo')
            need(all(r['ok'] for r in receipts), f'H{i} native refusal: {[r["code"] for r in receipts if not r["ok"]]}')
            if i:
                final = command('finalize', receipts=receipts)
                accepted, _ = w.call(final)
                same((accepted['outcome'], accepted.get('height'), accepted.get('blockHash')),
                     ('accepted', i, block.block_hash), f'H{i} historical installation: {accepted}')
                advanced.write(wire(request | {'blocks': [original | {'finalize': final}]}))
            else:
                receipt, = receipts
                init = command('initialize', profileId=document['profileId'], profileSha256=pin, consensus=consensus,
                               zebraCompatible=document['network']['zebraCompatible'], block=projection, receipt=receipt)
                same(init, load(init_path), 'original genesis can be reused')
                accepted, _ = w.call(init)
                same((accepted['outcome'], accepted['blockHash']), ('initialized', block.block_hash), 'genesis ready')
            if i % 25 == 0:
                print('installed', i, flush=True)
        same(next(previous, None), None, 'original input length')
        snapshot, _ = w.call(command('snapshot'))
        same(snapshot[0]['state'], load(inputs / 'retained-h599.json')['state']['snapshot'][0]['state'], 'refreshed H599 state')
    save(output / 'launch.json', dict(executables={exe.name: program(exe) for exe in (worker, native, blake)},
                                     sessions=launches, environment=environment))


def main():
    args = argparse.ArgumentParser(description=__doc__)
    for k in ('inputs', 'out', 'worker', 'native', 'blake'):
        args.add_argument('--' + k, type=lambda s: Path(s).resolve(), required=True)
    a = args.parse_args()
    execute(a.inputs, a.out, a.worker, a.native, a.blake)


if __name__ == '__main__':
    main()
