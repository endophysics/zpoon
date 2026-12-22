#!/usr/bin/env python3
"""Mine a funded historical fork and replay each block with fresh receipts.

The input cut must be a successful profile-bound genesis replay. Outputs include
all requests, replies and mined bytes; this does not assert public ancestry.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

import nu8_acceptance_projection as projection
import nu8_deployment_reference as reference
from nu8_funded_prefix_mine import retarget
import nu8_suffix as suffix
import v7_reference as wire
import v7_transparent_cases as transparent


def enc(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':')) + '\n'


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def run(a):
    profile_data = a.profile.read_bytes()
    profile = json.loads(profile_data)
    consensus = profile['consensus']
    activation = consensus['activations']['nu8']
    parent = json.loads((a.prefix / 'parent.json').read_bytes())
    state = parent['state']['snapshot'][0]['state']
    if state['profileSha256'] != sha(profile_data) or state['profileId'] != profile['profileId']:
        raise ValueError('fork parent has foreign profile')
    cut = state['height']
    if not consensus['activations']['nu7'] <= cut < activation-1:
        raise ValueError('fork cut outside NU7 predecessor domain')
    header_rows = projection._page_contents(parent['state']['snapshot'])['headers']
    if len(header_rows) < 113 or header_rows[-1]['hash'] != state['tip']:
        raise ValueError('fork parent lacks the real retained difficulty window')
    window = [(row['time'], row['nBits']) for row in header_rows]
    limit = int(consensus['pow']['powLimit'], 16)
    a.output.mkdir(parents=True, exist_ok=False)
    with (a.output / 'probe.stderr').open('w') as pe, (a.output / 'native.stderr').open('w') as ne, \
         (a.output / 'probe.requests.jsonl').open('w') as pq, (a.output / 'probe.responses.jsonl').open('w') as pr, \
         (a.output / 'native.requests.jsonl').open('w') as nq, (a.output / 'native.responses.jsonl').open('w') as nr, \
         (a.output / 'advance.jsonl').open('w') as advances:
        probe = subprocess.Popen([str(a.probe), str(a.sha), str(a.blake), str(a.native),
                                  str(a.prefix / 'initialize.jsonl'), 'local'], stdin=subprocess.PIPE,
                                 stdout=subprocess.PIPE, stderr=pe, text=True, bufsize=1)
        native = subprocess.Popen([str(a.native), '--primitives', '--profile', str(a.profile),
                                   '--prefix-index', str(a.corpus / 'prefix.index.jsonl')], stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE, stderr=ne, text=True, bufsize=1)
        def send(proc, obj, log):
            line = enc(obj); log.write(line); log.flush()
            proc.stdin.write(line); proc.stdin.flush()
        def receive(proc, log):
            line = proc.stdout.readline()
            if not line:
                raise RuntimeError('provider closed stdout; see stderr')
            log.write(line); log.flush()
            return json.loads(line)
        try:
            if receive(probe, pr).get('status') != 'initialized':
                raise ValueError('genesis refused')
            send(native, {'schemaVersion': 2, 'command': 'hello'}, nq)
            if receive(native, nr).get('profileSha256') != sha(profile_data):
                raise ValueError('native profile mismatch')
            for line in (a.prefix / 'advance.jsonl').read_text().splitlines():
                req = json.loads(line)
                advances.write(enc(req))
                send(probe, req, pq)
                result = receive(probe, pr)
                if result.get('status') != 'ok':
                    raise ValueError('cut replay refused')
            if result != parent:
                raise ValueError('cut replay differs from saved observation')
            for h in range(cut + 1, activation):
                prior = result['state']['snapshot'][0]['state']
                plan = reference.historical_rewards(consensus, h, prior['nsmValueBalance'])
                outputs = [transparent.legacy(plan['claim'], b'\x51')]
                outputs.extend(transparent.legacy(value, bytes.fromhex(script)) for value, script in plan['direct'])
                branch = prior['history']['branchId']
                tx = suffix.old_coinbase(6, branch, h, outputs)
                timestamp = window[-1][0] + 75
                bits = retarget(window, limit)
                parent_id = bytes.fromhex(prior['tip'])[::-1]
                header = (b'\x04\x00\x00\x00' + parent_id + bytes(64) + timestamp.to_bytes(4, 'little') +
                          bits.to_bytes(4, 'little') + bytes(32) + b'\xfd\x40\x05' + bytes(1344))
                cut_context = {'profile': sha(profile_data), 'revision': wire.SOURCE, 'activation': str(activation),
                    'maxSubsidy': str(consensus['subsidy']['maxSubsidy']), 'parentId': parent_id.hex(),
                    'parent': str(h-1), 'height': str(h)}
                candidate, _ = suffix.block_candidate(header, [tx], prior['history']['root'], branch, cut_context)
                mined = bytes.fromhex(subprocess.check_output([str(a.miner), candidate[:140].hex(), str(a.workers)], text=True).strip())
                if len(mined) != 1487 or mined[:108] != candidate[:108]:
                    raise ValueError('foreign mined header')
                raw = mined + candidate[1487:]
                (a.output / f'h{h}.raw').write_bytes(raw)
                frame = {'request': {'id': f'deployment-fork-{h}', 'job': h, 'start': 0, 'limit': len(raw),
                                     'parentHistoryRoot': None, 'sourceHex': raw.hex()},
                         'receivedAt': timestamp + 600,
                         'finalize': {'schemaVersion': 2, 'command': 'finalize', 'receipts': []}}
                send(probe, {'op': 'prepare', 'generation': h-1, 'blocks': [frame], 'observe': False}, pq)
                prepared = receive(probe, pr)
                if prepared.get('status') != 'ok' or prepared.get('pending') != h-1:
                    raise ValueError(f'H{h}: preparation refused: {prepared}')
                send(native, {'schemaVersion': 2, 'command': 'project', 'rawBlock': raw.hex()}, nq)
                projected = receive(native, nr)
                if projected.get('outcome') != 'ok' or projected['block']['rawSha256'] != sha(raw):
                    raise ValueError(f'H{h}: projection refused')
                jobs = prepared['jobs']
                send(native, {'schemaVersion': 2, 'command': 'execute', 'jobs': jobs}, nq)
                executed = receive(native, nr)
                if executed.get('outcome') != 'ok' or [r['job'] for r in executed.get('receipts', [])] != jobs:
                    raise ValueError(f'H{h}: fresh receipts refused')
                frame['finalize']['receipts'] = executed['receipts']
                advance = {'op': 'advance', 'generation': h-1, 'blocks': [frame], 'observe': True}
                advances.write(enc(advance)); advances.flush()
                send(probe, advance, pq)
                result = receive(probe, pr)
                if result.get('status') != 'ok' or result.get('height') != h:
                    raise ValueError(f'H{h}: rejected: {result}')
                actual = result['state']['snapshot'][0]['state']
                if (actual['nsmValueBalance'], actual['deferredValueBalance']) != (
                        plan['reserve'], prior['deferredValueBalance'] + plan['deferred']):
                    raise ValueError(f'H{h}: independent economics mismatch')
                window.append((timestamp, bits))
            (a.output / 'parent.json').write_text(enc(result))
            send(native, {'schemaVersion': 2, 'command': 'close'}, nq)
            if receive(native, nr).get('outcome') != 'closed':
                raise ValueError('native close failed')
        finally:
            probe.stdin.close(); native.stdin.close()
            probe.wait(); native.wait()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('profile', 'prefix', 'corpus', 'probe', 'native', 'sha', 'blake', 'miner', 'output'):
        p.add_argument('--' + key, type=Path, required=True)
    p.add_argument('--workers', type=int, default=2)
    run(p.parse_args())


if __name__ == '__main__':
    main()
