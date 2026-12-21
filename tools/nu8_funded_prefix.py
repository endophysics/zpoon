#!/usr/bin/env python3
"""Replay original funded-chain bytes through the historical source-bound probe.

The full profile is fixed before replay. Pre-NU5 recorded observations are
reused only after a checked profile-identity projection, retained separately;
later receipts are freshly executed by the historical native provider.
"""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from sapling_recovery_transport import load_pinned_script_frames, SCRIPT_AUTHORITY


def enc(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':')) + '\n'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    p = argparse.ArgumentParser()
    for key in ('profile', 'genesis', 'corpus', 'probe', 'native', 'sha', 'blake', 'output', 'authority'):
        p.add_argument('--' + key, type=Path, required=True)
    a = p.parse_args()
    a.output.mkdir(parents=True, exist_ok=False)
    profile_data = a.profile.read_bytes()
    profile = json.loads(profile_data)
    init = json.loads(a.genesis.read_bytes())
    old_init = copy.deepcopy(init)
    if sha((a.authority / 'script-vm-capsule.json').read_bytes()) != SCRIPT_AUTHORITY:
        raise ValueError('foreign pre-NU5 authority')
    if a.genesis.read_bytes() != (a.authority / 'initialize.jsonl').read_bytes():
        raise ValueError('genesis does not match authority')
    def pre_nu5(consensus):
        c = copy.deepcopy(consensus)
        c['activations'].pop('nu8', None)
        c.pop('nu7')
        c['subsidy']['fundingStreams'] = [s for s in c['subsidy']['fundingStreams'] if s['startHeight'] <= 107]
        return c
    if (pre_nu5(old_init['consensus']) != pre_nu5(profile['consensus'])
            or old_init['consensus']['activations']['nu7'] <= 107):
        raise ValueError('pre-NU5 deployment semantics differ')
    frames = {int(f['request']['id'][9:]): f for f in load_pinned_script_frames(a.authority)
              if f['request']['id'].startswith('original-') and f['request']['id'][9:].isdigit()}
    if not set(range(1, 108)).issubset(frames):
        raise ValueError('pre-NU5 authority incomplete')
    init.update(profileId=profile['profileId'], profileSha256=sha(profile_data),
                consensus=profile['consensus'], zebraCompatible=profile['network']['zebraCompatible'])
    init_path = a.output / 'initialize.jsonl'
    manifest = json.loads((a.corpus / 'manifest.json').read_bytes())
    index_data = (a.corpus / 'prefix.index.jsonl').read_bytes()
    if sha(index_data) != manifest['indexSha256']:
        raise ValueError('corpus index identity mismatch')
    rows = [json.loads(line) for line in index_data.splitlines()]
    if len(rows) < 506 or any(r['height'] != h for h, r in enumerate(rows)):
        raise ValueError('incomplete corpus')
    with (a.output / 'probe.stderr').open('w') as pe, (a.output / 'native.stderr').open('w') as ne, \
         (a.output / 'probe.requests.jsonl').open('w') as pq, (a.output / 'probe.responses.jsonl').open('w') as pr, \
         (a.output / 'native.requests.jsonl').open('w') as nq, (a.output / 'native.responses.jsonl').open('w') as nr, \
         (a.output / 'applicability.jsonl').open('w') as applicability, \
         (a.output / 'advance-through505.jsonl').open('w') as advances:
        native = subprocess.Popen([str(a.native), '--primitives', '--profile', str(a.profile), '--prefix-index', str(a.corpus / 'prefix.index.jsonl')], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=ne, text=True, bufsize=1)
        probe = None
        def receive(proc, log):
            line = proc.stdout.readline()
            if not line:
                raise RuntimeError('provider closed stdout; see stderr')
            log.write(line); log.flush()
            return json.loads(line)
        def send(proc, value, log):
            line = enc(value)
            log.write(line); log.flush()
            proc.stdin.write(line); proc.stdin.flush()
        try:
            send(native, {'schemaVersion': 2, 'command': 'hello'}, nq)
            hello = receive(native, nr)
            if hello.get('outcome') != 'ok' or hello.get('profileSha256') != sha(profile_data):
                raise ValueError(f'native profile refused: {hello}')
            job = init['receipt']['job']
            job['profileSha256'] = sha(profile_data)
            send(native, {'schemaVersion': 2, 'command': 'project', 'rawBlock': profile['consensus']['genesis']['rawHex']}, nq)
            projected_genesis = receive(native, nr)
            if projected_genesis.get('outcome') != 'ok' or projected_genesis['block']['rawSha256'] != job['rawSha256']:
                raise ValueError(f'genesis projection refused: {projected_genesis}')
            projected_block = copy.deepcopy(projected_genesis['block'])
            for tx in projected_block['transactions']:
                if not tx['overwintered'] and tx['versionGroupId'] is None:
                    tx['versionGroupId'] = 0
            if projected_block != old_init['block']:
                raise ValueError('genesis native projection differs from original')
            applicability.write(enc({'height': 0, 'oldReceipt': old_init['receipt'], 'mappedJob': job,
                                     'oldProfileSha256': old_init['profileSha256'], 'newProfileSha256': sha(profile_data)}))
            init_path.write_text(enc(init))
            probe = subprocess.Popen([str(a.probe), str(a.sha), str(a.blake), str(a.native), str(init_path), 'local'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=pe, text=True, bufsize=1)
            first = receive(probe, pr)
            if first.get('status') != 'initialized':
                raise ValueError(f'genesis refused: {first}')
            for h in range(1, 506):
                row = rows[h]
                raw = (a.corpus / row['path']).read_bytes()
                if sha(raw) != row['rawSha256']:
                    raise ValueError(f'H{h}: corpus bytes changed')
                frame = copy.deepcopy(frames[h]) if h < 108 else {'request': {'id': f'funded-prefix-{h}', 'job': h, 'start': 0, 'limit': len(raw), 'parentHistoryRoot': None, 'sourceHex': raw.hex()}, 'receivedAt': manifest['receivedAt'], 'finalize': {'schemaVersion': 2, 'command': 'finalize', 'receipts': []}}
                if bytes.fromhex(frame['request']['sourceHex']) != raw:
                    raise ValueError(f'H{h}: authority source mismatch')
                send(probe, {'op': 'prepare', 'generation': h-1, 'blocks': [frame], 'observe': False}, pq)
                prepared = receive(probe, pr)
                if prepared.get('status') != 'ok' or prepared.get('pending') != h-1:
                    raise ValueError(f'H{h}: preparation refused: {prepared}')
                send(native, {'schemaVersion': 2, 'command': 'project', 'rawBlock': raw.hex()}, nq)
                projected = receive(native, nr)
                if projected.get('outcome') != 'ok' or projected['block']['rawSha256'] != row['rawSha256'] or projected['block']['hash'] != row['blockHash']:
                    raise ValueError(f'H{h}: native projection mismatch: {projected}')
                jobs = prepared['jobs']
                if h < 108:
                    old_receipts = copy.deepcopy(frame['finalize']['receipts'])
                    mapped = copy.deepcopy(old_receipts)
                    for receipt in mapped:
                        if receipt['job']['profileSha256'] != old_init['profileSha256']:
                            raise ValueError(f'H{h}: foreign original receipt')
                        receipt['job']['profileSha256'] = sha(profile_data)
                    if [r['job'] for r in mapped] != jobs:
                        raise ValueError(f'H{h}: projected job differs beyond profile identity')
                    applicability.write(enc({'height': h, 'oldReceipts': old_receipts, 'mappedJobs': jobs,
                                             'oldProfileSha256': old_init['profileSha256'], 'newProfileSha256': sha(profile_data)}))
                    applicability.flush()
                    frame['finalize']['receipts'] = mapped
                else:
                    send(native, {'schemaVersion': 2, 'command': 'execute', 'jobs': jobs}, nq)
                    executed = receive(native, nr)
                    if executed.get('outcome') != 'ok' or [r['job'] for r in executed['receipts']] != jobs:
                        raise ValueError(f'H{h}: native receipt mismatch: {executed}')
                    frame['finalize']['receipts'] = executed['receipts']
                advance = {'op': 'advance', 'generation': h-1, 'blocks': [frame], 'observe': h == 505}
                advances.write(enc(advance)); advances.flush()
                send(probe, advance, pq)
                result = receive(probe, pr)
                if result.get('status') != 'ok' or result.get('height') != h or result.get('tip') != row['blockHash']:
                    raise ValueError(f'H{h}: refused: {result}')
                if h == 505:
                    (a.output / 'h505.json').write_text(enc(result))
                print(f'H{h} accepted', file=sys.stderr, flush=True)
            send(native, {'schemaVersion': 2, 'command': 'close'}, nq)
            if receive(native, nr).get('outcome') != 'closed':
                raise ValueError('native close failed')
        finally:
            if probe is not None:
                probe.stdin.close()
                probe.wait()
            native.stdin.close()
            native.wait()


if __name__ == '__main__':
    main()
