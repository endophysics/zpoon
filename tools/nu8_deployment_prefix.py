#!/usr/bin/env python3
"""Replay original corpus bytes under a profile with newly executed receipts.

Pre-NU5 recorded primitive results are reused only through a checked
unchanged-dependency bridge, explicitly recorded as such. Later jobs are freshly
executed. The corpus must already follow the profile through A-1.
"""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import subprocess

from sapling_recovery_transport import load_pinned_script_frames, SCRIPT_AUTHORITY
import nu8_header_provider as headers


def enc(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':')) + '\n'


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def run(a):
    data = a.profile.read_bytes()
    profile = json.loads(data)
    genesis_data = a.genesis.read_bytes()
    init = json.loads(genesis_data)
    old_init = copy.deepcopy(init)
    if (digest((a.authority / 'script-vm-capsule.json').read_bytes()) != SCRIPT_AUTHORITY or
            genesis_data != (a.authority / 'initialize.jsonl').read_bytes()):
        raise ValueError('foreign pre-NU5 authority')
    consensus = profile['consensus']
    def pre_nu5(c):
        c = copy.deepcopy(c)
        c['activations'].pop('nu8', None)
        c.pop('nu8Stop', None)
        c.pop('nu7')
        c['subsidy']['fundingStreams'] = [s for s in c['subsidy']['fundingStreams'] if s['startHeight'] <= 107]
        return c
    if pre_nu5(old_init['consensus']) != pre_nu5(consensus) or consensus['activations']['nu7'] <= 107:
        raise ValueError('pre-NU5 semantics changed')
    frames = {int(f['request']['id'][9:]): f for f in load_pinned_script_frames(a.authority)
              if f['request']['id'].startswith('original-') and f['request']['id'][9:].isdigit()}
    if not set(range(1, 108)).issubset(frames):
        raise ValueError('pre-NU5 authority incomplete')
    activation = consensus['activations']['nu8']
    cut = activation - 1 if a.cut is None else a.cut
    if not 1 <= cut < activation:
        raise ValueError('cut must be a positive historical height before NU8')
    manifest = json.loads((a.corpus / 'manifest.json').read_bytes())
    index = (a.corpus / 'prefix.index.jsonl').read_bytes()
    if digest(index) != manifest['indexSha256']:
        raise ValueError('corpus index digest mismatch')
    rows = [json.loads(line) for line in index.splitlines()]
    if len(rows) <= cut or any(row['height'] != h for h, row in enumerate(rows)):
        raise ValueError('corpus does not reach cut')
    if init['block']['rawSha256'] != consensus['genesis']['rawSha256']:
        raise ValueError('foreign genesis')
    identity = digest(data)
    init.update(profileId=profile['profileId'], profileSha256=identity,
                consensus=consensus, zebraCompatible=profile['network']['zebraCompatible'])
    job = copy.deepcopy(init['receipt']['job'])
    job['profileSha256'] = identity
    a.output.mkdir(parents=True, exist_ok=False)
    with (a.output / 'probe.stderr').open('w') as pe, (a.output / 'native.stderr').open('w') as ne, \
         (a.output / 'probe.requests.jsonl').open('w') as pq, (a.output / 'probe.responses.jsonl').open('w') as pr, \
         (a.output / 'native.requests.jsonl').open('w') as nq, (a.output / 'native.responses.jsonl').open('w') as nr, \
         (a.output / 'applicability.jsonl').open('w') as applicability, \
         (a.output / 'advance.jsonl').open('w') as advances:
        native = subprocess.Popen([str(a.native), '--primitives', '--profile', str(a.profile),
                                   '--prefix-index', str(a.corpus / 'prefix.index.jsonl')], stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE, stderr=ne, text=True, bufsize=1)
        probe = None
        def send(proc, obj, log):
            line = enc(obj)
            log.write(line); log.flush()
            proc.stdin.write(line); proc.stdin.flush()
        def receive(proc, log):
            line = proc.stdout.readline()
            if not line:
                raise RuntimeError('provider closed stdout; see stderr')
            log.write(line); log.flush()
            return json.loads(line)
        try:
            send(native, {'schemaVersion': 2, 'command': 'hello'}, nq)
            hello = receive(native, nr)
            if hello.get('outcome') != 'ok' or hello.get('profileSha256') != identity:
                raise ValueError('foreign native provider profile')
            send(native, {'schemaVersion': 2, 'command': 'project',
                          'rawBlock': consensus['genesis']['rawHex']}, nq)
            projected = receive(native, nr)
            if (projected.get('outcome') != 'ok' or
                    projected.get('block', {}).get('rawSha256') != job['rawSha256']):
                raise ValueError('fresh genesis projection unavailable')
            projected_block = copy.deepcopy(projected['block'])
            for tx in projected_block['transactions']:
                if not tx['overwintered'] and tx['versionGroupId'] is None:
                    tx['versionGroupId'] = 0
            if projected_block != old_init['block']:
                raise ValueError('genesis projection differs from recorded original')
            genesis_raw = bytes.fromhex(consensus['genesis']['rawHex'])
            if not headers.verify(genesis_raw[:1487], 200, 9):
                raise ValueError('genesis Equihash failed')
            original_receipt = copy.deepcopy(old_init['receipt'])
            if original_receipt['job']['profileSha256'] != old_init['profileSha256']:
                raise ValueError('foreign genesis receipt')
            mapped_receipt = copy.deepcopy(original_receipt)
            mapped_receipt['job']['profileSha256'] = identity
            if mapped_receipt['job'] != job:
                raise ValueError('genesis job changed beyond profile identity')
            init['receipt'] = mapped_receipt
            applicability.write(enc({'height': 0, 'basis': 'recorded-pre-nu5-primitive',
                'sourceSha256': digest(genesis_raw), 'oldProfileSha256': old_init['profileSha256'],
                'newProfileSha256': identity, 'oldReceipt': original_receipt, 'mappedJob': job}))
            applicability.flush()
            init_path = a.output / 'initialize.jsonl'
            init_path.write_text(enc(init))
            probe = subprocess.Popen([str(a.probe), str(a.sha), str(a.blake), str(a.native), str(init_path), 'local'],
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=pe, text=True, bufsize=1)
            if receive(probe, pr).get('status') != 'initialized':
                raise ValueError('genesis refused')
            for h in range(1, cut + 1):
                row = rows[h]
                raw = (a.corpus / row['path']).read_bytes()
                if digest(raw) != row['rawSha256']:
                    raise ValueError(f'H{h}: corpus bytes changed')
                frame = (copy.deepcopy(frames[h]) if h < 108 else
                         {'request': {'id': f'deployment-prefix-{h}', 'job': h, 'start': 0, 'limit': len(raw),
                                      'parentHistoryRoot': None, 'sourceHex': raw.hex()},
                          'receivedAt': manifest['receivedAt'],
                          'finalize': {'schemaVersion': 2, 'command': 'finalize', 'receipts': []}})
                if bytes.fromhex(frame['request']['sourceHex']) != raw:
                    raise ValueError(f'H{h}: recorded authority source differs')
                if h < 108 and not headers.verify(raw[:1487], 200, 9):
                    raise ValueError(f'H{h}: Equihash failed')
                send(probe, {'op': 'prepare', 'generation': h-1, 'blocks': [frame], 'observe': False}, pq)
                prepared = receive(probe, pr)
                if prepared.get('status') != 'ok' or prepared.get('pending') != h-1:
                    raise ValueError(f'H{h}: preparation refused: {prepared}')
                send(native, {'schemaVersion': 2, 'command': 'project', 'rawBlock': raw.hex()}, nq)
                projected = receive(native, nr)
                block = projected.get('block', {})
                if projected.get('outcome') != 'ok' or block.get('rawSha256') != row['rawSha256'] or block.get('hash') != row['blockHash']:
                    raise ValueError(f'H{h}: native projection differs')
                jobs = prepared['jobs']
                if h < 108:
                    old_receipts = copy.deepcopy(frame['finalize']['receipts'])
                    receipts = copy.deepcopy(old_receipts)
                    for receipt in receipts:
                        if receipt['job']['profileSha256'] != old_init['profileSha256']:
                            raise ValueError(f'H{h}: foreign original receipt')
                        receipt['job']['profileSha256'] = identity
                    if [r['job'] for r in receipts] != jobs:
                        raise ValueError(f'H{h}: job changed beyond profile identity')
                    applicability.write(enc({'height': h, 'basis': 'recorded-pre-nu5-primitive',
                        'sourceSha256': digest(raw), 'oldProfileSha256': old_init['profileSha256'],
                        'newProfileSha256': identity, 'oldReceipts': old_receipts, 'mappedJobs': jobs}))
                    applicability.flush()
                else:
                    send(native, {'schemaVersion': 2, 'command': 'execute', 'jobs': jobs}, nq)
                    executed = receive(native, nr)
                    receipts = executed.get('receipts', [])
                    if executed.get('outcome') != 'ok' or [r.get('job') for r in receipts] != jobs:
                        raise ValueError(f'H{h}: fresh receipts unavailable')
                frame['finalize']['receipts'] = receipts
                advance = {'op': 'advance', 'generation': h-1, 'blocks': [frame], 'observe': h == cut}
                advances.write(enc(advance)); advances.flush()
                send(probe, advance, pq)
                result = receive(probe, pr)
                if result.get('status') != 'ok' or result.get('height') != h or result.get('tip') != row['blockHash']:
                    raise ValueError(f'H{h}: refused: {result}')
            (a.output / 'parent.json').write_text(enc(result))
            send(native, {'schemaVersion': 2, 'command': 'close'}, nq)
            if receive(native, nr).get('outcome') != 'closed':
                raise ValueError('native close failed')
        finally:
            if probe is not None:
                probe.stdin.close(); probe.wait()
            native.stdin.close(); native.wait()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('profile', 'genesis', 'authority', 'corpus', 'probe', 'native', 'sha', 'blake', 'output'):
        p.add_argument('--' + key, type=Path, required=True)
    p.add_argument('--cut', type=int, help='historical fork point, defaults to A-1')
    run(p.parse_args())


if __name__ == '__main__':
    main()
