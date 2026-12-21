#!/usr/bin/env python3
"""Mine and replay no-fee historical funded successors; outputs are fixtures."""
import argparse
import hashlib
import json
from pathlib import Path
import statistics
import subprocess
import sys
import time

import nu8_suffix as suffix
import v7_reference as wire
import v7_transparent_cases as transparent


def enc(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':')) + '\n'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def decode(bits):
    exponent, mantissa = bits >> 24, bits & 0x7fffff
    return mantissa >> (8 * (3-exponent)) if exponent <= 3 else mantissa << (8 * (exponent-3))


def compact(target):
    exponent = (target.bit_length() + 8) // 8
    mantissa = target << (8 * (3-exponent)) if exponent <= 3 else target >> (8 * (exponent-3))
    return (exponent << 24) | mantissa


def retarget(headers, pow_limit):
    window, spacing = 102, 25
    values = [decode(bits) for _, bits in headers[-window:]]
    parent = int(statistics.median(sorted(t for t, _ in headers[-11:])))
    older = int(statistics.median(sorted(t for t, _ in headers[-window-11:-window])))
    span = window * spacing
    diff = parent - older - span
    adjusted = span + (abs(diff) // 4) * (-1 if diff < 0 else 1)
    bounded = max(span * 84 // 100, min(span * 132 // 100, adjusted))
    return compact(min(pow_limit, (sum(values) // window) // span * bounded))


def main():
    p = argparse.ArgumentParser()
    for key in ('prefix', 'corpus', 'profile', 'probe', 'native', 'sha', 'blake', 'miner', 'output'):
        p.add_argument('--' + key, type=Path, required=True)
    p.add_argument('--workers', type=int, default=6)
    a = p.parse_args()
    a.output.mkdir(parents=True, exist_ok=False)
    profile_data = a.profile.read_bytes()
    profile = json.loads(profile_data)
    rows = [json.loads(x) for x in (a.corpus / 'prefix.index.jsonl').read_bytes().splitlines()]
    headers = []
    for row in rows[393:506]:
        raw = (a.corpus / row['path']).read_bytes()
        if sha(raw) != row['rawSha256']:
            raise ValueError('historical header source changed')
        headers.append((int.from_bytes(raw[100:104], 'little'), int.from_bytes(raw[104:108], 'little')))
    template = (a.corpus / rows[505]['path']).read_bytes()[:140]
    limit = int(profile['consensus']['pow']['powLimit'], 16)
    recipient = bytes.fromhex(profile['consensus']['subsidy']['fundingStreams'][5]['recipients'][-1]['scriptPubKey'])
    expected = json.loads((a.prefix / 'h505.json').read_bytes())
    with (a.output / 'probe.stderr').open('w') as pe, (a.output / 'native.stderr').open('w') as ne, \
         (a.output / 'probe.requests.jsonl').open('w') as pq, (a.output / 'probe.responses.jsonl').open('w') as pr, \
         (a.output / 'native.requests.jsonl').open('w') as nq, (a.output / 'native.responses.jsonl').open('w') as nr, \
         (a.output / 'advance.jsonl').open('w') as advances:
        probe = subprocess.Popen([str(a.probe), str(a.sha), str(a.blake), str(a.native), str(a.prefix / 'initialize.jsonl'), 'local'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=pe, text=True, bufsize=1)
        native = subprocess.Popen([str(a.native), '--primitives', '--profile', str(a.profile), '--prefix-index', str(a.corpus / 'prefix.index.jsonl')], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=ne, text=True, bufsize=1)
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
            if receive(probe, pr).get('status') != 'initialized':
                raise ValueError('genesis refused')
            send(native, {'schemaVersion': 2, 'command': 'hello'}, nq)
            if receive(native, nr).get('profileSha256') != sha(profile_data):
                raise ValueError('native profile mismatch')
            for line in (a.prefix / 'advance-through505.jsonl').read_text().splitlines():
                request = json.loads(line)
                send(probe, request, pq)
                result = receive(probe, pr)
                if result.get('status') != 'ok':
                    raise ValueError(f'prefix replay refused: {result}')
            if result != expected:
                raise ValueError('replayed H505 differs')
            for h in range(506, 600):
                parent = result['state']['snapshot'][0]['state']
                reserve = parent['nsmValueBalance']
                scheduled = (1_250_000_000 // 2 // 3) // 2
                additional = (reserve * (6_931_680_000 // 864) + 9_999_999_999) // 10_000_000_000
                subsidy = scheduled + additional
                funding = subsidy * 8 // 100
                deferred = subsidy * 12 // 100
                branch = parent['history']['branchId']
                tx = suffix.old_coinbase(6, branch, h, [transparent.legacy(subsidy - funding - deferred, b'\x51'), transparent.legacy(funding, recipient)])
                candidate_time = headers[-1][0] + 300
                bits = retarget(headers, limit)
                header = bytearray(template)
                header[4:36] = bytes.fromhex(parent['tip'])[::-1]
                header[100:104] = candidate_time.to_bytes(4, 'little')
                header[104:108] = bits.to_bytes(4, 'little')
                cut = {'profile': parent['profileSha256'], 'revision': wire.SOURCE, 'activation': '600', 'maxSubsidy': '1250000000', 'parentId': header[4:36].hex(), 'parent': str(h-1), 'height': str(h)}
                candidate, _ = suffix.block_candidate(bytes(header) + b'\xfd\x40\x05' + bytes(1344), [tx], parent['history']['root'], branch, cut)
                (a.output / f'h{h}-candidate.raw').write_bytes(candidate)
                start = time.monotonic()
                mined = subprocess.run([str(a.miner), candidate[:140].hex(), str(a.workers)], check=True, stdout=subprocess.PIPE, text=True)
                mined_header = bytes.fromhex(mined.stdout.strip())
                if mined_header[:108] != candidate[:108] or len(mined_header) != 1487:
                    raise ValueError('foreign mined header')
                raw = mined_header + candidate[1487:]
                (a.output / f'h{h}.raw').write_bytes(raw)
                frame = {'request': {'id': f'funded-prefix-{h}', 'job': h, 'start': 0, 'limit': len(raw), 'parentHistoryRoot': None, 'sourceHex': raw.hex()}, 'receivedAt': candidate_time + 600, 'finalize': {'schemaVersion': 2, 'command': 'finalize', 'receipts': []}}
                send(probe, {'op': 'prepare', 'generation': h-1, 'blocks': [frame], 'observe': False}, pq)
                prepared = receive(probe, pr)
                if prepared.get('status') != 'ok' or prepared.get('pending') != h-1:
                    raise ValueError(f'H{h}: preparation refused: {prepared}')
                send(native, {'schemaVersion': 2, 'command': 'project', 'rawBlock': raw.hex()}, nq)
                projected = receive(native, nr)
                if projected.get('outcome') != 'ok' or projected['block']['rawSha256'] != sha(raw):
                    raise ValueError(f'H{h}: projection refused: {projected}')
                jobs = prepared['jobs']
                send(native, {'schemaVersion': 2, 'command': 'execute', 'jobs': jobs}, nq)
                executed = receive(native, nr)
                if executed.get('outcome') != 'ok' or [r['job'] for r in executed['receipts']] != jobs:
                    raise ValueError(f'H{h}: native receipt mismatch: {executed}')
                frame['finalize']['receipts'] = executed['receipts']
                advance = {'op': 'advance', 'generation': h-1, 'blocks': [frame], 'observe': True}
                advances.write(enc(advance)); advances.flush()
                send(probe, advance, pq)
                result = receive(probe, pr)
                if result.get('status') != 'ok' or result.get('height') != h:
                    raise ValueError(f'H{h}: refused: {result}')
                actual = result['state']['snapshot'][0]['state']
                if actual['nsmValueBalance'] != reserve - additional or actual['deferredValueBalance'] != parent['deferredValueBalance'] + deferred:
                    raise ValueError(f'H{h}: independently predicted money mismatch')
                (a.output / f'h{h}.json').write_text(enc(result))
                headers.append((candidate_time, bits))
                print(f'H{h} accepted bits={bits:08x} time={candidate_time} mineSeconds={time.monotonic()-start:.1f} reserve={actual["nsmValueBalance"]} deferred={actual["deferredValueBalance"]}', file=sys.stderr, flush=True)
            send(native, {'schemaVersion': 2, 'command': 'close'}, nq)
            if receive(native, nr).get('outcome') != 'closed':
                raise ValueError('native close failed')
        finally:
            probe.stdin.close(); native.stdin.close()
            probe.wait(); native.wait()


if __name__ == '__main__':
    main()
