#!/usr/bin/env python3
"""Replay the authenticated configured NU7 prefix and issue native tail receipts.

The first 483 frames are the sealed Script VM observations, with the existing
independently reconstructed Sapling recovery supplement. Later frames are
prepared by BranchProbe and executed by the historical native provider.
Outputs are evidence, not an assertion that the provider is a proof oracle.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from sapling_recovery_transport import load_pinned_script_frames, SCRIPT_AUTHORITY

ROOT = Path(__file__).resolve().parents[1]
PROFILE = 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e'
INDEX = 'f4acad296ec1812158b6421c61854ced08553f3568d0b8ccef3e7d9ecc8cac2b'


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--authority', required=True, type=Path)
    p.add_argument('--corpus', required=True, type=Path)
    p.add_argument('--probe', required=True, type=Path)
    p.add_argument('--sha', required=True, type=Path)
    p.add_argument('--blake', required=True, type=Path)
    p.add_argument('--native', required=True, type=Path)
    p.add_argument('--profile', required=True, type=Path)
    p.add_argument('--output', required=True, type=Path)
    args = p.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    manifest = json.loads((args.corpus / 'manifest.json').read_bytes())
    index = (args.corpus / 'prefix.index.jsonl').read_bytes()
    require(digest(index) == INDEX == manifest['indexSha256'] and manifest['profileSha256'] == PROFILE,
            'foreign corpus')
    require(digest(args.profile.read_bytes()) == PROFILE, 'foreign native profile')
    descriptor = (args.authority / 'script-vm-capsule.json').read_bytes()
    require(digest(descriptor) == SCRIPT_AUTHORITY, 'foreign authority')
    roles = json.loads(descriptor)['roles']
    init_bytes = (args.authority / 'initialize.jsonl').read_bytes()
    require(roles['output/history/initialize.jsonl'] == {'bytes': len(init_bytes), 'sha256': digest(init_bytes)},
            'changed genesis')
    init = json.loads(init_bytes)
    require(init['profileSha256'] == PROFILE, 'wrong genesis deployment')
    rows = [json.loads(line) for line in index.splitlines()]
    require(len(rows) >= 600 and all(row['height'] == h for h, row in enumerate(rows)), 'bad corpus index')
    frames = {}
    for frame in load_pinned_script_frames(args.authority):
        name = frame['request']['id']
        if name.startswith('original-') and name[9:].isdigit():
            h = int(name[9:])
            require(h not in frames, 'duplicate historical frame')
            frames[h] = frame
    require(set(frames) == set(range(1, 484)), 'incomplete authenticated frames')
    init_path = args.output / 'initialize.jsonl'
    init_path.write_bytes(init_bytes)
    probe_err = (args.output / 'probe.stderr').open('wb')
    native_err = (args.output / 'native.stderr').open('wb')
    probe = subprocess.Popen([str(args.probe), str(args.sha), str(args.blake), str(args.native),
                              str(init_path), 'local'], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                             stderr=probe_err, text=True, bufsize=1)
    native = subprocess.Popen([str(args.native), '--primitives', '--profile', str(args.profile),
                               '--prefix-index', str(args.corpus / 'prefix.index.jsonl')],
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=native_err,
                              text=True, bufsize=1)
    with (args.output / 'probe.requests.jsonl').open('w') as requests, \
         (args.output / 'probe.responses.jsonl').open('w') as responses, \
         (args.output / 'native.requests.jsonl').open('w') as nrequests, \
         (args.output / 'native.responses.jsonl').open('w') as nresponses, \
         (args.output / 'advance.jsonl').open('w') as advances:
        def receive(proc, log):
            line = proc.stdout.readline()
            require(bool(line), 'provider closed stdout')
            log.write(line); log.flush()
            return json.loads(line)
        def send(proc, value, log):
            line = encoded(value)
            log.write(line); log.flush()
            proc.stdin.write(line); proc.stdin.flush()
        try:
            first = receive(probe, responses)
            require(first['status'] == 'initialized', 'genesis refused')
            send(native, {'schemaVersion': 2, 'command': 'hello'}, nrequests)
            hello = receive(native, nresponses)
            require(hello.get('outcome') == 'ok' and hello.get('profileSha256') == PROFILE,
                    'native provider identity mismatch')
            for h in range(1, 600):
                row = rows[h]
                raw = (args.corpus / row['path']).read_bytes()
                require(digest(raw) == row['rawSha256'], f'H{h}: corpus bytes changed')
                if h <= 483:
                    frame = frames[h]
                    require(bytes.fromhex(frame['request']['sourceHex']) == raw, f'H{h}: authority mismatch')
                else:
                    frame = {'request': {'id': f'prefix-{h}', 'job': h, 'start': 0, 'limit': len(raw),
                                         'parentHistoryRoot': None, 'sourceHex': raw.hex()},
                             'receivedAt': manifest['receivedAt'],
                             'finalize': {'schemaVersion': 2, 'command': 'finalize', 'receipts': []}}
                    prepare = {'op': 'prepare', 'generation': h - 1, 'blocks': [frame], 'observe': False}
                    send(probe, prepare, requests)
                    prepared = receive(probe, responses)
                    require(prepared.get('status') == 'ok' and prepared.get('pending') == h - 1,
                            f'H{h}: preparation refused: {prepared}')
                    send(native, {'schemaVersion': 2, 'command': 'project', 'rawBlock': raw.hex()}, nrequests)
                    projected = receive(native, nresponses)
                    require(projected.get('outcome') == 'ok' and projected['block']['rawSha256'] == row['rawSha256']
                            and projected['block']['hash'] == row['blockHash'], f'H{h}: native projection mismatch')
                    jobs = prepared['jobs']
                    send(native, {'schemaVersion': 2, 'command': 'execute', 'jobs': jobs}, nrequests)
                    executed = receive(native, nresponses)
                    require(executed.get('outcome') == 'ok' and
                            [r['job'] for r in executed['receipts']] == jobs, f'H{h}: native receipt mismatch')
                    frame['finalize']['receipts'] = executed['receipts']
                advance = {'op': 'advance', 'generation': h - 1, 'blocks': [frame], 'observe': h == 599}
                advances.write(encoded(advance)); advances.flush()
                send(probe, advance, requests)
                result = receive(probe, responses)
                require(result.get('status') == 'ok' and result.get('height') == h and
                        result.get('tip') == row['blockHash'], f'H{h}: refused: {result}')
                if h == 599:
                    (args.output / 'h599.json').write_text(encoded(result))
                print(f'H{h} accepted', file=sys.stderr, flush=True)
            send(native, {'schemaVersion': 2, 'command': 'close'}, nrequests)
            require(receive(native, nresponses).get('outcome') == 'closed', 'native close failed')
        finally:
            probe.stdin.close(); native.stdin.close()
            probe.wait(); native.wait()
            probe_err.close(); native_err.close()


if __name__ == '__main__':
    main()
