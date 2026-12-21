"""Prepare the exclusive-successor deployment, never an edited snapshot.

The native parser has no nu8Stop field. Its execution uses the original
historical profile, not the new deployment. Original pre-NU5 observations and
re-executed H108–599 observations are consumed only via an explicit identity
mapping: no change except scheduling H600 and the H601 stop. The worker must
independently rederive every mapped job at replay. This extra capability
control does not establish a native execution under the new profile.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from nu8_selection_scenarios import data, LEGACY, raw, require, wire


def mapping(folder):
    p = data(folder / 'profile.json')
    p['consensus']['activations']['nu8'] = 600
    p['consensus']['nu8Stop'] = 601
    deployment = sha256(wire(p)).hexdigest()
    init = data(folder / 'initialize.jsonl')
    original = init['profileSha256']
    require(init['receipt']['job']['profileSha256'] == original, 'genesis job authority')
    init.update(consensus=p['consensus'], profileSha256=deployment)
    init['receipt']['job']['profileSha256'] = deployment
    return p, init, original


def stream(folder, exchange):
    p, init, original = mapping(folder)
    deployment = init['profileSha256']
    require(exchange({'schemaVersion': 2, 'command': 'hello'})['profileSha256'] == original, 'historical native profile')
    with (folder / 'advance.jsonl').open('rb') as previous:
        for h, row in enumerate(previous, 1):
            record = json.loads(row)
            [frame] = record['blocks']
            receipts = frame['finalize']['receipts']
            require(record['generation'] == h-1 and receipts, 'prior job order')
            for receipt in receipts:
                job = receipt['job']
                require(job['profileSha256'] == original and job['height'] == h and
                        job['rawSha256'] == sha256(raw(frame)).hexdigest(), 'prior job scope')
            if h >= p['consensus']['activations']['nu5']:
                project = exchange({'schemaVersion': 2, 'command': 'project', 'rawBlock': raw(frame).hex()})
                require(project['outcome'] == 'ok' and project['block']['rawSha256'] == sha256(raw(frame)).hexdigest(),
                        'stop historical projection')
                jobs = [r['job'] for r in receipts]
                answer = exchange({'schemaVersion': 2, 'command': 'execute', 'jobs': jobs})
                require(answer['outcome'] == 'ok' and answer['receipts'] == receipts, f'fresh stop receipt H{h}')
            # Map only immutable results of the above historical projection.
            # The original replies in the duplex log keep their original owners.
            for receipt in receipts:
                receipt['job']['profileSha256'] = deployment
            yield wire(record)
    require(h == 599 and exchange({'schemaVersion': 2, 'command': 'close'})['outcome'] == 'closed', 'stop extent')


def verify(folder):
    p, init, _ = mapping(folder)
    require((folder / 'bounded.json').read_bytes() == wire(p) and
            (folder / 'bounded-init.jsonl').read_bytes() == wire(init), 'bounded deployment')
    with (folder / 'bounded-requests.jsonl').open('rb') as q, (folder / 'bounded-replies.jsonl').open('rb') as r, \
            (folder / 'bounded-advance.jsonl').open('rb') as actual:
        def exchange(request):
            require(q.readline() == wire(request), 'stop request association')
            return json.loads(r.readline())
        for line in stream(folder, exchange):
            require(actual.readline() == line, 'stop actual record')
        require(not q.read() and not r.read() and not actual.read(), 'extra stop observations')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--evidence', type=Path, required=True)
    p.add_argument('--native', type=Path, required=True)
    p.add_argument('--index', type=Path, required=True)
    args = p.parse_args()
    folder = args.evidence / 'originals' / LEGACY
    profile, init, _ = mapping(folder)
    (folder / 'bounded.json').write_bytes(wire(profile))
    (folder / 'bounded-init.jsonl').write_bytes(wire(init))
    with (folder / 'bounded-requests.jsonl').open('xb') as q, (folder / 'bounded-replies.jsonl').open('xb') as r, \
            (folder / 'bounded-advance.jsonl').open('xb') as out, (folder / 'bounded-native.stderr').open('xb') as errors:
        cmd = [args.native, '--primitives', '--profile', folder / 'profile.json', '--prefix-index', args.index]
        native = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=errors)
        def exchange(request):
            line = wire(request)
            q.write(line)
            native.stdin.write(line)
            native.stdin.flush()
            reply = native.stdout.readline()
            r.write(reply)
            return json.loads(reply)
        try:
            for line in stream(folder, exchange):
                out.write(line)
            native.stdin.close()
            require(not native.stdout.read() and native.wait() == 0, 'native stop run')
        finally:
            if native.poll() is None:
                native.kill()
                native.wait()
    verify(folder)
    print('bounded: historical projection only; H0–107 retained, H108–599 re-executed; checked job mapping')


if __name__ == '__main__':
    main()
