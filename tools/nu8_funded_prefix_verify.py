#!/usr/bin/env python3
"""Reprocess fresh historical receipt jobs and cold-replay a funded prefix."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess


def enc(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':')) + '\n'


def check_saved(root, profile):
    """Check receipt applicability and continuity, not native truth or ancestry from a snapshot."""
    folder = root / 'LivePrefix'
    old = root / 'Prefix-complete'
    original = json.loads((old / 'initialize.jsonl').read_bytes())
    init = json.loads((folder / 'initialize.jsonl').read_bytes())
    deployment = hashlib.sha256(profile.read_bytes()).hexdigest()
    if (init['profileSha256'] != deployment or init['consensus'] != json.loads(profile.read_bytes())['consensus']
            or init['block'] != original['block']):
        raise ValueError('funded genesis deployment')
    report = json.loads((folder / 'report.json').read_bytes())
    for item in ('initialize', 'advance', 'applicability', 'h505', 'h599'):
        ref = report['outputs'][item]
        if hashlib.sha256((folder / ref['file']).read_bytes()).hexdigest() != ref['sha256']:
            raise ValueError('funded prefix observation: ' + item)
    rows = [json.loads(line) for line in (folder / 'applicability.jsonl').read_bytes().splitlines()]
    if len(rows) != 108:
        raise ValueError('pre-NU5 applicability inventory')

    def check_reuse(h, prior, current):
        row = rows[h]
        jobs = [{**r['job'], 'profileSha256': deployment} for r in prior]
        if (row['height'] != h or row['newProfileSha256'] != deployment
                or row['oldProfileSha256'] != original['profileSha256']
                or any(r['job']['profileSha256'] != original['profileSha256'] for r in prior)
                or prior != (row['oldReceipts'] if h else [row['oldReceipt']])
                or jobs != (row['mappedJobs'] if h else [row['mappedJob']])
                or current != [{**r, 'job': j} for r, j in zip(prior, jobs, strict=True)]):
            raise ValueError(f'H{h}: observation differs beyond the named profile mapping')

    check_reuse(0, [original['receipt']], [init['receipt']])
    tip = init['block']['hash']
    fresh = 0
    with (old / 'advance.jsonl').open('rb') as prior, (folder / 'advance.jsonl').open('rb') as advances:
        for h, line in zip(range(1, 600), advances, strict=True):
            step = json.loads(line)
            frame, = step['blocks']
            req = frame['request']
            raw = bytes.fromhex(req['sourceHex'])
            block = hashlib.sha256(hashlib.sha256(raw[:1487]).digest()).digest()[::-1].hex()
            receipts = frame['finalize']['receipts']
            owner = {'height': h, 'parentHash': tip, 'blockHash': block, 'profileSha256': deployment,
                     'rawSha256': hashlib.sha256(raw).hexdigest()}
            if (step['op'] != 'advance' or step['generation'] != h - 1 or raw[4:36][::-1].hex() != tip
                    or not receipts or any(not owner.items() <= r['job'].items() for r in receipts)):
                raise ValueError(f'H{h}: original source or job owner')
            if h < 108:
                before, = json.loads(next(prior))['blocks']
                if req != before['request'] or frame['receivedAt'] != before['receivedAt']:
                    raise ValueError(f'H{h}: changed historical request')
                check_reuse(h, before['finalize']['receipts'], receipts)
            else:
                fresh += len(receipts)
            tip = block
            if h in (505, 599):
                snap = json.loads((folder / f'h{h}.json').read_bytes())['state']['snapshot'][0]['state']
                if snap['tip'] != tip or snap['height'] != h or snap['profileSha256'] != deployment:
                    raise ValueError(f'H{h}: historical cut')
    if json.loads((folder / 'reprocessed.json').read_bytes()) != {
            'profileSha256': deployment, 'reusedPreNu5Blocks': 107, 'freshBlocksReprocessed': 492,
            'freshReceiptsReprocessed': fresh, 'h599Sha256': report['outputs']['h599']['sha256']}:
        raise ValueError('funded historical reprocessing identity')


def main():
    p = argparse.ArgumentParser()
    for key in ('prefix', 'successors', 'corpus', 'profile', 'probe', 'native', 'sha', 'blake', 'output'):
        p.add_argument('--' + key, type=Path, required=True)
    a = p.parse_args()
    a.output.mkdir(parents=True, exist_ok=False)
    profile_hash = hashlib.sha256(a.profile.read_bytes()).hexdigest()
    requests = [json.loads(line) for path in (a.prefix / 'advance-through505.jsonl', a.successors / 'advance.jsonl')
                for line in path.read_text().splitlines()]
    if len(requests) != 599 or [x['generation'] for x in requests] != list(range(599)):
        raise ValueError('incomplete or misordered prefix')
    with (a.output / 'probe.stderr').open('w') as pe, (a.output / 'native.stderr').open('w') as ne, \
         (a.output / 'probe.requests.jsonl').open('w') as pq, (a.output / 'probe.responses.jsonl').open('w') as pr, \
         (a.output / 'native.requests.jsonl').open('w') as nq, (a.output / 'native.responses.jsonl').open('w') as nr, \
         (a.output / 'advance.jsonl').open('w') as advances:
        probe = subprocess.Popen([str(a.probe), str(a.sha), str(a.blake), str(a.native), str(a.prefix / 'initialize.jsonl'), 'local'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=pe, text=True, bufsize=1)
        native = subprocess.Popen([str(a.native), '--primitives', '--profile', str(a.profile), '--prefix-index', str(a.corpus / 'prefix.index.jsonl')], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=ne, text=True, bufsize=1)
        def receive(proc, log):
            line = proc.stdout.readline()
            if not line:
                raise RuntimeError('provider closed stdout')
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
            if receive(native, nr).get('profileSha256') != profile_hash:
                raise ValueError('native profile mismatch')
            count = 0
            for h, request in enumerate(requests, 1):
                frame = request['blocks'][0]
                if h >= 108:
                    send(native, {'schemaVersion': 2, 'command': 'project', 'rawBlock': frame['request']['sourceHex']}, nq)
                    projected = receive(native, nr)
                    if projected.get('outcome') != 'ok':
                        raise ValueError(f'H{h}: projection refused: {projected}')
                    receipts = frame['finalize']['receipts']
                    send(native, {'schemaVersion': 2, 'command': 'execute', 'jobs': [r['job'] for r in receipts]}, nq)
                    observed = receive(native, nr)
                    if observed.get('outcome') != 'ok' or observed.get('receipts') != receipts:
                        raise ValueError(f'H{h}: reprocessed receipts differ: {observed}')
                    count += len(receipts)
                advances.write(enc(request))
                send(probe, request, pq)
                result = receive(probe, pr)
                if result.get('status') != 'ok' or result.get('height') != h:
                    raise ValueError(f'H{h}: cold replay refused: {result}')
            expected = json.loads((a.successors / 'h599.json').read_bytes())
            if result != expected:
                raise ValueError('cold H599 state mismatch')
            (a.output / 'h599.json').write_text(enc(result))
            (a.output / 'report.json').write_text(enc({'profileSha256': profile_hash, 'reusedPreNu5Blocks': 107, 'freshBlocksReprocessed': 492, 'freshReceiptsReprocessed': count, 'h599Sha256': hashlib.sha256(enc(result).encode()).hexdigest()}))
            send(native, {'schemaVersion': 2, 'command': 'close'}, nq)
            if receive(native, nr).get('outcome') != 'closed':
                raise ValueError('native close failed')
        finally:
            probe.stdin.close(); native.stdin.close()
            probe.wait(); native.wait()


if __name__ == '__main__':
    main()
