#!/usr/bin/env python3
"""Mine a funded historical fork and its NU8 activation, not an acceptance oracle.

The replay prefix and original blocks are inputs, never executed as code. The
historical suffix is checked by the supplied maintained probe and native worker;
the activation block still requires the separate NU8 checker.
"""
import argparse
import hashlib
import json
from pathlib import Path
import platform
import subprocess
import sys
import time

import nu8_acceptance_projection as projection
from nu8_funded_prefix_mine import decode, enc, retarget
import nu8_live_suffix as live
import nu8_suffix as suffix
import v7_reference as wire
import v7_transparent_cases as transparent


def sha(data):
    return hashlib.sha256(data).hexdigest()


def work(raw):
    bits = int.from_bytes(raw[104:108], 'little')
    target = decode(bits)
    if bits & 0x800000 or not 0 < target < 2**256:
        raise ValueError('invalid original compact target')
    return 2**256 // (target + 1)


def block(request):
    frames = request['blocks']
    if request['op'] != 'advance' or len(frames) != 1:
        raise ValueError('expected one original block per advance')
    return bytes.fromhex(frames[0]['request']['sourceHex'])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('prefix', 'corpus', 'profile', 'probe', 'native', 'sha', 'blake', 'miner', 'output'):
        p.add_argument('--' + key, type=Path, required=True)
    p.add_argument('--workers', type=int, default=2)
    p.add_argument('--cut', type=int, default=0, help='historical cut, or 0 to choose the latest predicted useful cut')
    p.add_argument('--successors', type=Path, help='ongoing original historical successor directory when prefix stops at H505')
    p.add_argument('--plan-only', action='store_true', help='print source-based scheduling forecast; do not mine or claim acceptance')
    p.add_argument('--original-modern', type=Path, help='directory containing live-h600.raw and live-h601.raw')
    a = p.parse_args()
    profile_data = a.profile.read_bytes()
    profile = json.loads(profile_data)
    init_data = (a.prefix / 'initialize.jsonl').read_bytes()
    init = json.loads(init_data)
    if init['profileSha256'] != sha(profile_data) or init['consensus'] != profile['consensus']:
        raise ValueError('prefix and profile differ')
    if sha(profile_data) != sha(projection.LIVE_PROFILE.read_bytes()):
        raise ValueError('not the funded history profile')
    if a.successors:
        lines = (a.prefix / 'advance-through505.jsonl').read_bytes().splitlines()
        if len(lines) != 505:
            raise ValueError('expected original H1 through H505')
        successor_lines = (a.successors / 'advance.jsonl').read_bytes().splitlines()
        if a.cut:
            successor_lines = successor_lines[:max(0, a.cut - 505)]
        lines += successor_lines
    else:
        lines = (a.prefix / 'advance.jsonl').read_bytes().splitlines()
        if len(lines) != 599:
            raise ValueError('expected H1 through H599')
    advances = [json.loads(line) for line in lines]
    originals = [None] + [block(row) for row in advances]
    tip = init['block']['hash']
    for h, (request, raw) in enumerate(zip(advances, originals[1:], strict=True), 1):
        if len(raw) < 1487 or request['generation'] != h - 1 or raw[4:36][::-1].hex() != tip:
            raise ValueError(f'broken original chain at H{h}')
        tip = hashlib.sha256(hashlib.sha256(raw[:1487]).digest()).digest()[::-1].hex()
    observed_path = (a.successors / f'h{len(advances)}.json' if a.successors and len(advances) > 505
                     else a.prefix / f'h{len(advances)}.json')
    original_state = json.loads(observed_path.read_bytes())['state']['snapshot'][0]['state']
    if original_state['height'] != len(advances) or original_state['tip'] != tip or original_state['profileSha256'] != sha(profile_data):
        raise ValueError('original observation does not match the source chain')
    limit = int(profile['consensus']['pow']['powLimit'], 16)
    def header(raw):
        return (int.from_bytes(raw[100:104], 'little'), int.from_bytes(raw[104:108], 'little'))
    forecast = [None] + [header(raw) for raw in originals[1:]]
    while len(forecast) <= 601:
        height = len(forecast)
        spacing = 300 if height <= 599 else 75
        forecast.append((forecast[-1][0] + spacing, retarget(forecast[-113:], limit)))
    def predict(cut):
        window = forecast[cut-112:cut+1]
        alt = 0
        for _ in range(cut+1, 601):
            timestamp, bits = window[-1][0] + 1, retarget(window, limit)
            window.append((timestamp, bits))
            alt += 2**256 // (decode(bits) + 1)
        original = sum(2**256 // (decode(forecast[h][1]) + 1) for h in range(cut+1, 602))
        return alt, original
    if a.cut:
        cut = a.cut
    else:
        cut = next((h for h in range(598, 504, -1) if predict(h)[0] > predict(h)[1]), None)
        if cut is None:
            raise ValueError('no useful fork cut in H505..598 with this timestamp trajectory')
    if not 505 <= cut < 599:
        raise ValueError('cut must be in H505..598')
    if a.plan_only:
        print(json.dumps({'scope': 'forecast-not-acceptance-or-comparison', 'cut': cut,
                          'observedHeight': len(advances), 'forecastAlternativeWork': str(predict(cut)[0]),
                          'forecastOriginalThrough601Work': str(predict(cut)[1])}, sort_keys=True))
        return
    if cut > len(advances):
        raise ValueError(f'predicted cut H{cut} not yet available; have H{len(advances)}')
    a.output.mkdir(parents=True, exist_ok=False)
    out = a.output
    profile_hash = sha(profile_data)
    recipient = bytes.fromhex(profile['consensus']['subsidy']['fundingStreams'][5]['recipients'][-1]['scriptPubKey'])
    with (out / 'probe.stderr').open('w') as pe, (out / 'native.stderr').open('w') as ne, \
         (out / 'probe.requests.jsonl').open('w') as pq, (out / 'probe.responses.jsonl').open('w') as pr, \
         (out / 'native.requests.jsonl').open('w') as nq, (out / 'native.responses.jsonl').open('w') as nr, \
         (out / 'advance.jsonl').open('w') as saved:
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
            if receive(native, nr).get('profileSha256') != profile_hash:
                raise ValueError('native profile mismatch')
            for h, request in enumerate(advances[:cut], 1):
                send(probe, request, pq)
                result = receive(probe, pr)
                if result.get('status') != 'ok' or result.get('height') != h:
                    raise ValueError(f'original H{h} replay refused: {result}')
            (out / f'h{cut}-common.json').write_text(enc(result))
            window = [header(raw) for raw in originals[cut-112:cut+1]]
            state = result['state']['snapshot'][0]['state']
            if state['height'] != cut or state['tip'] != hashlib.sha256(hashlib.sha256(originals[cut][:1487]).digest()).digest()[::-1].hex():
                raise ValueError('replayed cut is not the original occurrence')
            template = originals[cut][:140]
            records = []
            for h in range(cut+1, 600):
                parent = result['state']['snapshot'][0]['state']
                reserve = parent['nsmValueBalance']
                scheduled = (1_250_000_000 // 2 // 3) // 2
                additional = (reserve * (6_931_680_000 // 864) + 9_999_999_999) // 10_000_000_000
                subsidy = scheduled + additional
                funding, deferred = subsidy * 8 // 100, subsidy * 12 // 100
                branch = parent['history']['branchId']
                tx = suffix.old_coinbase(6, branch, h, [transparent.legacy(subsidy - funding - deferred, b'\x51'), transparent.legacy(funding, recipient)])
                timestamp, bits = window[-1][0] + 1, retarget(window, limit)
                header_bytes = bytearray(template)
                header_bytes[4:36] = bytes.fromhex(parent['tip'])[::-1]
                header_bytes[100:104] = timestamp.to_bytes(4, 'little')
                header_bytes[104:108] = bits.to_bytes(4, 'little')
                scope = {'profile': profile_hash, 'revision': wire.SOURCE, 'activation': '600', 'maxSubsidy': '1250000000', 'parentId': header_bytes[4:36].hex(), 'parent': str(h-1), 'height': str(h)}
                candidate, _ = suffix.block_candidate(bytes(header_bytes) + b'\xfd\x40\x05' + bytes(1344), [tx], parent['history']['root'], branch, scope)
                start = time.monotonic()
                mined = bytes.fromhex(subprocess.check_output([str(a.miner), candidate[:140].hex(), str(a.workers)], text=True).strip())
                if len(mined) != 1487 or mined[:108] != candidate[:108]:
                    raise ValueError('foreign mined header')
                raw = mined + candidate[1487:]
                (out / f'h{h}.raw').write_bytes(raw)
                frame = {'request': {'id': f'selection-fork-{h}', 'job': h, 'start': 0, 'limit': len(raw), 'parentHistoryRoot': None, 'sourceHex': raw.hex()}, 'receivedAt': timestamp + 600, 'finalize': {'schemaVersion': 2, 'command': 'finalize', 'receipts': []}}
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
                saved.write(enc(advance)); saved.flush()
                send(probe, advance, pq)
                result = receive(probe, pr)
                if result.get('status') != 'ok' or result.get('height') != h:
                    raise ValueError(f'H{h}: refused: {result}')
                actual = result['state']['snapshot'][0]['state']
                if actual['nsmValueBalance'] != reserve - additional or actual['deferredValueBalance'] != parent['deferredValueBalance'] + deferred:
                    raise ValueError(f'H{h}: independently predicted money mismatch')
                (out / f'h{h}.json').write_text(enc(result))
                window.append((timestamp, bits))
                records.append({'height': h, 'sha256': sha(raw), 'bits': bits, 'time': timestamp, 'work': str(work(raw))})
                print(f'H{h} accepted bits={bits:08x} mineSeconds={time.monotonic()-start:.1f}', file=sys.stderr, flush=True)
            parent = result['state']['snapshot'][0]['state']
            timestamp, bits = window[-1][0] + 1, retarget(window, limit)
            plan = live.rewards(600, parent['nsmValueBalance'])
            tx = live.coinbase(plan, 600)
            previous = bytes.fromhex(parent['tip'])[::-1]
            scope = {'profile': profile_hash, 'revision': wire.SOURCE, 'activation': '600', 'maxSubsidy': '1250000000', 'parentId': previous.hex(), 'parent': '599', 'height': '600'}
            template = b'\x04\x00\x00\x00' + previous + bytes(64) + timestamp.to_bytes(4, 'little') + bits.to_bytes(4, 'little') + bytes(32) + b'\xfd\x40\x05' + bytes(1344)
            candidate, commitments = suffix.block_candidate(template, [tx], parent['history']['root'], live.BRANCH, scope)
            mined = bytes.fromhex(subprocess.check_output([str(a.miner), candidate[:140].hex(), str(a.workers)], text=True).strip())
            if len(mined) != 1487 or mined[:108] != candidate[:108]:
                raise ValueError('foreign activation header')
            raw = mined + candidate[1487:]
            (out / 'h600.raw').write_bytes(raw)
            records.append({'height': 600, 'sha256': sha(raw), 'bits': bits, 'time': timestamp, 'work': str(work(raw)), 'scope': 'mined-not-modern-validated', 'commitments': commitments})
            send(native, {'schemaVersion': 2, 'command': 'close'}, nq)
            if receive(native, nr).get('outcome') != 'closed':
                raise ValueError('native close failed')
            baseline = originals[cut+1:600]
            comparison = {'alternativeWork': str(sum(int(r['work']) for r in records)), 'availableOriginalHistoricalWork': str(sum(work(r) for r in baseline)), 'predictedAlternativeVsOriginalThrough601': list(map(str, predict(cut)))}
            if a.original_modern:
                if len(originals) != 600:
                    raise ValueError('full H599 original required for actual modern comparison')
                modern = [(a.original_modern / f'live-h{h}.raw').read_bytes() for h in (600, 601)]
                for i, raw in enumerate(modern):
                    parent_hash = hashlib.sha256(hashlib.sha256((originals[599] if i == 0 else modern[i-1])[:1487]).digest()).digest()
                    if raw[4:36] != parent_hash:
                        raise ValueError('foreign original modern chain')
                actual = sum(work(r) for r in baseline + modern)
                comparison.update(originalThrough601Work=str(actual), heavierShorter=sum(int(r['work']) for r in records) > actual,
                                  originalModernSha256=[sha(r) for r in modern])
            programs = {name: {'name': path.name, 'sha256': sha(path.read_bytes()), 'bytes': path.stat().st_size}
                        for name, path in (('probe', a.probe), ('native', a.native), ('sha', a.sha),
                                           ('blake', a.blake), ('miner', a.miner))}
            sources = {}
            for name in ('nu8_selection_mine.py', 'nu8_funded_prefix_mine.py', 'nu8_live_suffix.py', 'nu8_suffix.py'):
                path = Path(__file__).with_name(name)
                sources[name] = sha(path.read_bytes())
            metadata = {'scope': 'historical-suffix-checked-by-probe; activation-mined-not-yet-checked', 'profileSha256': profile_hash, 'cut': cut, 'prefixInitializeSha256': sha(init_data), 'prefixBlockSha256': [sha(raw) for raw in originals[1:cut+1]], 'originalObservedHeight': len(advances), 'originalObservationSha256': sha(observed_path.read_bytes()), 'corpusIndexSha256': sha((a.corpus / 'prefix.index.jsonl').read_bytes()), 'originalHistoricalSha256': [sha(r) for r in baseline], 'records': records, 'comparison': comparison, 'programs': programs, 'sourceSha256': sources, 'platform': platform.platform(), 'machine': platform.machine(), 'python': sys.version}
            (out / 'mining.json').write_text(json.dumps(metadata, sort_keys=True, indent=2) + '\n')
        finally:
            probe.stdin.close(); native.stdin.close()
            probe.wait(); native.wait()


if __name__ == '__main__':
    main()
