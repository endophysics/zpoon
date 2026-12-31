#!/usr/bin/env python3
"""Measure checked historical replay at several cuts, retaining exact receipts.

The cuts are prefixes of the supplied original stream, not supplied snapshots.
The worker and providers are explicitly selected and hashed. `readback` never
launches a worker. Startup times include replay and full state serialization.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import resource
import statistics
import time

from bonsai_programs import LOCK, PROFILE, ROOT
from bonsai_session import Session
from nu8_reports import identical, report_file
from observations import sha256 as file_digest
import nu8_acceptance_projection as projection
from nu8_resource_campaign import claim_session, workers
from nu8_selection_observations import compact_work, historical_match
from nu8_selection_scenarios import header_hash, raw, word

HEIGHTS = (100, 300, 480, 599)
MAPS = ('utxos', 'prefix', 'sproutAnchors', 'sproutNullifiers', 'saplingAnchors',
        'saplingNullifiers', 'orchardAnchors', 'orchardNullifiers',
        'ironwoodAnchors', 'ironwoodNullifiers')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def identity(path):
    path = path.resolve(strict=True)
    return {'path': str(path), 'bytes': path.stat().st_size, 'sha256': file_digest(path)}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def original_chain(inputs):
    init_path = inputs / 'Prefix-complete/initialize.jsonl'
    advance_path = inputs / 'Prefix-complete/advance.jsonl'
    profile_path = ROOT / PROFILE
    profile = json.loads(profile_path.read_bytes())
    init = json.loads(init_path.read_bytes())
    need(init['profileSha256'] == sha(profile_path.read_bytes()) and
         init['consensus'] == profile['consensus'], 'profile/genesis association')
    genesis = bytes.fromhex(profile['consensus']['genesis']['rawHex'])
    hashes = [header_hash(genesis)]
    blocks = [[0, {'height': 0, 'blockHash': hashes[0], 'rawSha256': sha(genesis)}]]
    need((init['block']['hash'], init['block']['rawSha256'], init['block']['nBits']) ==
         (hashes[0], sha(genesis), word(genesis, 104)), 'genesis identity')
    work = compact_work(word(genesis, 104))
    works = {0: work}
    lines = advance_path.read_bytes().splitlines(keepends=True)
    need(len(lines) == 599 and all(x.endswith(b'\n') for x in lines), 'original stream extent')
    for h, line in enumerate(lines, 1):
        row = json.loads(line)
        need(row['op'] == 'advance' and row['generation'] == h - 1 and len(row['blocks']) == 1,
             f'original command H{h}')
        block = raw(row['blocks'][0])
        need(block[4:36][::-1].hex() == hashes[-1], f'original ancestry H{h}')
        hashes.append(header_hash(block))
        blocks.append([h, {'height': h, 'blockHash': hashes[-1], 'rawSha256': sha(block)}])
        work += compact_work(word(block, 104))
        works[h] = work
    return lines, blocks, works


def inspect(reply, height, blocks, works):
    need(reply['status'] == 'checked' and reply['height'] == height and reply['rank'] == 0 and
         reply['phase'] == 'historical' and reply['tip'] == blocks[height][1]['blockHash'],
         f'H{height} checked root')
    state = reply['state']
    old = state['historical']
    maps = old['maps']
    need(set(maps) == set(MAPS) and maps['prefix'] == blocks[:height + 1], f'H{height} prefix/maps')
    meta = old['snapshot'][0]['state']
    need(meta['height'] == height and meta['tip'] == reply['tip'] and
         int(meta['chainWork']) == works[height] and reply['work'] == str(works[height]),
         f'H{height} original work and state identity')
    need(projection._mapping(maps['utxos']) ==
         projection._mapping(projection._legacy_map(state['entries'])), f'H{height} typed UTXO projection')
    need(state['nu8Activation'] == 600 and state['fdldf'] == 0, f'H{height} deployment')
    for key in MAPS:
        keys = [json.dumps(row[0], sort_keys=True, separators=(',', ':')) for row in maps[key]]
        need(len(set(keys)) == len(keys), f'H{height} duplicate {key}')
    return {k: len(maps[k]) for k in MAPS}


def readback(out, inputs):
    manifest = json.loads((out / 'manifest.json').read_bytes())
    need(manifest['heights'] == list(HEIGHTS) and type(manifest['repetitions']) is int
         and manifest['repetitions'] >= 2 and len(manifest['samples']) == len(HEIGHTS)*2*manifest['repetitions'],
         'expected cut roster')
    lines, blocks, works = original_chain(inputs)
    for name in ('initialize.jsonl', 'advance.jsonl', 'h599.json'):
        path = inputs / 'Prefix-complete' / name
        need(identity(path)['sha256'] == manifest['inputs'][name]['sha256'], 'input drift: ' + name)
    need(identity(ROOT / PROFILE)['sha256'] == manifest['profile']['sha256'], 'profile drift')
    need(manifest['backend'] in ('native', 'local') and manifest['lock']['sha256'] == identity(LOCK)['sha256'],
         'backend/lock identity')
    sessions = set()
    result = {}
    for height in HEIGHTS:
        cut = out / f'h{height}.jsonl'
        need(cut.read_bytes() == b''.join(lines[:height]), f'H{height} cut source')
        records = [x for x in manifest['samples'] if x['height'] == height]
        expected = {(mode, rep) for mode in ('plain', 'probed') for rep in range(manifest['repetitions'])}
        need({(x['mode'], x['repetition']) for x in records} == expected and len(records) == len(expected),
             f'H{height} sample inventory')
        state, counts, times = None, None, {'plain': [], 'probed': []}
        high_water = []
        for rec in records:
            need(rec['directory'] == f"h{height}-{rec['repetition']}-{rec['mode']}", 'sample identity')
            folder = out / rec['directory']
            expected_files = {'response.jsonl', 'diagnostics.log'}
            if rec['mode'] == 'probed':
                expected_files.add('counters.jsonl')
            need(set(rec['files']) == expected_files, 'sample file inventory')
            for filename, hash_value in rec['files'].items():
                need(file_digest(folder / filename) == hash_value, f'H{height} {filename} digest')
            report, = report_file(folder / 'response.jsonl')
            need(type(rec['exit']) is int and rec['exit'] == 0 and
                 type(rec['wallNs']) is int and rec['wallNs'] >= 0 and
                 type(rec['childCpuSeconds']) in (int, float) and math.isfinite(rec['childCpuSeconds']) and
                 rec['childCpuSeconds'] >= 0, f'H{height} complete sample')
            reply = report.body
            if report.high_water is not None:
                need(report.high_water == rec['highWater'], f'H{height} producer high-water record')
                high_water.append(report.high_water)
            owner = reply['owner']
            need(type(owner) is list and len(owner) == 3 and owner[1:] == [height, 0], 'growth startup owner')
            claim_session(sessions, owner[0])
            sizes = inspect(reply, height, blocks, works)
            if counts is None:
                counts = sizes
            need(counts == sizes, f'H{height} counts mismatch')
            if state is None:
                state = reply['state']
            else:
                need(identical(reply['state'], state), f'H{height} probed/plain state mismatch')
            times[rec['mode']].append(rec['wallNs'])
        if height == 599:
            recorded = json.loads((inputs / 'Prefix-complete/h599.json').read_bytes())['state']
            profile = json.loads((ROOT / PROFILE).read_bytes())
            profile['consensus']['activations']['nu8'] = 600
            recorded['profile']['consensus'] = profile['consensus']
            for item in (recorded['profile'], recorded['snapshot'][0]['state'], recorded['modern']):
                item['profileSha256'] = json.loads((inputs / 'Prefix-complete/initialize.jsonl').read_bytes())['profileSha256']
            historical_match(state, recorded, 'H599 retained independent receipt')
        result[str(height)] = {'counts': counts, 'wallNs': times,
            'medianWallNs': {k: statistics.median(v) for k, v in times.items()},
            **({'highWater': high_water} if high_water else {})}
    summary = {'scope': 'accepted replay ancestry; startup includes replay and serialized observation',
               'samples': result}
    stored = out / 'summary.json'
    if stored.exists():
        need(json.loads(stored.read_bytes()) == summary, 'stored summary mismatch')
    return summary


def run(args):
    out, inputs = args.output.resolve(), args.inputs.resolve(strict=True)
    out.mkdir(parents=True, exist_ok=False)
    lines, blocks, works = original_chain(inputs)
    providers = workers(args.providers.resolve(strict=True), args.release_shielded)
    binaries = {'plain': identity(args.plain), 'probed': identity(args.probed)}
    manifest = {'heights': list(HEIGHTS), 'repetitions': args.repetitions,
        'profile': identity(ROOT / PROFILE), 'lock': identity(LOCK), 'workers': binaries,
        'providers': providers, 'inputs': {n: identity(inputs / 'Prefix-complete' / n)
            for n in ('initialize.jsonl', 'advance.jsonl', 'h599.json')},
        'backend': args.mode, 'samples': []}
    need('ZPOON_NU8_COST_FILE' not in os.environ, 'inherited probe output')
    for height in HEIGHTS:
        cut = out / f'h{height}.jsonl'
        cut.write_bytes(b''.join(lines[:height]))
        for rep in range(args.repetitions):
            for mode in ('plain', 'probed'):
                folder = out / f'h{height}-{rep}-{mode}'
                folder.mkdir()
                cmd = [binaries[mode]['path']]
                if args.mode == 'local':
                    cmd.append('--local-bonsai')
                cmd += ['--legacy-h600', str(ROOT / PROFILE), str(inputs / 'Prefix-complete/initialize.jsonl'),
                        str(cut), *(providers[k]['path'] for k in ('sha', 'blake', 'native', 'pq')),
                        providers['pq']['sha256'], manifest['lock']['sha256'], providers['shielded']['path'], str(height)]
                if mode == 'probed':
                    os.environ['ZPOON_NU8_COST_FILE'] = str(folder / 'counters.jsonl')
                try:
                    before = resource.getrusage(resource.RUSAGE_CHILDREN)
                    start = time.monotonic_ns()
                    with Session(cmd, timeout=1800, step_timeout=600, stdout_path=folder / 'response.jsonl',
                                 stderr_path=folder / 'diagnostics.log') as session:
                        reply = session.receive()
                        elapsed = time.monotonic_ns() - start
                        inspect(reply, height, blocks, works)
                        session.finish()
                    after = resource.getrusage(resource.RUSAGE_CHILDREN)
                finally:
                    if mode == 'probed':
                        del os.environ['ZPOON_NU8_COST_FILE']
                rec = {'height': height, 'repetition': rep, 'mode': mode, 'directory': folder.name,
                    'command': cmd, 'exit': 0, 'wallNs': elapsed,
                    'childCpuSeconds': after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime,
                    'files': {p.name: file_digest(p) for p in sorted(folder.iterdir())},
                    **({'highWater': session.high_water, 'transport': session.observation}
                       if session.high_water is not None else {})}
                manifest['samples'].append(rec)
                (out / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
                print(height, rep, mode, elapsed / 1e9, flush=True)
    summary = readback(out, inputs)
    (out / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest='operation', required=True)
    r = sub.add_parser('run')
    for flag in ('inputs', 'providers', 'output', 'plain', 'probed'):
        r.add_argument('--' + flag, type=Path, required=True)
    r.add_argument('--mode', choices=('local', 'native'), default='local')
    r.add_argument('--repetitions', type=int, default=3, choices=range(2, 11))
    r.add_argument('--release-shielded', action='store_true')
    v = sub.add_parser('readback')
    v.add_argument('--inputs', type=Path, required=True)
    v.add_argument('--output', type=Path, required=True)
    args = p.parse_args()
    if args.operation == 'run':
        run(args)
    else:
        print(json.dumps(readback(args.output, args.inputs), indent=2))


if __name__ == '__main__':
    main()
