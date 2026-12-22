#!/usr/bin/env python3
"""Exercise maintained deployment projection with independent boundary cases."""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import subprocess


def encoded(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n').encode()


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def matrix(profile):
    a = profile['consensus']['activations']['nu8']
    if a <= 113 or a >= 499_999_998 or profile['consensus'].get('nu8Stop') is not None:
        raise ValueError('baseline must be a supported full-window deployment without stop')
    variants = []
    def add(name, p, height, status, reason, activation, stop):
        variants.append((name, p, height, {'status': status, 'reason': reason,
                                          'activation': activation, 'stop': stop}))
    add('predecessor', profile, a-1, 'historical', '', a, None)
    add('activation', profile, a, 'modern', '', a, None)
    for group, field in [('exceptions', 'mtpFutureFirstHeight'),
                         ('pow', 'minDifficultyAfterParentHeight')]:
        for label, value in [('absent', None), ('active', a-1), ('inactive', a+1),
                             ('u32-max', 2**32-1), ('u32-overflow', 2**32)]:
            variant = copy.deepcopy(profile)
            variant['consensus'][group][field] = value
            name = f'{field}-{label}'
            if value == 2**32:
                variants.append((name, variant, a, {'status': 'malformed', 'reason': 'profile'}))
            else:
                add(name, variant, a, 'modern', '', a, None)
    for label, height, value in [('absent', None, None), ('active', a-1, 0),
                                 ('inactive', a+1, 0), ('u32-max-i64-min', 2**32-1, -(2**63)),
                                 ('i64-max', 0, 2**63-1), ('height-overflow', 2**32, 0),
                                 ('value-underflow', 0, -(2**63)-1), ('value-overflow', 0, 2**63)]:
        variant = copy.deepcopy(profile)
        variant['consensus']['exceptions']['sproutBalanceCheckpoint'] = (
            None if height is None else {'height': height, 'value': value, 'blockHash': '00' * 32})
        name = f'checkpoint-{label}'
        if height == 2**32 or (value is not None and not -(2**63) <= value < 2**63):
            variants.append((name, variant, a, {'status': 'malformed', 'reason': 'profile'}))
        else:
            add(name, variant, a, 'modern', '', a, None)
    for label, raw in [('odd-hex', 'abc'), ('nonhex', '0x'), ('uppercase', 'FF')]:
        variant = copy.deepcopy(profile)
        variant['consensus']['genesis']['rawHex'] = raw
        variants.append((label, variant, a, {'status': 'malformed', 'reason': 'profile'}))
    rebound = copy.deepcopy(profile)
    rebound['profileId'] += '-independent-binding'
    add('equivalent-consensus', rebound, a, 'modern', '', a, None)
    add('former-ceiling', profile, max(a, 641), 'modern', '', a, None)
    limited = copy.deepcopy(profile)
    limited['consensus']['nu8Stop'] = a+1
    add('before-stop', limited, a, 'modern', '', a, a+1)
    add('at-stop', limited, a+1, 'unsupported', 'successor', a, a+1)
    bad = copy.deepcopy(profile)
    bad['consensus']['nu8Stop'] = a
    add('empty-interval', bad, a, 'malformed', 'parameters', a, a)
    bad = copy.deepcopy(profile)
    bad['consensus']['subsidy']['postBlossomHalvingInterval'] = 0
    add('zero-halving-interval', bad, a, 'malformed', 'parameters', a, None)
    bad = copy.deepcopy(profile)
    bad['consensus']['pow']['powLimit'] = '00' * 32
    add('zero-target', bad, a, 'malformed', 'parameters', a, None)
    bad = copy.deepcopy(profile)
    bad['consensus']['nu7']['nsmReissuanceHeight'] = bad['consensus']['activations']['nu7'] - 1
    add('early-reissue', bad, a, 'malformed', 'parameters', a, None)
    bad = copy.deepcopy(profile)
    bad['consensus']['pow']['equihashN'] = 96
    bad['consensus']['pow']['equihashK'] = 5
    add('equihash', bad, a, 'unsupported', 'equihash parameters', a, None)
    bad = copy.deepcopy(profile)
    bad['consensus']['activations']['nu7'] = a
    add('ordering', bad, a, 'malformed', 'parameters', a, None)
    missing = copy.deepcopy(profile)
    missing['consensus']['activations'].pop('nu8')
    add('unscheduled', missing, a, 'unsupported', 'unscheduled', None, None)
    add('height', profile, 500_000_000, 'unsupported', 'height', a, None)
    short = copy.deepcopy(profile)
    short['consensus']['activations'].update(canopy=10, nu5=12, nu6=14, nu6_1=16,
                                             nu6_2=18, nu6_3=20, nu7=21, nu8=112)
    short['consensus']['orchardRestrictionStart'] = 17
    short['consensus']['nu7']['nsmReissuanceHeight'] = 112
    short['consensus']['subsidy']['fundingStreams'] = []
    add('historical-window', short, 112, 'unsupported', 'historical window', 112, None)
    return variants


def run(a):
    profile_data = a.profile.read_bytes()
    profile = json.loads(profile_data)
    rows = []
    a.output.mkdir(parents=True, exist_ok=False)
    for name, variant, height, expected in matrix(profile):
        path = a.output / (name + '.json')
        path.write_bytes(encoded(variant))
        proc = subprocess.run([str(a.worker), '--deployment', str(path), str(height)],
                              cwd=a.cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if proc.returncode != 0:
            raise RuntimeError(f'{name}: process failed: {proc.stderr.decode(errors="replace")}')
        actual = json.loads(proc.stdout)
        if actual != expected:
            raise ValueError(f'{name}: expected {expected}, observed {actual}')
        rows.append({'name': name, 'height': height, 'profileSha256': sha(path.read_bytes()),
                     'response': actual, 'stderr': proc.stderr.decode(errors='replace')})
    (a.output / 'transcript.json').write_bytes(encoded({'profileSha256': sha(profile_data),
        'workerSha256': sha(a.worker.read_bytes()), 'rows': rows}))


def verify(a):
    profile_data = a.profile.read_bytes()
    result = json.loads((a.output / 'transcript.json').read_bytes())
    if result['profileSha256'] != sha(profile_data):
        raise ValueError('profile changed')
    variants = matrix(json.loads(profile_data))
    if len(variants) != len(result['rows']):
        raise ValueError('missing capability observations')
    for (name, variant, height, expected), row in zip(variants, result['rows']):
        raw = (a.output / (name + '.json')).read_bytes()
        if (row['name'], row['height'], row['profileSha256'], row['response']) != (name, height, sha(raw), expected):
            raise ValueError('capability transcript mismatch: ' + name)
        if json.loads(raw) != variant:
            raise ValueError('capability variant changed: ' + name)
    print('Capability transcript checks passed; verifier did not execute worker.')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode', choices=('run', 'verify'))
    p.add_argument('--profile', required=True, type=Path)
    p.add_argument('--output', required=True, type=Path)
    p.add_argument('--worker', type=Path)
    p.add_argument('--cwd', type=Path, default=Path(__file__).resolve().parents[1])
    a = p.parse_args()
    if a.mode == 'run':
        if a.worker is None:
            p.error('run requires --worker')
        run(a)
    else:
        verify(a)


if __name__ == '__main__':
    main()
