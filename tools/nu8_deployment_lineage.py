#!/usr/bin/env python3
"""Mine one original coinbase-only candidate on a replay-observed parent.

This produces candidate bytes, not an acceptance certificate. The parent must
subsequently be authenticated by replay under the exact deployment profile.
The header template must extend that parent and therefore supplies its genuine
contextual difficulty and timestamp; it is not itself used as evidence.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

import nu8_deployment_reference as reference
import nu8_acceptance_projection as projection
from nu8_funded_prefix_mine import retarget
import nu8_suffix as suffix
import v7_reference as wire
import v7_transparent_cases as transparent

BRANCH = 0x42e13092


def mine(profile_path, parent_path, template_path, miner, output, version, workers, timestamp=None, bits=None):
    profile_data = profile_path.read_bytes()
    profile = json.loads(profile_data)
    observed = json.loads(parent_path.read_bytes())
    parent = observed['state']['snapshot'][0]['state']
    digest = hashlib.sha256(profile_data).hexdigest()
    if parent['profileSha256'] != digest or parent['profileId'] != profile['profileId']:
        raise ValueError('parent profile identity differs; replay the exact profile')
    h = parent['height'] + 1
    activation = profile['consensus']['activations']['nu8']
    if h < activation:
        raise ValueError('parent is before activation cut')
    if template_path is not None:
        original = template_path.read_bytes()
        if len(original) < 1487 or original[4:36] != bytes.fromhex(parent['tip'])[::-1]:
            raise ValueError('template does not extend this exact parent')
    else:
        headers = projection._page_contents(observed['state']['snapshot'])['headers']
        if len(headers) < 113 or headers[-1]['hash'] != parent['tip']:
            raise ValueError('missing retained target window')
        window = [(row['time'], row['nBits']) for row in headers]
        timestamp_auto = window[-1][0] + 75
        bits = retarget(window, int(profile['consensus']['pow']['powLimit'], 16))
        original = (b'\x04\x00\x00\x00' + bytes.fromhex(parent['tip'])[::-1] + bytes(64) +
                    timestamp_auto.to_bytes(4, 'little') + bits.to_bytes(4, 'little') +
                    bytes(32) + b'\xfd\x40\x05' + bytes(1344))
    plan = reference.rewards(profile['consensus'], h, parent['nsmValueBalance'])
    outputs = [transparent.legacy(plan['claim'], b'\x51')]
    if version == 7:
        tx = suffix.v7_coinbase(BRANCH, h, plan['subsidy'], plan['deposits'], outputs)
    elif version in (5, 6):
        tx = suffix.old_coinbase(version, BRANCH, h, outputs)
    else:
        raise ValueError('unsupported transaction version')
    cut = {'profile': digest, 'revision': wire.SOURCE, 'activation': str(activation),
           'maxSubsidy': str(profile['consensus']['subsidy']['maxSubsidy']),
           'parentId': original[4:36].hex(), 'parent': str(h - 1), 'height': str(h)}
    header = bytearray(original[:140] + b'\xfd\x40\x05' + bytes(1344))
    if timestamp is not None:
        header[100:104] = timestamp.to_bytes(4, 'little')
    if bits is not None:
        header[104:108] = bits.to_bytes(4, 'little')
    raw, roots = suffix.block_candidate(bytes(header), [tx], parent['history']['root'], BRANCH, cut)
    result = subprocess.run([str(miner), raw[:140].hex(), str(workers)], check=True,
                            stdout=subprocess.PIPE, text=True)
    mined = bytes.fromhex(result.stdout.strip())
    if len(mined) != len(header) or mined[:108] != raw[:108]:
        raise ValueError('miner returned a foreign header')
    candidate = mined + raw[len(header):]
    output.mkdir(parents=True, exist_ok=False)
    (output / 'candidate.raw').write_bytes(candidate)
    manifest = {'scope': 'mined-candidate-not-acceptance', 'height': h, 'version': version,
                'profileSha256': digest, 'parentObservationSha256': hashlib.sha256(parent_path.read_bytes()).hexdigest(),
                'templateSha256': hashlib.sha256(original).hexdigest(),
                'templateBasis': 'retained-parent-window' if template_path is None else 'provided-original',
                'sha256': hashlib.sha256(candidate).hexdigest(), 'economics': plan,
                'transactionRoot': roots['transactionRoot'], 'combinedCommitment': roots['combinedCommitment'],
                'receivedAt': int.from_bytes(mined[100:104], 'little')}
    (output / 'candidate.json').write_text(json.dumps(manifest, sort_keys=True, separators=(',', ':')) + '\n')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('profile', 'parent', 'miner', 'output'):
        p.add_argument('--' + key, required=True, type=Path)
    p.add_argument('--template', type=Path, help='optional original template extending the exact parent')
    p.add_argument('--version', type=int, choices=(5, 6, 7), default=7)
    p.add_argument('--workers', type=int, default=2)
    p.add_argument('--timestamp', type=int, help='override time when constructing a negative control')
    p.add_argument('--bits', type=lambda x: int(x, 0), help='override target when constructing a negative control')
    a = p.parse_args()
    mine(a.profile, a.parent, a.template, a.miner, a.output, a.version, a.workers, a.timestamp, a.bits)


if __name__ == '__main__':
    main()
