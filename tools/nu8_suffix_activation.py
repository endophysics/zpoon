"""Mine a candidate H600 on an observed configured NU7 H599 parent.

The original H600 header supplies its time and target, which depend only on
its shared H599 ancestry. This program does not certify candidate acceptance.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

import nu8_suffix as suffix
import v7_legacy_reference as legacy
import v7_reference as wire
import v7_transparent_cases as transparent


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--parent', type=Path, required=True)
    p.add_argument('--original-h600', type=Path, required=True)
    p.add_argument('--miner', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--workers', type=int, default=2)
    p.add_argument('--tag', default='h600')
    p.add_argument('--script', default='51', help='coinbase output script in hex')
    p.add_argument('--funded-coinbase', type=Path, help='V7 coinbase under the supplied-state funded control')
    a = p.parse_args()
    parent_file = a.parent.read_bytes()
    parent = json.loads(parent_file)['state']['snapshot'][0]['state']
    if parent['height'] != 599 or parent['profileId'] != 'configured-regtest-nu7':
        raise ValueError('not the configured H599 parent')
    original = a.original_h600.read_bytes()
    if original[4:36] != bytes.fromhex(parent['tip'])[::-1]:
        raise ValueError('template does not extend supplied parent')
    economy = suffix.configured_economics(600, 1_250_000_000, parent['nsmValueBalance'], [], [])
    tx = suffix.old_coinbase(6, legacy.EPOCH, 600,
                             [transparent.legacy(economy['subsidy'], bytes.fromhex(a.script))])
    cut = {'profile': parent['profileSha256'], 'revision': wire.SOURCE, 'activation': '600',
           'maxSubsidy': '1250000000', 'parentId': original[4:36].hex(),
           'parent': '599', 'height': '600'}
    if a.funded_coinbase:
        if a.tag != 'funded-h600':
            raise ValueError('funded controls require a distinct funded-h600 identity')
        tx = a.funded_coinbase.read_bytes()
        cut['profile'] = 'e2f9817806dd36f96be3f99a92aa5f1f93095b1febe6c8124a92af78d3453421'
        economy = {'basis': 'supplied-funded', 'coinbaseSha256': hashlib.sha256(tx).hexdigest(),
                   'profileSha256': cut['profile']}
    # The proposal solution is replaced by the miner; exact encoding is still
    # required for the source-bound independent commitment calculation.
    header = original[:140] + b'\xfd\x40\x05' + bytes(1344)
    candidate, observation = suffix.block_candidate(header, [tx], parent['history']['root'], legacy.EPOCH, cut)
    a.output.mkdir(parents=True, exist_ok=True)
    (a.output / f'{a.tag}-candidate.raw').write_bytes(candidate)
    (a.output / f'{a.tag}-pre-mining.json').write_text(json.dumps({
        'scope': 'unmined-candidate-not-acceptance',
        'parentSha256': hashlib.sha256(parent_file).hexdigest(),
        'templateSha256': hashlib.sha256(original).hexdigest(),
        'parentTip': parent['tip'], 'historyRoot': parent['history']['root'],
        'economics': economy, 'transactionRoot': observation['transactionRoot'],
        'authorizationRoot': observation['authorizationRoot'],
        'combinedCommitment': observation['combinedCommitment'],
    }, indent=2) + '\n')
    result = subprocess.run([str(a.miner), candidate[:140].hex(), str(a.workers)],
                            check=True, stdout=subprocess.PIPE, text=True)
    mined_header = bytes.fromhex(result.stdout.strip())
    if mined_header[:108] != candidate[:108] or len(mined_header) != len(header):
        raise ValueError('miner returned a foreign header')
    mined = mined_header + candidate[len(header):]
    (a.output / f'{a.tag}.raw').write_bytes(mined)
    (a.output / f'{a.tag}-mined.json').write_text(json.dumps({
        'scope': 'mined-candidate-not-acceptance',
        'sha256': hashlib.sha256(mined).hexdigest(),
        'headerHash': hashlib.sha256(hashlib.sha256(mined_header).digest()).digest()[::-1].hex(),
        'headerHex': mined_header.hex(), 'receivedAt': int.from_bytes(mined_header[100:104], 'little'),
    }, indent=2) + '\n')


if __name__ == '__main__':
    main()
