"""Verify mined Equihash solutions and preserve source-bound observations."""
import argparse
import hashlib
import json
from pathlib import Path

import nu8_header_provider as header
import nu8_suffix_negatives as blocks


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--evidence', type=Path, required=True)
    a = p.parse_args()
    rows = []
    for i, name in enumerate(('h603-v7', 'h603-bad-sapling', 'h603-bad-orchard')):
        raw = (a.evidence / (name + '.raw')).read_bytes()
        req = {'job': i, 'raw': raw[:1487].hex(), 'n': 200, 'k': 9}
        response = header.handle(req)
        if response.get('request') != req or response.get('valid') is not True:
            raise ValueError('invalid Equihash: ' + name)
        observation = blocks.observe(raw)
        rows.append({'case': name, 'rawSha256': hashlib.sha256(raw).hexdigest(),
                     'request': req, 'response': response,
                     'transactionIds': [x['txid'] for x in observation['occurrences']]})
    if len({x['transactionIds'][1] for x in rows}) != 1:
        raise ValueError('negative effects differ')
    (a.evidence / 'headers.json').write_text(json.dumps(rows, indent=2) + '\n')


if __name__ == '__main__':
    main()
