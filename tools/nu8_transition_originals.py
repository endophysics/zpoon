#!/usr/bin/env python3
"""Recover frozen NU8 originals and construct a supplied-funded coinbase.

The funded coinbase uses the supplied H599 reserve; it does not establish a
funded prefix or block acceptance.
"""
import argparse
import hashlib
import json
from pathlib import Path

import nu8_economics_cases as economics

ROOT = Path(__file__).resolve().parents[1]


def put(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists() and path.read_bytes() != data:
        raise ValueError(f'refusing to overwrite differing file: {path}')
    path.write_bytes(data)


def block(out, name, row):
    raw = bytes.fromhex(row['rawHex'])
    digest = hashlib.sha256(raw).hexdigest()
    header = hashlib.sha256(hashlib.sha256(raw[:1487]).digest()).digest()[::-1].hex()
    if (digest, header, int.from_bytes(raw[100:104], 'little')) != (row['sha256'], row['headerHash'], row['receivedAt']):
        raise ValueError(f'bad frozen metadata: {name}')
    put(out / 'MixedFixtures' / (name + '.raw'), raw)
    return {'sha256': digest, 'headerHash': header, 'receivedAt': row['receivedAt']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--parent', type=Path, required=True)
    args = parser.parse_args()
    fixtures = ROOT / 'fixtures/nu8-acceptance'
    manifest = {}
    for row in json.loads((fixtures / 'suffix.json').read_bytes())['cases']:
        manifest[row['id']] = block(args.output, row['id'], row)
    manifest['h603'] = block(args.output, 'h603', json.loads((fixtures / 'suffix-spends.json').read_bytes()))
    for name, row in json.loads((fixtures / 'alt-spends.json').read_bytes())['cases'].items():
        manifest[name] = block(args.output, name, row)
    parent_bytes = args.parent.read_bytes()
    parent = json.loads(parent_bytes)['state']['snapshot'][0]['state']
    if parent['height'] != 599 or parent['profileId'] != 'configured-regtest-nu7':
        raise ValueError('not the configured H599 parent')
    reserve = parent['nsmValueBalance']
    scheduled, additional, deferred, fdldf = economics._schedule(600, reserve, 'funded')
    tx = economics._modern_cb(600, scheduled + additional, [(0, deferred), (1, fdldf)], 0, 0, 0)
    put(args.output / 'ExpiredBuild' / 'funded-parent-reserve-coinbase.raw', tx)
    manifest['supplied-funded-coinbase'] = {'sha256': hashlib.sha256(tx).hexdigest(),
        'parentSha256': hashlib.sha256(parent_bytes).hexdigest(), 'reserve': reserve,
        'scope': 'supplied-state economic control; not funded historical ancestry'}
    put(args.output / 'ExpiredBuild' / 'frozen-extraction-parent-reserve.json', (json.dumps(manifest, indent=2, sort_keys=True) + '\n').encode())
    print(json.dumps(manifest, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
