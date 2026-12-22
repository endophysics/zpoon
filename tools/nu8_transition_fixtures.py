"""Additional original blocks on the sealed expired-stream H599, not receipts."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
import subprocess

import nu8_acceptance_projection as projection
from nu8_acceptance_campaign import PINS, digest, require, wire
import nu8_header_provider as headers
import nu8_suffix as suffix
import v7_reference
import v7_transparent_cases as transparent

MEDIAN = 'h600-median'
REMOVAL = 'h600-coinbase-removal'
LIMIT = 'h600-sigops-limit'
EXCESS = 'h600-sigops-excess'
STRUCTURE = 'h600-noncanonical-count'


def candidates(root):
    parent = root / 'Prefix-complete/h599.json'
    require(digest(parent) == PINS['Prefix-complete/h599.json'], 'foreign H599')
    historical = json.loads(parent.read_bytes())['state']
    state = historical['snapshot'][0]['state']
    h600 = (root / 'MixedFixtures/h600.raw').read_bytes()
    require(sha256(h600).hexdigest() == '9f19a2f41112f040a6ae4420fffb78b8c5b5af8e45f0394837581074bfd15735', 'foreign H600')
    require(h600[1487] == 1, 'expected single transaction')
    yield STRUCTURE, h600[:1487] + b'\xfd\x01\x00' + h600[1488:], False
    last = projection._page_contents(historical['snapshot'])['headers'][-11:]
    mtp = median([h['time'] for h in last])
    yield MEDIAN, h600[:100] + mtp.to_bytes(4, 'little') + h600[104:], True
    subsidy = suffix.configured_economics(600, 1_250_000_000, state['nsmValueBalance'], [], [])['subsidy']
    cut = {'profile': state['profileSha256'], 'activation': '600', 'height': '600', 'parent': '599',
           'parentId': h600[4:36].hex(), 'maxSubsidy': '1250000000', 'revision': v7_reference.SOURCE}
    for name in (REMOVAL, LIMIT, EXCESS):
        if name == REMOVAL:
            tx = suffix.v7_coinbase(projection.BRANCH, 600, subsidy, [],
                [transparent.legacy(subsidy - 7, b'\x51')], deltas=[('6', '0', '-7')])
        else:
            # Static multisig costs 20. The only other opcode adds one check.
            script = b'\xae' * 1000 + (b'\xac' if name == EXCESS else b'')
            tx = suffix.old_coinbase(6, projection.BRANCH, 600, [transparent.legacy(subsidy, script)])
        candidate, _ = suffix.block_candidate(h600[:1487], [tx], state['history']['root'], projection.BRANCH, cut)
        yield name, candidate, True


def check(root):
    for name, template, mine in candidates(root):
        raw = (root / 'MixedFixtures' / (name + '.raw')).read_bytes()
        require((raw[:108], raw[1487:]) == (template[:108], template[1487:]) if mine else raw == template,
                name + ' mutation')
        require(headers.verify(raw[:1487], 200, 9), name + ' Equihash')
        bits = int.from_bytes(raw[104:108], 'little')
        require(int.from_bytes(sha256(sha256(raw[:1487]).digest()).digest(), 'little') <=
                (bits & 0x7fffff) << (8 * ((bits >> 24) - 3)), name + ' target')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--originals', type=Path, required=True)
    p.add_argument('--miner', type=Path, required=True)
    a = p.parse_args()
    root = a.originals
    with (root / 'separating.jsonl').open('xb') as log:
        for name, candidate, mine in candidates(root):
            command = [str(a.miner), candidate[:140].hex(), '3'] if mine else []
            raw = candidate
            if mine:
                header = bytes.fromhex(subprocess.check_output(command, text=True).strip())
                raw = header + candidate[1487:]
            with (root / 'MixedFixtures' / (name + '.raw')).open('xb') as f:
                f.write(raw)
            log.write(wire({'name': name, 'command': command, 'miner': digest(a.miner),
                            'sha256': sha256(raw).hexdigest(), 'header': raw[:1487].hex()}))
            log.flush()
            print(name, sha256(raw).hexdigest(), flush=True)
    check(root)


if __name__ == '__main__':
    main()
