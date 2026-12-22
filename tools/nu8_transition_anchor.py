#!/usr/bin/env python3
"""Relocate unchanged valid H603 shielded proofs to the configured H499 parent.

This produces a mined candidate, not an admission or reached-stage observation.
The parent and both original blocks are pinned inputs, not freshly executed here.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

import fees_cases
import nu8_header_provider as headers
import nu8_suffix as suffix
import nu8_suffix_negatives as negative
import nu8_suffix_cases as recipes
import typed_coin_cases as coin
import v5_cases
import v7_legacy_reference as legacy
import v7_reference as wire
import v7_transparent_cases as transparent

NAME = 'a500-unknown-anchors'
A500 = '18a115f3a9d35f7cc21463ba119e113bb890d55c42fccbd953f0d0e05fdfb8f4'
H603 = '79bc43f3cffdf8f39abe7361bab7c51c5665cd79511cbaefb2c679bbac647098'
PARENT = 'b1b730f0b5f2fffd99f22d182176be47dc71b51d9a5420432b11ecfc7f554dd0'
PROFILE = '2c83cea5538ebac6da01d95eaed37be6a896657ebf1f736fd06cc0f58e65bb70'
HISTORY = '941c10c098afcb7735f59e4dc54b9dccaa6d292462bffb79328c4fb93909481c'


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def template(root):
    root = Path(root)
    a500 = (root / 'MixedFixtures/a500-original.raw').read_bytes()
    h603 = (root / 'MixedFixtures/h603.raw').read_bytes()
    parent_bytes = (root / 'Deployment/a500/parent.json').read_bytes()
    if (digest(a500), digest(h603), digest(parent_bytes)) != (A500, H603, PARENT):
        raise ValueError('foreign original or parent')
    parent = json.loads(parent_bytes)['state']
    state = parent['snapshot'][0]['state']
    if (state['height'], state['profileSha256'], state['history']['root']) != (499, PROFILE, HISTORY):
        raise ValueError('foreign activation context')
    blocks = []
    for raw in (a500, h603):
        blocks.append([bytes.fromhex(x['rawHex']) for x in negative.observe(raw)['occurrences']])
    cb, spend = blocks[0][0], blocks[1][1]
    parsed = v5_cases.parse_v5(spend, 0, len(spend))
    if parsed['expiryHeight']['value'] < 500 or parsed['transparent']['inputs']:
        raise ValueError('spend not applicable without prior transparent inputs')
    anchors = {}
    for name, anchor, spends in (('sapling', parsed['sapling']['sharedAnchor'], parsed['sapling']['spends']),
                                  ('orchard', parsed['orchard']['anchor'], parsed['orchard']['actions'])):
        display = bytes.fromhex(anchor['wireHex'])[::-1].hex()
        if display in {row[0] for row in parent['maps'][name + 'Anchors']}:
            raise ValueError(name + ' anchor is already present')
        seen = {row[0] for row in parent['maps'][name + 'Nullifiers']}
        if any(bytes.fromhex(item['nullifier']['wireHex'])[::-1].hex() in seen for item in spends):
            raise ValueError(name + ' nullifier already present')
        anchors[name] = display
    view = wire.observe({**coin._source(cb), 'budget': dict.fromkeys(
        ('perMap', 'entries', 'payload', 'totalPayload', 'items'), '2000000'), 'op': 'exact', 'queries': []})['value']
    payload = bytes.fromhex(next(x[2] for x in view['effects'] if x[:2] == ['1', '0']))
    if len(payload) != 33 or payload[12] != 2 or payload[31:] != b'\0\0':
        raise ValueError('unexpected funding coinbase')
    subsidy = int.from_bytes(payload[4:12], 'little')
    deposits = [(payload[13], int.from_bytes(payload[14:22], 'little')),
                (payload[22], int.from_bytes(payload[23:31], 'little'))]
    if payload != fees_cases.cb(500, subsidy, deposits):
        raise ValueError('noncanonical funding payload')
    _, _, _, _, outputs, _ = recipes._frame(cb, legacy.EPOCH, 0)
    if len(outputs) != 1 or outputs[0]['kind'] != 'legacy' or outputs[0]['script'] != '51':
        raise ValueError('unexpected funding output')
    value = int(outputs[0]['value'])
    if suffix.v7_coinbase(legacy.EPOCH, 500, subsidy, deposits,
                          [transparent.legacy(value, b'\x51')]) != cb:
        raise ValueError('coinbase is not re-derived exactly')
    # The original V5 spend pays 11; six are mandatory and five go to the miner.
    adjusted = suffix.v7_coinbase(legacy.EPOCH, 500, subsidy, deposits,
                                  [transparent.legacy(value + 5, b'\x51')],
                                  claimed_fees=11, mandatory_fees=6)
    cut = {'profile': PROFILE, 'revision': wire.SOURCE, 'activation': '500',
           'maxSubsidy': '1250000000', 'parentId': a500[4:36].hex(),
           'parent': '499', 'height': '500'}
    candidate, _ = suffix.block_candidate(a500[:1487], [adjusted, spend], HISTORY, legacy.EPOCH, cut)
    return candidate, anchors


def check(root):
    root = Path(root)
    candidate, anchors = template(root)
    raw = (root / 'MixedFixtures' / (NAME + '.raw')).read_bytes()
    proof = json.loads((root / 'Proofs/Anchor/provenance.json').read_bytes())
    if (raw[:108], raw[1487:]) != (candidate[:108], candidate[1487:]):
        raise ValueError('anchor candidate differs from the original-proof derivation')
    if digest(raw) != proof['sha256'] or anchors != proof['absentParentAnchors']:
        raise ValueError('anchor provenance mismatch')
    if not headers.verify(raw[:1487], 200, 9):
        raise ValueError('invalid Equihash')
    bits = int.from_bytes(raw[104:108], 'little')
    target = (bits & 0x7fffff) << (8 * ((bits >> 24) - 3))
    if int.from_bytes(hashlib.sha256(hashlib.sha256(raw[:1487]).digest()).digest(), 'little') > target:
        raise ValueError('header exceeds target')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root', type=Path, required=True)
    p.add_argument('--miner', type=Path, required=True)
    p.add_argument('--workers', type=int, default=2)
    a = p.parse_args()
    candidate, anchors = template(a.root)
    command = [str(a.miner), candidate[:140].hex(), str(a.workers)]
    result = subprocess.run(command, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    header = bytes.fromhex(result.stdout.strip())
    if len(header) != 1487 or header[:108] != candidate[:108]:
        raise ValueError('miner returned a foreign header')
    raw = header + candidate[1487:]
    with (a.root / 'MixedFixtures' / (NAME + '.raw')).open('xb') as f:
        f.write(raw)
    proof_dir = a.root / 'Proofs/Anchor'
    proof_dir.mkdir(parents=True, exist_ok=False)
    proof = {'scope': 'mined original-proof candidate; not an observed rejection',
             'sha256': digest(raw), 'a500OriginalSha256': A500, 'h603OriginalSha256': H603,
             'parentSha256': PARENT, 'parentHistoryRoot': HISTORY, 'profileSha256': PROFILE,
             'absentParentAnchors': anchors, 'spendOrigin': 'unchanged H603 V5 ordinal 1',
             'minerSha256': digest(a.miner.read_bytes()), 'minerCommand': command,
             'minerStderr': result.stderr, 'header': header.hex()}
    (proof_dir / 'provenance.json').write_text(json.dumps(proof, indent=2, sort_keys=True) + '\n')
    print(NAME, digest(raw), flush=True)
    check(a.root)


if __name__ == '__main__':
    main()
