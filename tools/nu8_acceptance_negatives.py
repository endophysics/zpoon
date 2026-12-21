"""Freeze distinguishing original bytes, not mutated provider receipts."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

import nu8_acceptance_projection as projection
from nu8_funded_prefix_mine import decode
from nu8_header_provider import verify
import nu8_suffix
import v7_reference


def fingerprint(header):
    return sha256(sha256(header).digest()).digest()[::-1].hex()


def variants(root):
    raw = (root / 'MixedFixtures/h600.raw').read_bytes()
    target = decode(int.from_bytes(raw[104:108], 'little'))
    # Keep every context field and the solution length fixed. The negative
    # must pass the target check so that Equihash itself is reached.
    todo = {True: 'h600-invalid-equihash', False: 'h600-over-target'}
    for nonce in range(10_000):
        candidate = raw[:108] + nonce.to_bytes(32, 'little') + raw[140:]
        ok = int(fingerprint(candidate[:1487]), 16) <= target
        if ok in todo and not verify(candidate[:1487], 200, 9):
            yield todo.pop(ok), candidate, False
        if not todo:
            break
    if todo:
        raise ValueError('missing separating header')
    yield 'h600-stale-time', raw[:100] + bytes(4) + raw[104:], False
    for name, owner, prior in [('h600-premature-reset', 'h600', 'h600'), ('h603-bad-old-binding', 'h603', 'h602')]:
        source = (root / 'MixedFixtures' / (owner + '.raw')).read_bytes()
        rows = [bytes.fromhex(x['rawHex']) for x in projection._parsed(source)['occurrences']]
        if owner == 'h603':
            # The last 64 bytes are the V5 Orchard binding. No effect data changes.
            tx = bytearray(rows[1])
            tx[-32] ^= 1
            rows[1] = bytes(tx)
        state = json.loads((root / 'Prefix-complete/h599.json').read_bytes())['state']['snapshot'][0]['state']
        height = int(owner[1:])
        cut = {'profile': state['profileSha256'], 'revision': v7_reference.SOURCE, 'activation': '600',
               'maxSubsidy': '1250000000', 'parentId': source[4:36].hex(),
               'parent': str(height - 1), 'height': str(height)}
        wrong_or_prior = projection._history(root, prior)['root']
        candidate, _ = nu8_suffix.block_candidate(source[:1487], rows, wrong_or_prior, projection.BRANCH, cut)
        if candidate[68:100] == source[68:100]:
            raise ValueError('nonseparating source mutation')
        yield name, candidate, True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ('evidence', 'output', 'miner'):
        parser.add_argument('--' + field, type=Path, required=True)
    a = parser.parse_args()
    a.output.mkdir(exist_ok=False)
    cases = {}
    for name, candidate, remine in variants(a.evidence):
        raw = candidate
        if remine:
            header = bytes.fromhex(subprocess.check_output([a.miner, candidate[:140].hex(), '2'], text=True).strip())
            if header[:108] != candidate[:108] or len(header) != 1487:
                raise ValueError('unexpected header from fixture miner')
            raw = header + candidate[1487:]
        h = fingerprint(raw[:1487])
        if verify(raw[:1487], 200, 9) != remine:
            raise ValueError('unexpected Equihash result')
        (a.output / (name + '.raw')).write_bytes(raw)
        cases[name] = {'equihash': remine, 'sha256': sha256(raw).hexdigest(), 'headerHash': h,
                       'receivedAt': int.from_bytes(raw[100:104], 'little'),
                       'meetsTarget': int(h, 16) <= decode(int.from_bytes(raw[104:108], 'little'))}
    (a.output / 'negatives.json').write_text(json.dumps(cases, indent=2, sort_keys=True) + '\n')


if __name__ == '__main__':
    main()
