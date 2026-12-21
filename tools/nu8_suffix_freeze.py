"""Freeze mined original bytes and source identities without claiming acceptance."""
import argparse
import hashlib
import json
from pathlib import Path

from nu8_suffix_negatives import mutation_ranges, observe

CASES = ('h600', 'h601', 'h602', 'h600-competing')
NEGATIVES = ('h601-bad-legacy-auth', 'h601-foreign-anchor', 'h602-wrong-subsidy',
             'h602-wrong-deposit', 'h602-reused-input', 'h602-reused-nullifier')


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--evidence', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    a = p.parse_args()
    cases = []
    for name in CASES + NEGATIVES:
        negative = name in NEGATIVES
        directory = a.evidence / 'negatives' if negative else a.evidence
        raw = (directory / (name + '.raw')).read_bytes()
        meta = json.loads((directory / (name + ('.json' if negative else '-mined.json'))).read_bytes())
        digest = hashlib.sha256(raw).hexdigest()
        if digest != meta['sha256']:
            raise ValueError(f'{name}: captured original changed')
        if negative:
            base = (a.evidence / (name[:4] + '.raw')).read_bytes()
            ordinal = meta['occurrence']
            before = bytes.fromhex(observe(base)['occurrences'][ordinal]['rawHex'])
            after = bytes.fromhex(observe(raw)['occurrences'][ordinal]['rawHex'])
            meta['transactionMutations'] = mutation_ranges(before, after)
        cases.append({'id':name, 'parent':{'h600':'historical-h599', 'h600-competing':'historical-h599',
                       'h601':'h600', 'h601-bad-legacy-auth':'h600', 'h601-foreign-anchor':'h600'}.get(name, 'h601'),
                      'rawHex':raw.hex(), 'sha256':digest,
                      'headerHash':hashlib.sha256(hashlib.sha256(raw[:1487]).digest()).digest()[::-1].hex(),
                      'receivedAt':int.from_bytes(raw[100:104], 'little'),
                      **({'mutation':meta} if negative else {})})
    result = {'schema':'configured-nu8-suffix-originals-v1',
              'scope':'mined-candidates-not-accepted-transitions',
              'parentTip':'00be9c2d900446c27cbc49d116363706bdde57a1ed4bdf99dcb4b7c0263799e1',
              'profileSha256':'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e',
              'activation':600, 'branchId':0x42e13092,
              'testKeys':'Public deterministic fixture keys; never use for real funds.',
              'cases':cases}
    a.output.parent.mkdir(parents=True, exist_ok=True)
    a.output.write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
