#!/usr/bin/env python3
"""Change one observed signature message and repair the packet seal.

Use on a disposable relocation of the A600 packet. The normal reader must
refuse the altered native invocation semantically, not at a hash mismatch.
"""
import argparse
from pathlib import Path

from nu8_sapling_lifecycle_issue import FIRST, load, save
from nu8_sapling_lifecycle_read import file_seal
from nu8_sapling_lifecycle_reference import need, same, wire
from nu8_sapling_lifecycle_worker import lines


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('disposable_packet', type=Path)
    root = p.parse_args().disposable_packet
    same(file_seal(root), load(root / 'seal.json'), 'expected pristine input packet')
    original = load(root / 'expected.json')[FIRST]['sourceSha256']
    path = root / 'native.jsonl'
    rows = list(lines(path))
    row, = (r for r in rows if r['request']['scope']['case'] == original)
    zero, one = [c for c in row['response']['calls'] if c['role'] == 'spendSignature']
    same([zero['index'], one['index']], [0, 1], 'wrong original signature roles')
    a, b = [c['args']['message'] for c in (zero, one)]
    need(a != b, 'nonseparating original signature messages')
    zero['args']['message'] = b
    path.write_bytes(b''.join(map(wire, rows)))
    save(root / 'seal.json', file_seal(root))


if __name__ == '__main__':
    main()
