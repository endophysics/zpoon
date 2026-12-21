#!/usr/bin/env python3
"""Compare original-byte work after one retained cut; this is not validation."""
import argparse
import hashlib
import json
from pathlib import Path

from nu8_selection_mine import block, sha, work


def header_hash(raw):
    if len(raw) < 1487 or raw[140:143] != b'\xfd\x40\x05':
        raise ValueError('not an Equihash 200,9 header')
    return hashlib.sha256(hashlib.sha256(raw[:1487]).digest()).digest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--prefix', type=Path, required=True)
    p.add_argument('--fork', type=Path, required=True)
    p.add_argument('--original-modern', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    a = p.parse_args()
    metadata = json.loads((a.fork / 'mining.json').read_bytes())
    prefix_data = (a.prefix / 'advance.jsonl').read_bytes()
    prefix = [block(json.loads(line)) for line in prefix_data.splitlines()]
    if len(prefix) != 599:
        raise ValueError('incomplete original prefix')
    cut = metadata['cut']
    if (sha((a.prefix / 'initialize.jsonl').read_bytes()) != metadata['prefixInitializeSha256']
            or [sha(raw) for raw in prefix[:cut]] != metadata['prefixBlockSha256']):
        raise ValueError('foreign original prefix')
    cut_hash = header_hash(prefix[cut-1])
    original = prefix[cut:] + [(a.original_modern / f'live-h{h}.raw').read_bytes() for h in (600, 601)]
    alternative = [(a.fork / f'h{h}.raw').read_bytes() for h in range(cut+1, 601)]
    if [sha(raw) for raw in alternative] != [row['sha256'] for row in metadata['records']]:
        raise ValueError('fork originals differ from mining record')
    def chain(raws):
        previous = cut_hash
        entries = []
        for raw in raws:
            if raw[4:36] != previous:
                raise ValueError('chain does not extend the retained occurrence')
            previous = header_hash(raw)
            bits = int.from_bytes(raw[104:108], 'little')
            from nu8_funded_prefix_mine import decode
            if int.from_bytes(previous, 'little') > decode(bits):
                raise ValueError('header hash exceeds its original target')
            entries.append({'sha256': sha(raw), 'headerHash': previous[::-1].hex(),
                            'bits': bits, 'work': str(work(raw))})
        return entries
    original_rows = chain(original)
    fork_rows = chain(alternative)
    original_work = sum(int(r['work']) for r in original_rows)
    fork_work = sum(int(r['work']) for r in fork_rows)
    result = {'scope': 'original-byte compact-work comparison; not block or Equihash validation',
              'cut': cut, 'cutHeaderHash': cut_hash[::-1].hex(), 'profileSha256': metadata['profileSha256'],
              'original': {'height': 601, 'workAfterCut': str(original_work), 'blocks': original_rows},
              'alternative': {'height': 600, 'workAfterCut': str(fork_work), 'blocks': fork_rows},
              'heavierShorter': fork_work > original_work}
    a.output.parent.mkdir(parents=True, exist_ok=True)
    a.output.write_text(json.dumps(result, sort_keys=True, indent=2) + '\n')
    if not result['heavierShorter']:
        raise ValueError('actual original-byte work does not establish heavier-shorter')


if __name__ == '__main__':
    main()
