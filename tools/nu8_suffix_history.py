"""Independent NU8 activation MMR projection for an unchanged-pool block.

This computes source-format ZIP-221 metadata, not acceptance. It is valid only
for a candidate with no shielded descriptions and unchanged supplied roots.
"""
import argparse
import json
from pathlib import Path

from historical_nu63_evidence import HistoryEpoch, HistoryFrontier, history_source
import v7_legacy_reference as legacy


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--parent', type=Path, required=True)
    p.add_argument('--block', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    a = p.parse_args()
    parent = json.loads(a.parent.read_bytes())['state']['snapshot'][0]['state']
    raw = a.block.read_bytes()
    source = history_source(raw)
    if parent['height'] != 599 or raw[4:36] != bytes.fromhex(parent['tip'])[::-1]:
        raise ValueError('block does not extend supplied H599 parent')
    if any(source.tx_counts):
        raise ValueError('candidate changes shielded activity; checked child roots required')
    roots = tuple(bytes.fromhex(parent[name + 'Root'])[::-1]
                  for name in ('sapling', 'orchard', 'ironwood'))
    epoch = HistoryEpoch(3, legacy.EPOCH)
    leaf = source.leaf(600, roots, epoch)
    cache = HistoryFrontier(epoch).append(leaf).cache()
    result = {'scope': 'independent-candidate-mmr-not-acceptance',
              'history': cache, 'leafPreimage': leaf.preimage(epoch).hex(),
              'roots': [root[::-1].hex() for root in roots],
              'blockHash': source.block_hash[::-1].hex(), 'activity': list(source.tx_counts)}
    a.output.write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
