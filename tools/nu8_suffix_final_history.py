"""Derive H602 history from the independently checked original H600/H601 history."""
import argparse
import hashlib
import json
from pathlib import Path

from historical_nu63_evidence import HistoryEpoch, HistoryFrontier, HistorySource, history_source
import v7_block_reference as block
import v7_legacy_reference as legacy


def main():
    p = argparse.ArgumentParser()
    for flag in ('parent', 'h600', 'h601', 'h601-history', 'h602', 'ironwood-h601', 'ironwood-h602', 'output'):
        p.add_argument('--' + flag, type=Path, required=True)
    a = p.parse_args()
    state = json.loads(a.parent.read_bytes())['state']['snapshot'][0]['state']
    raws = [a.h600.read_bytes(), a.h601.read_bytes(), a.h602.read_bytes()]
    epoch = HistoryEpoch(3, legacy.EPOCH)
    roots0 = tuple(bytes.fromhex(state[k + 'Root'])[::-1] for k in ('sapling', 'orchard', 'ironwood'))
    root1 = json.loads(a.ironwood_h601.read_bytes())['blocks'][-1]['displayRoot']
    root2 = json.loads(a.ironwood_h602.read_bytes())['blocks'][-1]['displayRoot']
    roots1 = roots0[:2] + (bytes.fromhex(root1)[::-1],)
    roots2 = roots0[:2] + (bytes.fromhex(root2)[::-1],)
    frontier = HistoryFrontier(epoch).append(history_source(raws[0]).leaf(600, roots0, epoch))
    for i, raw in enumerate(raws[1:], 1):
        previous_hash = hashlib.sha256(hashlib.sha256(raws[i - 1][:1487]).digest()).digest()
        if raw[4:36] != previous_hash:
            raise ValueError('suffix blocks are not linked')
        parsed = block.expected({'id':'history', 'job':1, 'sourceHex':raw.hex(), 'start':0,
                                 'limit':len(raw), 'countBudget':100, 'budget':2000000})
        if parsed['status'] != 'ok':
            raise ValueError(parsed)
        wanted = ['v6','v7','v5','v7'] if i == 1 else ['v7','v7']
        if [o['format'] for o in parsed['occurrences']] != wanted:
            raise ValueError('unexpected suffix transaction inventory')
        counts = [0, 0, 0]
        for occurrence in parsed['occurrences']:
            if occurrence['format'] != 'v7':
                continue
            for j, pool in enumerate(occurrence['shielded']['pools']):
                if pool['status'] == 'projected' and (pool.get('actions') or pool.get('spends') or pool.get('outputs')):
                    counts[j] += 1
        if counts != [0, 0, 1]:
            raise ValueError('unexpected shielded activity')
        h = hashlib.sha256(hashlib.sha256(raw[:1487]).digest()).digest()
        source = HistorySource(h, raw[100:108], tuple(counts), (0, 0))
        roots = roots1 if i == 1 else roots2
        leaf = source.leaf(600 + i, roots, epoch)
        frontier = frontier.append(leaf)
        if i == 1 and frontier.cache() != json.loads(a.h601_history.read_bytes())['history']:
            raise ValueError('H601 independently derived history differs')
    a.output.write_text(json.dumps({'scope':'independent-candidate-mmr-not-acceptance',
        'history':frontier.cache(), 'leafPreimage':leaf.preimage(epoch).hex(),
        'blockHash':h[::-1].hex(), 'roots':[r[::-1].hex() for r in roots2],
        'activity':counts}, indent=2) + '\n')


if __name__ == '__main__':
    main()
