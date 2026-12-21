"""Project H601 NU8 MMR using the native-checked Ironwood child root."""
import argparse
import hashlib
import json
from pathlib import Path

from historical_nu63_evidence import HistoryEpoch, HistoryFrontier, HistorySource, history_source
import v5_cases
import v6_reference
import v7_block_reference as block
import v7_legacy_reference as legacy


def main():
    p = argparse.ArgumentParser()
    for flag in ('parent', 'h600', 'h600-history', 'h601', 'ironwood', 'output'):
        p.add_argument('--' + flag, type=Path, required=True)
    a = p.parse_args()
    parent = json.loads(a.parent.read_bytes())['state']['snapshot'][0]['state']
    raw0, raw1 = a.h600.read_bytes(), a.h601.read_bytes()
    pool = json.loads(a.ironwood.read_bytes())
    root = pool['blocks'][-1]['displayRoot']
    epoch = HistoryEpoch(3, legacy.EPOCH)
    roots0 = tuple(bytes.fromhex(parent[k + 'Root'])[::-1] for k in ('sapling', 'orchard', 'ironwood'))
    source0 = history_source(raw0)
    frontier = HistoryFrontier(epoch).append(source0.leaf(600, roots0, epoch))
    if frontier.cache() != json.loads(a.h600_history.read_bytes())['history']:
        raise ValueError('H600 history witness differs')
    h600hash = hashlib.sha256(hashlib.sha256(raw0[:1487]).digest()).digest()
    if raw1[4:36] != h600hash:
        raise ValueError('H601 does not extend H600')
    observed = block.expected({'id':'h601-history', 'job':1, 'sourceHex':raw1.hex(),
                               'start':0, 'limit':len(raw1), 'countBudget':100, 'budget':2000000})
    if observed['status'] != 'ok' or [x['format'] for x in observed['occurrences']] != ['v6','v7','v5','v7']:
        raise ValueError('unexpected mixed block framing')
    # The two original old rows are independently known to contain no shielded
    # descriptions; refuse any replacement instead of silently omitting it.
    for occurrence in (observed['occurrences'][0], observed['occurrences'][2]):
        raw = bytes.fromhex(occurrence['rawHex'])
        parser = v5_cases.parse_v5 if occurrence['format'] == 'v5' else v6_reference.parse_v6
        parsed = parser(raw, 0, len(raw))
        sapling = parsed['sapling']
        pools = [parsed['orchard']] + ([parsed['ironwood']] if occurrence['format'] == 'v6' else [])
        if (sapling['spendCount']['value'] or sapling['outputCount']['value'] or
                any(pool['actionCount']['value'] for pool in pools)):
            raise ValueError('old-format pool activity requires separate inspection')
    counts = [0, 0, 0]
    for occurrence in (observed['occurrences'][1], observed['occurrences'][3]):
        for i, p in enumerate(occurrence['shielded']['pools']):
            if p['status'] == 'projected' and (p.get('actions') or p.get('spends') or p.get('outputs')):
                counts[i] += 1
    header_end = 1487
    header = raw1[:header_end]
    block_hash = hashlib.sha256(hashlib.sha256(header).digest()).digest()
    roots1 = roots0[:2] + (bytes.fromhex(root)[::-1],)
    source1 = HistorySource(block_hash, header[100:108], tuple(counts), (0, 0))
    leaf = source1.leaf(601, roots1, epoch)
    cache = frontier.append(leaf).cache()
    result = {'scope':'independent-candidate-mmr-not-acceptance', 'history':cache,
              'leafPreimage':leaf.preimage(epoch).hex(), 'blockHash':block_hash[::-1].hex(),
              'roots':[r[::-1].hex() for r in roots1], 'activity':counts}
    a.output.write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
