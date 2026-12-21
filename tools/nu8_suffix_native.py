"""Derive a real H601 typed-coin request from original block and H599 parent.

The request is an authorization-component input, not a whole-block result.
"""
import argparse
import hashlib
import json
from pathlib import Path

import nu8_suffix as suffix
import nu8_suffix_cases as recipes
import typed_coin_cases as coin
import v7_block_reference as block
import v7_legacy_reference as legacy


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--parent', type=Path, required=True)
    p.add_argument('--h600', type=Path, required=True)
    p.add_argument('--h601', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    a = p.parse_args()
    state = json.loads(a.parent.read_bytes())['state']
    old = state['snapshot'][0]['state']
    h600, raw = a.h600.read_bytes(), a.h601.read_bytes()
    h600_hash = hashlib.sha256(hashlib.sha256(h600[:1487]).digest()).digest()
    if raw[4:36] != h600_hash:
        raise ValueError('H601 does not extend supplied H600')
    result = block.expected({'id':'h601-legacy', 'job':1, 'sourceHex':raw.hex(), 'start':0,
                             'limit':len(raw), 'countBudget':100, 'budget':2000000})
    if result['status'] != 'ok':
        raise ValueError(result)
    q = coin._request()
    q.update(id='h601-legacy', epoch=str(legacy.EPOCH), job='1', budget='2000000')
    q['context'].update(activation='600', maxSubsidy='1250000000', parentId=h600_hash.hex(),
                        parent='600', height='601')
    q['funding'].update(cut=dict(q['context']), subsidy='104166687', deposits=[])
    q['balances'] = [str(old['transparentValueBalance'] + 104166687), str(old['sproutValueBalance']),
                     str(old['saplingValueBalance']), str(old['orchardValueBalance']),
                     str(old['ironwoodValueBalance']), '0', str(old['deferredValueBalance'])]
    q['reserve'] = '25981'
    q['entries'] = []
    for _, c in state['maps']['utxos']:
        item = {'hash':bytes.fromhex(c['hash'])[::-1].hex(), 'index':str(c['index']), 'kind':'legacy',
                'value':str(c['value']), 'script':c['scriptPubKey'], 'created':str(c['originHeight']),
                'version':str(c['originVersion']), 'coinbase':c['coinbase'], 'creator':None}
        if suffix.coins._eligible(item):
            q['entries'].append(coin._entry(item))
    cb = recipes._created(h600[1488:], legacy.EPOCH, 600, 0, 0)
    cb['creator'] = None
    q['entries'].append(coin._entry(cb))
    q['transactions'] = [{'ordinal':str(o['ordinal']), 'selection':None,
                          'source':coin._source(bytes.fromhex(o['rawHex']))}
                         for o in result['occurrences']]
    a.output.write_text(json.dumps(q, separators=(',', ':')) + '\n')


if __name__ == '__main__':
    main()
