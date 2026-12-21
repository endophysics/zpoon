"""Build and mine a source-bound mixed H601 candidate after nu8_suffix_activation.

Uses the historical public test key and native nonproduction Bonsai/shielded
factories. Output is a mined candidate with primitive evidence, not acceptance.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

import nu8_shielded_fixtures as shielded
import nu8_suffix as suffix
import nu8_suffix_cases as recipes
import typed_coin_cases as coin_cases
import v7_legacy_reference as legacy
import v7_pq_reference as pq
import v7_reference as wire
import v7_transparent_cases as transparent


def main():
    p = argparse.ArgumentParser()
    for flag in ('parent', 'h600', 'history', 'original-h601', 'miner', 'bonsai', 'shielded', 'output'):
        p.add_argument('--' + flag, type=Path, required=True)
    p.add_argument('--workers', type=int, default=2)
    a = p.parse_args()
    previous = json.loads(a.parent.read_bytes())['state']
    state = previous['snapshot'][0]['state']
    h600 = a.h600.read_bytes()
    history = json.loads(a.history.read_bytes())['history']
    header_end = 1487
    h600_hash = hashlib.sha256(hashlib.sha256(h600[:header_end]).digest()).digest()
    if h600[4:36] != bytes.fromhex(state['tip'])[::-1]:
        raise ValueError('H600 does not extend supplied parent')
    desired = '55eb6ea7e78d0ecb95a30eb63111952d5577d148aa090833090454e7804c7472'
    matches = [c for _, c in previous['maps']['utxos'] if c['hash'] == desired and c['index'] == 0]
    if len(matches) != 1:
        raise ValueError('missing selected historical test-key output')
    old = matches[0]
    coin = {'hash': bytes.fromhex(old['hash'])[::-1].hex(), 'index': str(old['index']),
            'kind': 'legacy', 'value': str(old['value']), 'script': old['scriptPubKey'],
            'created': str(old['originHeight']), 'version': str(old['originVersion']),
            'coinbase': old['coinbase'], 'creator': None}
    secret, public = suffix.historical_test_key()
    value = int(coin['value'])
    a.output.mkdir(parents=True, exist_ok=True)
    economy = suffix.configured_economics(601, 1_250_000_000, 25981, [7, 4, 11], [3])
    cb = suffix.old_coinbase(6, legacy.EPOCH, 601,
            [transparent.legacy(economy['subsidy'] + economy['minerFees'], b'\x51')])
    with suffix.BonsaiFactory(a.bonsai) as factory:
        key, _ = factory.sign(b'')
        body = recipes.legacy.push(key) + b'\xba'
        commitment = pq.commitment(body)
        pq_value = 1_000_000
        pq_output = pq_value.to_bytes(8, 'little', signed=True) + b'\x00\x01' + commitment
        change = value - pq_value - 7
        def build(script):
            return suffix.v7_transaction(legacy.EPOCH,
                legacy_inputs=[(recipes._v7_input(coin), value)],
                legacy_outputs=[transparent.legacy(change, b'\x51')], pq_outputs=[pq_output],
                unlocks=[script], fee=7)
        signed = suffix.sign_legacy_input(build, [coin], legacy.EPOCH, 1, secret, public)
        tx1 = signed['transaction']
        change_coin = recipes._created(tx1, legacy.EPOCH, 601, 1, 0)
        pq_coin = recipes._created(tx1, legacy.EPOCH, 601, 1, 1)
        tx2 = suffix.old_transaction(5, legacy.EPOCH, 601, [recipes._old_input(change_coin)],
                                      [transparent.legacy(change - 4, b'\x51')])
        same_block_coin = recipes._created(tx2, legacy.EPOCH, 601, 2, 0)
        with (a.output / 'h601-shielded-transcript.jsonl').open('w') as transcript:
            with shielded.Factory(a.shielded, transcript) as sf:
                tx3, shielded_request, replies = shielded.suffix_ironwood(
                    sf, same_block_coin, legacy.EPOCH, 601, 11, 3, 3)
        with (a.output / 'h601-shielded-request.json').open('w') as out:
            json.dump({'request': shielded_request, 'replies': replies}, out, indent=2)
        # Construct the later spend now; it may only be mined on an actual H601 child.
        def spend(script):
            return suffix.v7_transaction(legacy.EPOCH, pq_inputs=[(recipes._v7_input(pq_coin), pq_value)],
                legacy_outputs=[transparent.legacy(pq_value - 15, b'\x51')],
                unlocks=[script], fee=13, removal=2)
        pq_signed = suffix.sign_pq(factory, spend, [pq_coin], legacy.EPOCH, 1)
    (a.output / 'h602-pq-transaction.raw').write_bytes(pq_signed['transaction'])
    txs = [cb, tx1, tx2, tx3]
    entries = []
    for _, c in previous['maps']['utxos']:
        cc = {'hash':bytes.fromhex(c['hash'])[::-1].hex(), 'index':str(c['index']),
              'kind':'legacy', 'value':str(c['value']), 'script':c['scriptPubKey'],
              'created':str(c['originHeight']), 'version':str(c['originVersion']),
              'coinbase':c['coinbase'], 'creator':None}
        if suffix.coins._eligible(cc):
            entries.append(coin_cases._entry(cc))
    activation_cb = recipes._created(h600[1488:], legacy.EPOCH, 600, 0, 0)
    activation_cb['creator'] = None
    entries.append(coin_cases._entry(activation_cb))
    projection = suffix.transparent_projection(entries, txs, legacy.EPOCH, 601)
    original = a.original_h601.read_bytes()
    hdr = bytearray(original[:140])
    hdr[4:36] = h600_hash
    if int.from_bytes(hdr[100:104], 'little') != int.from_bytes(h600[100:104], 'little') + 75:
        raise ValueError('foreign original timestamp context')
    cut = {'profile':state['profileSha256'], 'revision':wire.SOURCE, 'activation':'600',
           'maxSubsidy':'1250000000', 'parentId':h600_hash.hex(), 'parent':'600', 'height':'601'}
    header = bytes(hdr) + b'\xfd\x40\x05' + bytes(1344)
    candidate, observation = suffix.block_candidate(header, txs, history['root'], legacy.EPOCH, cut)
    (a.output / 'h601-candidate.raw').write_bytes(candidate)
    info = {'scope':'source-derived-mined-candidate-not-acceptance', 'economics':economy,
            'transparent':projection, 'parentHistoryRoot':history['root'],
            'roots':{k:observation[k] for k in ('transactionRoot','authorizationRoot','combinedCommitment')},
            'legacyAuthorization':{k:v.hex() for k,v in signed.items() if k != 'transaction'},
            'pqSpend':{k:v.hex() for k,v in pq_signed.items() if k != 'transaction'}}
    (a.output / 'h601-projection.json').write_text(json.dumps(info, indent=2) + '\n')
    result = subprocess.run([str(a.miner), candidate[:140].hex(), str(a.workers)],
                            check=True, stdout=subprocess.PIPE, text=True)
    mined_header = bytes.fromhex(result.stdout.strip())
    if mined_header[:108] != candidate[:108] or len(mined_header) != len(header):
        raise ValueError('miner returned a foreign header')
    raw = mined_header + candidate[len(header):]
    (a.output / 'h601.raw').write_bytes(raw)
    (a.output / 'h601-mined.json').write_text(json.dumps({
        'scope':'mined-candidate-not-acceptance', 'sha256':hashlib.sha256(raw).hexdigest(),
        'headerHash':hashlib.sha256(hashlib.sha256(mined_header).digest()).digest()[::-1].hex(),
        'receivedAt':int.from_bytes(mined_header[100:104], 'little')}, indent=2) + '\n')


if __name__ == '__main__':
    main()
