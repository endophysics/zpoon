#!/usr/bin/env python3
"""Derive a distinct-txid H603 same-kind spent-PQ candidate using the Bonsai fixture factory.

Preserves the exact H601 PQ coin, fee, removal, expiry, and H603 coinbase,
changing only the created output script so H603 does not repeat H602's txid.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

import nu8_header_provider as headers
import nu8_suffix as suffix
import nu8_suffix_cases as recipes
import nu8_suffix_negatives as negative
import typed_coin_cases as coin
import typed_coin_reference as coins
import v7_digest_reference as signing
import v7_legacy_reference as legacy
import v7_pq_reference as pq
import v7_reference as wire
import v7_transparent_cases as transparent

NAME = 'h603-spent-pq-distinct'
H601 = 'f6f2124ecd4e811599414650685cef2cdce518b0bf8ad5f24034bfba4eba19cc'
H602 = '3e8d4f9c5aeed5f01a10b10e3931517aa30db9f12139cbc619f05edd98de69bb'
H603 = '79bc43f3cffdf8f39abe7361bab7c51c5665cd79511cbaefb2c679bbac647098'
PROFILE = 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e'
HISTORY = '3255c5da0a7685ae12f8704dfde10553b1bb80ef010bf091ad77dd047147b7b8'
RECEIPT = {'Campaign/cold-02-h602.json': '0d47a4ef4f4ce18cb2aab3c5d36922d23c4d639546aa3c51eef2e7bd102863dd'}
OUTPUT_SCRIPT = b'\x52'


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def txs(raw):
    return [bytes.fromhex(x['rawHex']) for x in negative.observe(raw)['occurrences']]


def spend_transaction(pq_coin, script):
    value = int(pq_coin['value'])
    return suffix.v7_transaction(legacy.EPOCH,
                                 pq_inputs=[(recipes._v7_input(pq_coin), value)],
                                 legacy_outputs=[transparent.legacy(value - 15, OUTPUT_SCRIPT)],
                                 unlocks=[script], fee=13, removal=2)


def build_candidate(root, spend_tx):
    h601 = (root / 'MixedFixtures/h601.raw').read_bytes()
    h602 = (root / 'MixedFixtures/h602.raw').read_bytes()
    h603 = (root / 'MixedFixtures/h603.raw').read_bytes()
    if (digest(h601), digest(h602), digest(h603)) != (H601, H602, H603):
        raise ValueError('foreign original blocks')
    txs602 = txs(h602)
    txs603 = txs(h603)
    _, _, _, _, outputs, _ = recipes._frame(txs603[0], legacy.EPOCH, 0)
    if len(outputs) != 1 or outputs[0]['kind'] != 'legacy' or outputs[0]['script'] != '51':
        raise ValueError('unexpected original H603 coinbase')
    reward = int(outputs[0]['value']) + (13 - 6 * 13 // 10) - (11 - 6 * 11 // 10)
    cb = suffix.old_coinbase(6, legacy.EPOCH, 603, [transparent.legacy(reward, b'\x51')])
    cut = {'profile': PROFILE, 'revision': wire.SOURCE, 'activation': '600',
           'maxSubsidy': '1250000000', 'parentId': h603[4:36].hex(),
           'parent': '602', 'height': '603'}
    candidate, _ = suffix.block_candidate(h603[:1487], [cb, spend_tx], HISTORY, legacy.EPOCH, cut)
    if txs(candidate)[1] == txs602[1]:
        raise ValueError('spend transaction is identical to H602')
    _, txid602, _, _, _, _ = recipes._frame(txs602[1], legacy.EPOCH, 1)
    _, txid603, _, _, _, _ = recipes._frame(spend_tx, legacy.EPOCH, 1)
    if txid602 == txid603:
        raise ValueError('distinct spend failed to change txid')
    return candidate, txid603


def check(root):
    root = Path(root)
    proof = json.loads((root / 'Proofs/SpentPq/provenance.json').read_bytes())
    material = proof['pqSpend']
    pq_coin = recipes._created(txs((root / 'MixedFixtures/h601.raw').read_bytes())[1], legacy.EPOCH, 601, 1, 1)
    key, signature = bytes.fromhex(material['key']), bytes.fromhex(material['signature'])
    body = recipes.legacy.push(key) + b'\xba'
    if pq.commitment(body).hex() != pq_coin['commitment'] or body.hex() != material['body']:
        raise ValueError('signing key is not the committed PQ key')
    spend_tx = spend_transaction(pq_coin, recipes.legacy.push(signature) + recipes.legacy.push(body))
    if spend_tx.hex() != proof['transactionHex']:
        raise ValueError('transaction differs from signed recipe')
    tx = {'source': coin._source(spend_tx), 'ordinal': '1', 'selection': None}
    q = {'id': 'spent-pq-message', 'job': '1', 'budget': '2000000', 'epoch': str(legacy.EPOCH)}
    result = signing.expected(coins._digest_request(q, tx, 'all', [pq_coin]))
    messages = [x['digest'] for x in result['signatures'] if x['kind'] == 'pq']
    if result.get('status') != 'ok' or messages != [material['message']]:
        raise ValueError('different PQ signing message')
    candidate, txid = build_candidate(root, spend_tx)
    raw = (root / 'MixedFixtures' / (NAME + '.raw')).read_bytes()
    if (raw[:108], raw[1487:]) != (candidate[:108], candidate[1487:]):
        raise ValueError('distinct spent-PQ candidate differs from derivation')
    if digest(raw) != proof['sha256'] or txid != proof['txid']:
        raise ValueError('distinct spent-PQ provenance mismatch')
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
    p.add_argument('--bonsai', type=Path, required=True)
    p.add_argument('--workers', type=int, default=2)
    a = p.parse_args()
    h601 = (a.root / 'MixedFixtures/h601.raw').read_bytes()
    if digest(h601) != H601:
        raise ValueError('foreign H601 block')
    pq_coin = recipes._created(txs(h601)[1], legacy.EPOCH, 601, 1, 1)
    with suffix.BonsaiFactory(a.bonsai) as factory:
        signed = suffix.sign_pq(factory, lambda script: spend_transaction(pq_coin, script),
                                [pq_coin], legacy.EPOCH, 1)
    candidate, txid = build_candidate(a.root, signed['transaction'])
    command = [str(a.miner), candidate[:140].hex(), str(a.workers)]
    result = subprocess.run(command, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    header = bytes.fromhex(result.stdout.strip())
    if len(header) != 1487 or header[:108] != candidate[:108]:
        raise ValueError('miner returned a foreign header')
    raw = header + candidate[1487:]
    with (a.root / 'MixedFixtures' / (NAME + '.raw')).open('xb') as f:
        f.write(raw)
    proof_dir = a.root / 'Proofs/SpentPq'
    proof_dir.mkdir(parents=True, exist_ok=False)
    proof = {'scope': 'mined distinct-txid spent-PQ candidate; not an admission receipt',
             'sha256': digest(raw), 'txid': txid, 'outputScript': OUTPUT_SCRIPT.hex(),
             'transactionHex': signed['transaction'].hex(),
             'pqSpend': {k: v.hex() for k, v in signed.items() if k != 'transaction'},
             'factorySha256': digest(a.bonsai.read_bytes()),
             'historySource': {'description': 'historical cold-lane receipt, not fresh execution',
                               'receiptSha256': RECEIPT, 'root': HISTORY},
             'minerSha256': digest(a.miner.read_bytes()), 'minerCommand': command,
             'minerStderr': result.stderr, 'header': header.hex()}
    (proof_dir / 'provenance.json').write_text(json.dumps(proof, indent=2, sort_keys=True) + '\n')
    print(NAME, digest(raw), flush=True)
    check(a.root)


if __name__ == '__main__':
    main()
