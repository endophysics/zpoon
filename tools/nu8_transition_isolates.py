#!/usr/bin/env python3
"""Derive focused mined suffix candidates; mining is not an admission receipt."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

import nu8_header_provider as headers
import nu8_suffix as suffix
import nu8_suffix_negatives as negative
import nu8_suffix_cases as recipes
import typed_coin_cases as coin
import typed_coin_reference as coins
import v7_digest_reference as signing
import v7_legacy_reference as legacy
import v7_reference as wire
import v7_transparent_cases as transparent

PROFILE = 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e'
HISTORY = {601: '2aab0b8aa762dcc6c4e2a13ce3c7c42697378ce44a4caec8901fd04ec840c6fd',
           602: '84f1379b932ffa4445890b068cc0dd3574ca0dff8efea6493c8b4c5fa65ed57a',
           603: '3255c5da0a7685ae12f8704dfde10553b1bb80ef010bf091ad77dd047147b7b8',
           604: 'a8c942c94c94d6c7173f2ab5be47b40ae6a86197b2dc6b3d741832575029aa94'}
NAMES = ('h601-forward-reference', 'h602-bad-pq-signature', 'h603-spent-pq',
         'h603-duplicate-nullifiers', 'h604-duplicate-nullifiers',
         'h604-continuation')
ORIGINALS = {601: 'f6f2124ecd4e811599414650685cef2cdce518b0bf8ad5f24034bfba4eba19cc',
             602: '3e8d4f9c5aeed5f01a10b10e3931517aa30db9f12139cbc619f05edd98de69bb',
             603: '79bc43f3cffdf8f39abe7361bab7c51c5665cd79511cbaefb2c679bbac647098'}
ALT_ORIGINAL = '3d3964140154c6916029145abfb8a25184eed53480cd2c974351d970b9fa4597'
RECEIPTS = {
    'Campaign/cold-00-h600.json': '9836e2e207e8b2ab903bd9ca423b21c573b407e29420cc8b599dfe1e5d93c60a',
    'Campaign/cold-01-h601.json': '7663e23f71c7a377e692c9fa6e385bb58efb1c4307ed7225a79091efd0888f01',
    'Campaign/cold-02-h602.json': '0d47a4ef4f4ce18cb2aab3c5d36922d23c4d639546aa3c51eef2e7bd102863dd',
    'Campaign/cold-03-h603.json': '9047bd92c2f0804f5fd8bb62ae9a7aee091ac70b710fbf74a5435ef6971f6f76'}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def txs(raw):
    return [bytes.fromhex(x['rawHex']) for x in negative.observe(raw)['occurrences']]


def templates(root, signature, key):
    fixtures = root / 'MixedFixtures'
    originals = {h: (fixtures / f'h{h}.raw').read_bytes() for h in (601, 602, 603)}
    if any(digest(raw) != ORIGINALS[h] for h, raw in originals.items()):
        raise ValueError('foreign original block')
    parsed = {h: txs(raw) for h, raw in originals.items()}
    spent = recipes._created(parsed[601][1], legacy.EPOCH, 601, 1, 1)
    tx = {'source': coin._source(parsed[602][1]), 'ordinal': '1', 'selection': None}
    q = {'id': 'isolate-pq-message', 'job': '1', 'budget': '2000000', 'epoch': str(legacy.EPOCH)}
    result = signing.expected(coins._digest_request(q, tx, 'all', [spent]))
    messages = [x['digest'] for x in result['signatures'] if x['kind'] == 'pq']
    if result.get('status') != 'ok' or len(messages) != 1 or messages[0] == bytes(32).hex():
        raise ValueError('PQ fixture message is not distinct from the original message')
    # The signature is a genuine fixture signature over a different, fixed message.
    # Preserve the committed public key and all effecting transaction bytes.
    def swap(body):
        if body[:6] != bytes.fromhex('0100fdb21e4d'):
            raise ValueError('unexpected PQ authorization framing')
        size = int.from_bytes(body[6:8], 'little')
        old = body[8:8 + size]
        if size != len(signature) or len(old) != size or body.count(key) != 1 or old == signature:
            raise ValueError('foreign or ambiguous PQ signature fixture')
        return body[:8] + signature + body[8 + size:]
    bad = negative.mutate_map(parsed[602][1], 'auths', 0, swap)
    alternate = (fixtures / 'h603-v7.raw').read_bytes()
    if digest(alternate) != ALT_ORIGINAL:
        raise ValueError('foreign V7 historical spend')
    alt_txs = txs(alternate)
    _, _, _, _, outputs, _ = recipes._frame(parsed[603][0], legacy.EPOCH, 0)
    if len(outputs) != 1 or outputs[0]['kind'] != 'legacy' or outputs[0]['script'] != '51':
        raise ValueError('unexpected original H603 coinbase')
    base_reward = int(outputs[0]['value'])
    reward = base_reward + (22 - 6 * 22 // 10) - (11 - 6 * 11 // 10)
    cb = suffix.old_coinbase(6, legacy.EPOCH, 603, [transparent.legacy(reward, b'\x51')])
    spent_reward = base_reward + (13 - 6 * 13 // 10) - (11 - 6 * 11 // 10)
    spent_cb = suffix.old_coinbase(6, legacy.EPOCH, 603, [transparent.legacy(spent_reward, b'\x51')])
    econ_dup = suffix.configured_economics(604, 1_250_000_000, 25949, [11], [])
    dup_cb = suffix.old_coinbase(6, legacy.EPOCH, 604,
                                 [transparent.legacy(econ_dup['subsidy'] + econ_dup['minerFees'], b'\x51')])
    econ_cont = suffix.configured_economics(604, 1_250_000_000, 25949, [], [])
    cont_cb = suffix.old_coinbase(6, legacy.EPOCH, 604,
                                  [transparent.legacy(econ_cont['subsidy'] + econ_cont['minerFees'], b'\x51')])
    groups = ([parsed[601][0], parsed[601][2], parsed[601][1], parsed[601][3]],
              [parsed[602][0], bad],
              [spent_cb, parsed[602][1]],
              [cb, parsed[603][1], alt_txs[1]],
              [dup_cb, alt_txs[1]],
              [cont_cb])
    for name, h, group in zip(NAMES, (601, 602, 603, 603, 604, 604), groups):
        raw = originals[min(h, 603)]
        if h == 604:
            header = bytearray(raw[:1487])
            header[4:36] = hashlib.sha256(hashlib.sha256(raw[:1487]).digest()).digest()
            header[100:104] = (int.from_bytes(raw[100:104], 'little') + 75).to_bytes(4, 'little')
            header[104:108] = (0x20015439).to_bytes(4, 'little')
            raw = bytes(header)
        cut = {'profile': PROFILE, 'revision': wire.SOURCE, 'activation': '600',
               'maxSubsidy': '1250000000', 'parentId': raw[4:36].hex(),
               'parent': str(h - 1), 'height': str(h)}
        candidate, _ = suffix.block_candidate(raw[:1487], group, HISTORY[h], legacy.EPOCH, cut)
        yield name, candidate, h


def check(root):
    root = Path(root)
    proof = json.loads((root / 'Proofs/Isolates/provenance.json').read_bytes())
    material = proof['pqDifferentMessage']
    signature, key = bytes.fromhex(material['signature']), bytes.fromhex(material['key'])
    if material['message'] != bytes(32).hex():
        raise ValueError('unexpected signed fixture message')
    for name, candidate, _ in templates(root, signature, key):
        raw = (root / 'MixedFixtures' / (name + '.raw')).read_bytes()
        if (raw[:108], raw[1487:]) != (candidate[:108], candidate[1487:]):
            raise ValueError(name + ': incorrect candidate derivation')
        if digest(raw) != proof['cases'][name]['sha256']:
            raise ValueError(name + ': provenance digest mismatch')
        if not headers.verify(raw[:1487], 200, 9):
            raise ValueError(name + ': invalid Equihash')
        bits = int.from_bytes(raw[104:108], 'little')
        if int.from_bytes(hashlib.sha256(hashlib.sha256(raw[:1487]).digest()).digest(), 'little') > (bits & 0x7fffff) << (8 * ((bits >> 24) - 3)):
            raise ValueError(name + ': header exceeds target')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root', required=True, type=Path, help='root containing original MixedFixtures')
    p.add_argument('--miner', required=True, type=Path)
    p.add_argument('--bonsai', required=True, type=Path)
    p.add_argument('--workers', type=int, default=1)
    p.add_argument('--append', action='store_true', help='mine only missing derived candidates')
    p.add_argument('--replace', nargs='*', default=(), choices=NAMES,
                   help='replace specified previously mined candidates')
    a = p.parse_args()
    proof_dir = a.root / 'Proofs/Isolates'
    proof_dir.mkdir(parents=True, exist_ok=a.append)
    existing = json.loads((proof_dir / 'provenance.json').read_bytes()) if a.append else None
    if existing:
        key = bytes.fromhex(existing['pqDifferentMessage']['key'])
        signature = bytes.fromhex(existing['pqDifferentMessage']['signature'])
    else:
        with suffix.BonsaiFactory(a.bonsai) as factory:
            key, signature = factory.sign(bytes(32))
    material = {'seed': 37, 'message': bytes(32).hex(), 'context': '5a6361736854',
                'key': key.hex(), 'signature': signature.hex(),
                'factorySha256': digest(a.bonsai.read_bytes())}
    proof = {'scope': 'mined candidate; not an admission or reached-stage observation',
             'historySource': {'description': 'historical candidate cold-lane post-state receipts, not fresh execution',
                               'receiptSha256': RECEIPTS, 'roots': HISTORY},
             'pqDifferentMessage': material, 'minerSha256': digest(a.miner.read_bytes()),
             'workers': a.workers, 'cases': {}}
    if existing:
        # Keep each original command and nonce. Appending a new height also
        # extends the parent-root and receipt inventory; don't reuse its old cut.
        if (existing['minerSha256'],existing['pqDifferentMessage'],existing['workers']) != (
                proof['minerSha256'],material,a.workers):
            raise ValueError('changed generator on append')
        proof['cases'] = existing['cases']
    for name, candidate, h in templates(a.root, signature, key):
        if name in proof['cases'] and name not in a.replace:
            continue
        command = [str(a.miner), candidate[:140].hex(), str(a.workers)]
        proc = subprocess.run(command, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        header = bytes.fromhex(proc.stdout.strip())
        if len(header) != 1487 or header[:108] != candidate[:108]:
            raise ValueError('miner returned a foreign header')
        raw = header + candidate[1487:]
        path = a.root / 'MixedFixtures' / (name + '.raw')
        with path.open('wb' if name in a.replace else 'xb') as f:
            f.write(raw)
        proof['cases'][name] = {'sha256': digest(raw), 'baseSha256': digest((a.root / 'MixedFixtures' / f'h{min(h, 603)}.raw').read_bytes()),
                                'parentHistoryRoot': HISTORY[h], 'height': h, 'minerCommand': command,
                                'minerStderr': proc.stderr, 'header': header.hex()}
        (proof_dir / 'provenance.json').write_text(json.dumps(proof, indent=2, sort_keys=True) + '\n')
        print(name, digest(raw), flush=True)
    check(a.root)


if __name__ == '__main__':
    main()
