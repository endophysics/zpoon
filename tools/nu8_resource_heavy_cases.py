#!/usr/bin/env python3
"""Mine source-bound RC7 candidates; generation is not an acceptance receipt.

Uses the retained H599/H600 ancestry and public seed-37 fixture key. Proof and
mining time are not validator measurements. Outputs and provenance are kept in
an explicitly supplied fresh directory.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import time

import nu8_header_provider as headers
import nu8_suffix as suffix
import nu8_suffix_cases as recipes
import nu8_transition_isolates as base
import typed_coin_cases as coin_cases
import typed_coin_reference as coins
import v7_digest_reference as digest
import v7_legacy_cases as script
import v7_legacy_reference as legacy
import v7_pq_reference as pq
import v7_reference as wire
import v7_transparent_cases as transparent


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--inputs', type=Path, required=True)
    p.add_argument('--miner', type=Path, required=True)
    p.add_argument('--bonsai', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--workers', type=int, default=2)
    p.add_argument('--family', choices=('all', 'bytes-shielded'), default='all')
    a = p.parse_args()
    a.output.mkdir(parents=True, exist_ok=False)
    fixtures = a.inputs / 'MixedFixtures'
    originals = {h: (fixtures / f'h{h}.raw').read_bytes() for h in (601, 603)}
    for h, raw in originals.items():
        if sha(raw) != base.ORIGINALS[h]:
            raise ValueError(f'foreign H{h} original')
    groups = {h: base.txs(raw) for h, raw in originals.items()}
    parent_file = a.inputs / 'Prefix-complete/h599.json'
    parent = json.loads(parent_file.read_bytes())['state']
    matches = [c for _, c in parent['maps']['utxos'] if c['hash'] ==
               '55eb6ea7e78d0ecb95a30eb63111952d5577d148aa090833090454e7804c7472' and c['index'] == 0]
    if len(matches) != 1:
        raise ValueError('missing public test-key parent output')
    c = matches[0]
    old = {'hash': bytes.fromhex(c['hash'])[::-1].hex(), 'index': str(c['index']),
           'kind': 'legacy', 'value': str(c['value']), 'script': c['scriptPubKey'],
           'created': str(c['originHeight']), 'version': str(c['originVersion']),
           'coinbase': c['coinbase'], 'creator': None}
    secret, public = suffix.historical_test_key()
    value = int(old['value'])
    rows = []
    with suffix.BonsaiFactory(str(a.bonsai)) as factory:
        key, _ = factory.sign(b'')
        body = (script.push(key) + b'\xbb') * 19 + script.push(key) + b'\xba'
        commitment = pq.commitment(body)
        amount = 1000000
        pqout = amount.to_bytes(8, 'little', signed=True) + b'\x00\x01' + commitment
        def funding(unlock):
            return suffix.v7_transaction(legacy.EPOCH, legacy_inputs=[(recipes._v7_input(old), value)],
                legacy_outputs=[transparent.legacy(value - amount - 7, b'\x51')],
                pq_outputs=[pqout], unlocks=[unlock], fee=7)
        signed = suffix.sign_legacy_input(funding, [old], legacy.EPOCH, 1, secret, public)
        funded = recipes._created(signed['transaction'], legacy.EPOCH, 601, 1, 1)
        def spend(unlock):
            return suffix.v7_transaction(legacy.EPOCH, pq_inputs=[(recipes._v7_input(funded), amount)],
                legacy_outputs=[transparent.legacy(amount - 15, b'\x51')], unlocks=[unlock], fee=13, removal=2)
        def message(raw):
            tx = {'source': coin_cases._source(raw), 'ordinal': '2', 'selection': None}
            q = {'id': 'heavy-pq', 'job': '1', 'budget': '2000000', 'epoch': str(legacy.EPOCH)}
            result = digest.expected(coins._digest_request(q, tx, 'all', [funded]))
            if result.get('status') != 'ok':
                raise ValueError(result)
            sites = [bytes.fromhex(x['digest']) for x in result['signatures'] if x['kind'] == 'pq']
            if len(sites) != 1:
                raise ValueError('expected one PQ signing site')
            return sites[0]
        empty = spend(script.push(body))
        msg = message(empty)
        actual, signature = factory.sign(msg)
        other = hashlib.sha256(b'nu8-heavy-wrong:' + msg).digest()
        badkey, wrong = factory.sign(other)
        if actual != key or badkey != key or signature == wrong:
            raise ValueError('fixture key or signature mismatch')
        def unlock(signatures):
            return b''.join(script.push(s) for s in reversed(signatures)) + script.push(body)
        good = spend(unlock([signature] * 20))
        bad = spend(unlock([signature] * 19 + [wrong]))
        if message(good) != msg or message(bad) != msg:
            raise ValueError('PQ authorizing data changed the signing message')
        rows = [{'seed': 37, 'message': m.hex(), 'key': k.hex(), 'signature': s.hex()}
                for m, k, s in [(msg, actual, signature), (other, badkey, wrong)]]
    economy = suffix.configured_economics(601, 1250000000, 25981, [7, 13], [2])
    cb = suffix.old_coinbase(6, legacy.EPOCH, 601, [transparent.legacy(economy['subsidy'] + economy['minerFees'], b'\x51')])
    candidates = {'pq20': (601, [cb, signed['transaction'], good]),
                  'pq20-late-invalid': (601, [cb, signed['transaction'], bad])}
    _, _, _, _, outputs, _ = recipes._frame(groups[603][0], legacy.EPOCH, 0)
    if len(outputs) != 1 or outputs[0]['kind'] != 'legacy':
        raise ValueError('unexpected H603 payout')
    reward = int(outputs[0]['value'])
    # Keep the whole H603 shielded spend, not a reconstruction of its proofs.
    size = 1_980_000
    large_script = b'\x4e' + size.to_bytes(4, 'little') + bytes(size)
    large_cb = suffix.old_coinbase(6, legacy.EPOCH, 603, [transparent.legacy(reward, large_script)])
    candidates['bytes-shielded'] = (603, [large_cb, *groups[603][1:]])
    growth_cb = suffix.old_coinbase(6, legacy.EPOCH, 603,
        [transparent.legacy(reward - 9999, b'\x51')] + [transparent.legacy(1, b'\x51')] * 9999)
    candidates['utxo-growth'] = (603, [growth_cb, *groups[603][1:]])
    if a.family != 'all':
        candidates = {a.family: candidates[a.family]}
    provenance = {'scope': 'mined candidates only; acceptance unmeasured',
        'testKey': 'public Bonsai fixture seed 37; historical public seed 0x51',
        'inputs': {str(parent_file): sha(parent_file.read_bytes()),
                   **{str(fixtures / f'h{h}.raw'): sha(raw) for h, raw in originals.items()}},
        'programs': {str(x): sha(x.read_bytes()) for x in (a.miner, a.bonsai)},
        'signing': rows, 'pqBody': body.hex(), 'economics': economy,
        'ancestry': {'pq20': 'retained H600', 'bytes-shielded': 'retained H602',
                     'utxo-growth': 'retained H602'}, 'cases': {}}
    for name, (height, txs) in candidates.items():
        raw = originals[height]
        cut = {'profile': base.PROFILE, 'revision': wire.SOURCE, 'activation': '600',
               'maxSubsidy': '1250000000', 'parentId': raw[4:36].hex(),
               'parent': str(height - 1), 'height': str(height)}
        candidate, roots = suffix.block_candidate(raw[:1487], txs, base.HISTORY[height], legacy.EPOCH, cut)
        if len(candidate) > 2_000_000:
            raise ValueError('block exceeds consensus size')
        (a.output / (name + '.candidate.raw')).write_bytes(candidate)
        cmd = [str(a.miner), candidate[:140].hex(), str(a.workers)]
        start = time.monotonic()
        process = subprocess.run(cmd, check=True, capture_output=True, text=True, timeout=3600)
        header = bytes.fromhex(process.stdout.strip())
        if len(header) != 1487 or header[:108] != candidate[:108] or not headers.verify(header, 200, 9):
            raise ValueError('foreign or invalid mined header')
        bits = int.from_bytes(header[104:108], 'little')
        target = (bits & 0x7fffff) << (8 * ((bits >> 24) - 3))
        if int.from_bytes(hashlib.sha256(hashlib.sha256(header).digest()).digest(), 'little') > target:
            raise ValueError('insufficient work')
        mined = header + candidate[1487:]
        (a.output / (name + '.raw')).write_bytes(mined)
        provenance['cases'][name] = {'sha256': sha(mined), 'bytes': len(mined),
            'height': height, 'receivedAt': int.from_bytes(header[100:104], 'little'),
            'transactions': [sha(x) for x in txs], 'command': cmd, 'stderr': process.stderr,
            'mineSeconds': time.monotonic() - start,
            'roots': {k: roots[k] for k in ('transactionRoot', 'authorizationRoot', 'combinedCommitment')}}
        (a.output / 'provenance.json').write_text(json.dumps(provenance, indent=2) + '\n')
        print(name, len(mined), sha(mined), flush=True)


if __name__ == '__main__':
    main()
