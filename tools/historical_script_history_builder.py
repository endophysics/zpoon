"""Build a signed Sprout sibling from the frozen fast-history parent.

The resulting bytes are a candidate, not an acceptance or shielded-proof claim.
The parent is reconstructed from original indexed blocks; no supplied UTXO state
is accepted. Mining uses the configured Equihash (48,5) parameters.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from historical_capture import require
import historical_script_reference as signing
import script_vm_native as crypto
from utxo_provenance_reference import read_original, replay_original
import v3_signature_digest_cases as zip143

MANIFEST = 'b8640ab79e8eee66c13a7757c24e8e08c1cab88ab7e4f4902654e1918f5f3fe9'
HEIGHT = 102


def _sha(data):
    return hashlib.sha256(data).hexdigest()


def _input(point, unlock):
    return bytes.fromhex(point[0])[::-1] + signing.le(point[1]) + signing.sized(unlock) + b'\xff' * 4


def _output(amount, script):
    return signing.le(amount, 8) + signing.sized(script)


def _tx(point, unlock, amount, lock):
    return signing.le(1) + b'\x01' + _input(point, unlock) + b'\x01' + _output(amount, lock) + bytes(4)


def _signed(point, amount, spent_script, output_script, secret, *, wrong_key=False):
    unsigned = _tx(point, b'', amount, output_script)
    preimage, digest, error = signing.raw_digest('v1', unsigned, 0, spent_script, amount, 1, 0)
    require(error is None, 'V1 signing construction refused')
    public = signing.pub(secret)
    sig = signing.sign(bytes.fromhex(digest), secret + int(wrong_key), 1)
    result = _tx(point, signing.push(sig) + signing.push(public), amount, output_script)
    require(signing.raw_digest('v1', result, 0, spent_script, amount, 1, 0)[:2] == (preimage, digest),
            'unlocking script changed V1 signing message')
    require(signing.verify(bytes.fromhex(digest), sig, public) is not wrong_key, 'unexpected signature result')
    return result


def _fixture_key():
    for counter in range(0x100000000):
        data = b'historical-fixture-v2:transparent' + signing.le(17717, 8) + signing.le(counter)
        secret = int.from_bytes(hashlib.sha256(data).digest(), 'big')
        if 0 < secret < signing.N:
            return secret
    raise ValueError('fixture key derivation exhausted')


def _compact_target(bits):
    size, word = bits >> 24, bits & 0x7fffff
    require(not bits & 0x800000 and word and size <= 32, 'unsupported compact target')
    return word >> (8 * (3 - size)) if size <= 3 else word << (8 * (size - 3))


def _solutions(header, nonce):
    # Equihash(48,5): 8-bit collisions, 512 initial 9-bit indices. zcashd
    # hashes ten 6-byte indices per BLAKE2b-60 output, in increasing order.
    person = b'ZcashPoW' + signing.le(48) + signing.le(5)
    base = hashlib.blake2b(digest_size=60, person=person)
    base.update(header + nonce)
    rows = []
    for group in range(52):
        h = base.copy()
        h.update(signing.le(group))
        value = h.digest()
        for j in range(min(10, 512 - group * 10)):
            rows.append((int.from_bytes(value[6*j:6*j+6], 'big'), (group * 10 + j,)))
    for round_ in range(5):
        shift = 40 - 8 * round_
        buckets = {}
        for value, indices in rows:
            buckets.setdefault(value >> shift, []).append((value, indices))
        next_rows = []
        mask = (1 << shift) - 1
        for bucket in buckets.values():
            for i, (a, left) in enumerate(bucket):
                for b, right in bucket[i+1:]:
                    if left[0] > right[0]:
                        left_, right_ = right, left
                    else:
                        left_, right_ = left, right
                    if not set(left_).isdisjoint(right_):
                        continue
                    xor = (a ^ b) & mask
                    if round_ == 4 and xor:
                        continue
                    next_rows.append((xor, left_ + right_))
        rows = next_rows
    for _, indices in rows:
        packed = 0
        for index in indices:
            packed = (packed << 9) | index
        yield packed.to_bytes(36, 'big')


def mine(header, body, *, max_nonce=10000):
    require(len(header) == 108, 'Equihash input must contain the complete fixed header')
    target = _compact_target(int.from_bytes(header[104:108], 'little'))
    for n in range(max_nonce):
        nonce = signing.le(n, 32)
        for solution in _solutions(header, nonce):
            encoded = header + nonce + signing.sized(solution)
            if int.from_bytes(signing.sha256d(encoded), 'little') <= target:
                return encoded + body
    raise ValueError('bounded Equihash search exhausted')


def _merkle(transactions):
    layer = [signing.sha256d(tx) for tx in transactions]
    require(layer, 'empty block')
    while len(layer) > 1:
        if len(layer) % 2:
            layer.append(layer[-1])
        layer = [signing.sha256d(layer[i] + layer[i+1]) for i in range(0, len(layer), 2)]
    return layer[0]


def build_retired(corpus, profile, version):
    """Mine a contextually retired V1, V2 or V3 on its real activation parent."""
    import historical_script_history as history
    height = {1: 105, 2: 105, 3: 110}[version]
    manifest, index, blocks, consensus, trace = history.load(corpus, profile, 'fast', height)
    del manifest, index
    coin, = [c for c in trace.boundary(height-1) if c.origin == (101, 1, 1, 0)]
    secret = _fixture_key()
    public = signing.pub(secret)
    lock = b'\x76\xa9\x14' + crypto._hash160(public) + b'\x88\xac'
    require(coin.output[1] == lock, 'retirement candidate key does not own original output')
    if version == 1:
        spend = _signed(coin.point, coin.output[0], lock, lock, secret)
    elif version == 2:
        def make(unlock):
            return signing.le(2) + _tx(coin.point, unlock, coin.output[0], lock)[4:] + b'\x00'
        unsigned = make(b'')
        _, digest, error = signing.raw_digest('v2', unsigned, 0, lock, coin.output[0], 1, 0)
        require(error is None, 'retired V2 signing construction refused')
        signature = signing.sign(bytes.fromhex(digest), secret, 1)
        require(signing.verify(bytes.fromhex(digest), signature, public), 'invalid retired V2 signature')
        spend = make(signing.push(signature) + signing.push(public))
    else:
        def make(unlock):
            return zip143._transaction([_input(coin.point, unlock)], [_output(coin.output[0], lock)],
                                       lock=0, expiry=0)
        unsigned = make(b'')
        _, digest, error = signing.raw_digest('v3', unsigned, 0, lock, coin.output[0], 1,
                                              history.branch(consensus['activations'], height))
        require(error is None, 'retired V3 signing construction refused')
        signature = signing.sign(bytes.fromhex(digest), secret, 1)
        require(signing.verify(bytes.fromhex(digest), signature, public), 'invalid retired V3 signature')
        spend = make(signing.push(signature) + signing.push(public))
    original = trace.blocks[height]
    transactions = [original.raw[slice(*tx.interval)] for tx in original.transactions] + [spend]
    header = original.raw[:36] + _merkle(transactions) + original.raw[68:108]
    raw = mine(header, signing.compact(len(transactions)) + b''.join(transactions))
    derived = replay_original([*blocks[:height], raw], genesis=blocks[0],
                              maturity=consensus['subsidy']['coinbaseMaturity'],
                              max_money=consensus['subsidy']['maxMoney'])
    require(derived.contexts[height, len(transactions)-1][0].origin == (101, 1, 1, 0),
            'retirement candidate has foreign previous output')
    return raw, dict(height=height, retiredVersion=version, blockHash=derived.blocks[-1].block_hash,
                     rawSha256=_sha(raw), context=derived.context(height, len(transactions)-1))


def build(corpus, profile, *, wrong_key=False):
    corpus, profile = Path(corpus), Path(profile)
    manifest_bytes = (corpus / 'manifest.json').read_bytes()
    require(_sha(manifest_bytes) == MANIFEST, 'foreign fast-history manifest')
    manifest = json.loads(manifest_bytes)
    profile_bytes = profile.read_bytes()
    require(_sha(profile_bytes) == manifest['profileSha256'], 'foreign profile')
    index_bytes = (corpus / 'prefix.index.jsonl').read_bytes()
    require(_sha(index_bytes) == manifest['indexSha256'], 'foreign index')
    index = [json.loads(line) for line in index_bytes.splitlines()]
    require([r['height'] for r in index] == list(range(len(index))) and len(index) > HEIGHT,
            'incomplete indexed prefix')
    blocks = [(corpus / row['path']).read_bytes() for row in index[:HEIGHT+1]]
    require(all(_sha(raw) == row['rawSha256'] for raw, row in zip(blocks, index, strict=False)),
            'foreign original block')
    cons = json.loads(profile_bytes)['consensus']
    trace = replay_original(blocks[:HEIGHT], genesis=bytes.fromhex(cons['genesis']['rawHex']),
                            maturity=cons['subsidy']['coinbaseMaturity'], max_money=cons['subsidy']['maxMoney'])
    coin, = [c for c in trace.boundary(HEIGHT-1) if c.origin == (101, 1, 1, 0)]
    secret = _fixture_key()
    public = signing.pub(secret)
    lock = b'\x76\xa9\x14' + crypto._hash160(public) + b'\x88\xac'
    require(coin.output[1] == lock, 'fixture key does not own original H101 output')
    next_secret = 11
    next_lock = b'\x76\xa9\x14' + crypto._hash160(signing.pub(next_secret)) + b'\x88\xac'
    parent = _signed(coin.point, coin.output[0], lock, next_lock, secret)
    parent_point = (signing.sha256d(parent)[::-1].hex(), 0)
    child = _signed(parent_point, coin.output[0], next_lock, lock, next_secret, wrong_key=wrong_key)
    original = read_original(blocks[HEIGHT])
    require(original.parent_hash == trace.blocks[-1].block_hash, 'wrong candidate parent')
    coinbase = original.raw[slice(*original.transactions[0].interval)]
    transactions = [coinbase, parent, child]
    header = original.raw[:36] + _merkle(transactions) + original.raw[68:108]
    body = signing.compact(len(transactions)) + b''.join(transactions)
    candidate = mine(header, body)
    derived = replay_original([*blocks[:HEIGHT], candidate], genesis=blocks[0],
                              maturity=cons['subsidy']['coinbaseMaturity'], max_money=cons['subsidy']['maxMoney'])
    require(derived.contexts[HEIGHT, 1][0].origin == (101, 1, 1, 0) and
            derived.contexts[HEIGHT, 2][0].origin == (HEIGHT, 1, 1, 0), 'wrong candidate UTXO provenance')
    return candidate, {'height': HEIGHT, 'validSignature': not wrong_key,
                       'parent': derived.blocks[HEIGHT].parent_hash, 'blockHash': derived.blocks[HEIGHT].block_hash,
                       'rawSha256': _sha(candidate), 'transactions': [t.record(i) for i, t in enumerate(derived.blocks[HEIGHT].transactions)],
                       'contexts': [derived.context(HEIGHT, i) for i in (1, 2)]}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--corpus', type=Path, required=True)
    p.add_argument('--profile', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--wrong-key', action='store_true')
    p.add_argument('--retired', type=int, choices=(1, 2, 3))
    args = p.parse_args()
    require(not (args.wrong_key and args.retired), 'wrong-key and retired controls are distinct')
    raw, evidence = (build_retired(args.corpus, args.profile, args.retired) if args.retired else
                     build(args.corpus, args.profile, wrong_key=args.wrong_key))
    args.output.mkdir(parents=True, exist_ok=False)
    (args.output / 'candidate.raw').write_bytes(raw)
    (args.output / 'candidate.json').write_text(json.dumps(evidence, indent=2) + '\n')


if __name__ == '__main__':
    main()
