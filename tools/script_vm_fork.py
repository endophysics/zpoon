"""Independent transparent-only NU6.3 fork transactions for H478.

The caller supplies the original configured-regtest trace through H477.  This
module does not construct a block or claim that one has been accepted.
"""
from __future__ import annotations

import hashlib
import hmac

import script_vm_native as crypto
import utxo_provenance_reference as provenance
import v4_signature_digest_cases as zip243

BRANCH = 0x37a5165b  # NU6.3, not the configured NU7 activation at H480.
HEIGHT = 478
TAG = 1


def _factory_secret() -> int:
    # ZIP 316 transparent account: m/44'/1'/0'/0/0 (regtest coin type 1).
    data = hmac.new(b'Bitcoin seed', b'\x51' * 32, hashlib.sha512).digest()
    secret, chain = int.from_bytes(data[:32], 'big'), data[32:]
    for child in (44 | 0x80000000, 1 | 0x80000000, 0x80000000, 0, 0):
        key = b'\0' + secret.to_bytes(32, 'big') if child & 0x80000000 else crypto._key(secret)
        data = hmac.new(chain, key + child.to_bytes(4, 'big'), hashlib.sha512).digest()
        secret = (secret + int.from_bytes(data[:32], 'big')) % crypto.N
        chain = data[32:]
    return secret


def _output(value: int, script: bytes) -> bytes:
    return value.to_bytes(8, 'little') + crypto._compact(len(script)) + script


def _input(point: provenance.Point, script: bytes) -> bytes:
    return (bytes.fromhex(point[0])[::-1] + point[1].to_bytes(4, 'little')
            + crypto._compact(len(script)) + script + b'\xff' * 4)


def _modern(version: int, points: list[provenance.Point], scripts: list[bytes], outputs: list[bytes]) -> bytes:
    group = 0x26a7270a if version == 5 else 0xd884b698
    header = ((0x80000000 | version).to_bytes(4, 'little') + group.to_bytes(4, 'little')
              + BRANCH.to_bytes(4, 'little') + bytes(8))
    return (header + crypto._compact(len(points))
            + b''.join(_input(point, script) for point, script in zip(points, scripts, strict=True))
            + crypto._compact(len(outputs)) + b''.join(outputs) + bytes(3 if version == 5 else 4))


def transactions(trace: provenance.Trace, invalid_version: int | None = None) -> tuple[bytes, bytes, bytes]:
    """Return signed V4 split, V5 spend and V6 spend; optionally corrupt input 1.

    Invalid variants change only authorization bytes of the selected modern
    transaction, so all three transaction IDs remain the same.
    """
    if invalid_version not in (None, 5, 6):
        raise ValueError('invalid_version must be None, 5 or 6')
    if trace.scope != 'original-byte-model' or len(trace.blocks) != HEIGHT:
        raise ValueError('expected original configured history through H477')
    secret = _factory_secret()
    public = crypto._key(secret)
    lock = b'\x76\xa9\x14' + crypto._hash160(public) + b'\x88\xac'
    coins = [coin for coin in trace.at((HEIGHT, 1, 0, 0))
             if coin.origin[:2] == (296, 0) and coin.output[1] == lock
             and coin.output[0] > 600_000 and (not coin.coinbase or HEIGHT - coin.origin[0] >= 100)]
    if not coins:
        raise ValueError('mature H296 factory P2PKH output not found')
    coin = min(coins, key=lambda item: item.point[1])

    # SWAP selects the signature after a non-signature stack operand. The
    # first (topmost) key trial is wrong; the second key signs the digest.
    redeems = [b'\x7c\x75\x51' + crypto._push(crypto._key(good))
               + crypto._push(crypto._key(bad)) + b'\x52\xae'
               for good, bad in ((11, 12), (21, 22))]
    locks = [b'\xa9\x14' + crypto._hash160(redeem) + b'\x87' for redeem in redeems]
    simple = [crypto._push(crypto._key(k)) + b'\xac' for k in (13, 14, 23, 24)]
    amounts = [90_001, 90_002, 90_003, 90_004, 90_005, 90_006]
    scripts = [locks[0], simple[0], simple[1], locks[1], simple[2], simple[3]]
    outputs = [_output(value, script) for value, script in zip(amounts, scripts, strict=True)]
    # All three transactions conserve exactly: the indexed H478 coinbase
    # already claims its exact subsidy and cannot collect additional fees.
    outputs.append(_output(coin.output[0] - sum(amounts), lock))
    unsigned = zip243._transaction([_input(coin.point, b'')], outputs, lock=0, expiry=0)
    digest = zip243.reference(unsigned, zip243.transparent(BRANCH, TAG, 0, lock, coin.output[0]))['digest']
    unlock = crypto._push(crypto._sign(bytes.fromhex(digest), secret) + bytes([TAG])) + crypto._push(public)
    split = zip243._transaction([_input(coin.point, unlock)], outputs, lock=0, expiry=0)
    txid = hashlib.sha256(hashlib.sha256(split).digest()).digest()[::-1].hex()

    result = []
    for version, offset, keys, redeem in ((5, 0, (11, 13, 14), redeems[0]),
                                          (6, 3, (21, 23, 24), redeems[1])):
        points = [(txid, offset + i) for i in range(3)]
        previous = [{'value': amounts[offset+i], 'scriptPubKey': scripts[offset+i].hex()} for i in range(3)]
        spend_outputs = [_output(sum(amounts[offset:offset+3]),
                                 crypto._push(crypto._key(30 + version)) + b'\xac')]
        unsigned = _modern(version, points, [b'', b'', b''], spend_outputs)
        signatures = []
        for i, key in enumerate(keys):
            digest = crypto._digest(unsigned, version, TAG, previous, i)
            if i == 1 and invalid_version == version:
                key += 100
            signatures.append(crypto._sign(bytes.fromhex(digest), key) + bytes([TAG]))
        # dummy, marker, signature: SWAP DROP leaves dummy and signature.
        unlocking = [b'\x00\x51' + crypto._push(signatures[0]) + crypto._push(redeem),
                     crypto._push(signatures[1]), crypto._push(signatures[2])]
        result.append(_modern(version, points, unlocking, spend_outputs))
    return split, result[0], result[1]
