"""Independent modern Sapling outgoing recovery and original-block selection.

Uses the repository's independent Jubjub/Pedersen generator arithmetic and its
IETF AEAD implementation; these shared helpers are assumptions, not independent
cryptographic proofs. BLAKE personalization is a parameter, not message data.
This models modern librustzcash's canonical, prime-order nonidentity pk_d rule;
historical zcashd subgroup behavior is not claimed equivalent. V4 is excluded.
"""
from functools import lru_cache
from hashlib import blake2b, blake2s, sha256

from ironwood_recovery_reference import _decrypt
from sapling_reference import IDENTITY, R, add, encode, point, scale
from sapling_tree_vectors import URS, _generator
from v5_cases import parse_v5
from v6_reference import _block

ROLES = ('ock', 'out', 'pkd', 'shared', 'kdf', 'note', 'esk', 'rcm', 'gd', 'commit', 'epk')


def _require(condition, reason):
    if not condition:
        raise ValueError(reason)


def _enc(p):
    return bytes.fromhex(encode(p))


def _group_hash(tag, personal):
    digest = blake2s(URS + tag, digest_size=32, person=personal).digest()
    try:
        p = scale(point(digest), 8)
    except ValueError:
        return None
    return None if p == IDENTITY else p


@lru_cache(maxsize=None)
def _find_group_hash(tag, personal):
    for nonce in range(256):
        p = _group_hash(tag + bytes([nonce]), personal)
        if p is not None:
            return p
    raise ValueError('group hash exhausted')


def diversify(d):
    _require(len(d) == 11, 'diversifier width')
    return _group_hash(d, b'Zcash_gd')


@lru_cache(maxsize=None)
def _pedersen_generator(i):
    return _generator(i)


def commitment(rcm, gd, pkd, value):
    """Extract u-coordinate of NoteCommit, with 6-bit note personalization."""
    _require(0 <= rcm < R and len(gd) == len(pkd) == 32 and 0 <= value < 2**64, 'commitment inputs')
    payload = value.to_bytes(8, 'little') + gd + pkd
    message = 63 | (int.from_bytes(payload, 'little') << 6)
    nbits = 6 + 8 * len(payload)
    total = IDENTITY
    for segment in range((nbits + 188) // 189):
        scalar = 0
        for j in range(min(63, (nbits + 2) // 3 - 63 * segment)):
            chunk = (message >> (3 * (segment * 63 + j))) & 7
            scalar += (-1 if chunk & 4 else 1) * (1 + (chunk & 1) + 2 * ((chunk >> 1) & 1)) * (1 << (4 * j))
        total = add(total, scale(_pedersen_generator(segment), scalar))
    total = add(total, scale(_find_group_hash(b'r', b'Zcash_PH'), rcm))
    return total[0].to_bytes(32, 'little')


def source_outputs(raw: bytes) -> list[dict]:
    """Select the head transaction's original effects; requires coinbase shape.

    This is framing/source selection, not consensus policy or proof validation.
    Non-V5/V6 heads return no rows; the caller owns the prepared policy.
    """
    block, stop = _block(raw, 0, len(raw))
    _require(stop == len(raw) and block['transactions'], 'block framing/head')
    tx = block['transactions'][0]
    if tx['classification'] not in ('v5', 'v6'):
        return []
    start, end = tx['location']
    view = parse_v5(raw, start, end) if tx['classification'] == 'v5' else tx['v6']
    ins = view['transparent']['inputs']
    _require(len(ins) == 1 and bytes.fromhex(ins[0]['wireHex'])[:36] == bytes(32) + b'\xff'*4, 'head is not coinbase')
    digest = sha256(raw).hexdigest()
    rows = []
    for index, output in enumerate(view['sapling']['outputs']):
        a, b = output['location']
        _require(b - a == 756 and 0 <= a < b <= len(raw), 'output extent')
        rows.append(dict(rawSha256=digest, branchId=view['branchId']['value'], format=int(tx['classification'][1:]),
                         outputIndex=index, start=a, output=raw[a:b].hex()))
    return rows


def recover_output(output: bytes, *, raw_sha256: str, branch_id: int, format: int,
                   output_index: int, start: int) -> tuple[dict, dict]:
    """Recover a modern coinbase occurrence; scope must come from source_outputs.

    The caller must enforce parent-selected modern coinbase policy. The returned
    record deliberately excludes the memo, which remains in sdkPlaintext.
    """
    _require(len(output) == 756, 'output width')
    _require(format in (5, 6), 'format')
    cv, cmu, epk = output[:32], output[32:64], output[64:96]
    enc, out = output[96:676], output[676:756]
    calls = []
    def call(role, inp, result):
        calls.append(dict(role=role, input=inp.hex(), output=result.hex()))
        return result
    def digest(person, data, size):
        return blake2b(data, digest_size=size, person=person).digest()
    ock_msg = bytes(32) + cv + cmu + epk
    ock = call('ock', b'Zcash_Derive_ock' + ock_msg, digest(b'Zcash_Derive_ock', ock_msg, 32))
    outgoing = call('out', ock + bytes(12) + out, _decrypt(ock, out))
    _require(len(outgoing) == 64, 'outgoing plaintext width')
    pkd, esk_bytes = outgoing[:32], outgoing[32:]
    esk = int.from_bytes(esk_bytes, 'little')
    _require(esk < R, 'esk range')
    p = point(pkd)
    _require(p != IDENTITY and scale(p, R) == IDENTITY and _enc(p) == pkd, 'pkd subgroup/canonicality')
    call('pkd', pkd, _enc(p))
    shared = call('shared', (8 * esk).to_bytes(32, 'little') + pkd, _enc(scale(p, 8 * esk)))
    kdf_msg = shared + epk
    key = call('kdf', b'Zcash_SaplingKDF' + kdf_msg, digest(b'Zcash_SaplingKDF', kdf_msg, 32))
    plaintext = call('note', key + bytes(12) + enc, _decrypt(key, enc))
    _require(len(plaintext) == 564, 'note plaintext width')
    _require(plaintext[0] == 2, 'coinbase plaintext version')
    d, value, seed = plaintext[1:12], int.from_bytes(plaintext[12:20], 'little'), plaintext[20:52]
    esk_hash = call('esk', b'Zcash_ExpandSeed' + seed + b'\x05', digest(b'Zcash_ExpandSeed', seed + b'\x05', 64))
    _require(int.from_bytes(esk_hash, 'little') % R == esk, 'seed/esk mismatch')
    rcm_hash = call('rcm', b'Zcash_ExpandSeed' + seed + b'\x04', digest(b'Zcash_ExpandSeed', seed + b'\x04', 64))
    rcm = int.from_bytes(rcm_hash, 'little') % R
    g = diversify(d)
    _require(g is not None, 'invalid diversifier')
    gd = call('gd', d, _enc(g))
    cm = call('commit', rcm.to_bytes(32, 'little') + gd + pkd + value.to_bytes(8, 'little'), commitment(rcm, gd, pkd, value))
    _require(cm == cmu, 'commitment mismatch')
    actual_epk = call('epk', esk_bytes + gd, _enc(scale(g, esk)))
    _require(actual_epk == epk, 'ephemeral key mismatch')
    trace = dict(rawSha256=raw_sha256, branchId=branch_id, format=format, outputIndex=output_index,
                 start=start, output=output.hex(), calls=calls, sdkPlaintext=plaintext.hex())
    record = dict(outputIndex=output_index, recipient=(d + pkd).hex(), value=value, plaintextVersion=2)
    return trace, record
