"""Deterministic *fixture-only* Sapling witness readback; never called by admission.

This reconstructs the builder inputs without a prover. The incoming ciphertext,
ordered public effects, original proofs and verifier observations have separate
provenance. Checking their public equations does not extract a SNARK witness.
"""

from functools import cache
from hashlib import blake2b, blake2s

from ironwood_recovery_reference import _decrypt
from sapling_recovery_reference import _find_group_hash, diversify
from sapling_reference import IDENTITY, Q, R, add, encode, point, scale
from sapling_tree_reference import DEPTH, PerfectTree, raw_node
from sapling_tree_vectors import _generator


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def le(data):
    return int.from_bytes(data, 'little')


def enc(p):
    return bytes.fromhex(encode(p))


def expand_bytes(seed, tag):
    return blake2b(seed + bytes([tag]), person=b'Zcash_ExpandSeed').digest()


def expand(seed, tag):
    return le(expand_bytes(seed, tag)) % R


@cache
def generator(index):
    return _generator(index)


def pedersen_point(message, bit_count):
    """Independent affine signed-digit fold, retaining the complete point."""
    result = IDENTITY
    chunks = (bit_count + 2) // 3
    for start in range(0, chunks, 63):
        n = 0
        for i in range(min(63, chunks - start)):
            digit = (message >> (3 * (start + i))) & 7
            n += (-1 if digit & 4 else 1) * (1 + (digit & 3)) * (16**i)
        result = add(result, scale(generator(start // 63), n % R))
    return result


def note_point(gd, pkd, value, rcm):
    require(len(gd) == len(pkd) == 32 and 0 <= value < 2**64 and 0 <= rcm < 2**252,
            'note opening domain')
    payload = value.to_bytes(8, 'little') + gd + pkd
    return add(pedersen_point(63 | (le(payload) << 6), len(payload) * 8 + 6),
               scale(_find_group_hash(b'r', b'Zcash_PH'), rcm))


@cache
def compress(bottom_level, left, right):
    require(0 <= bottom_level < DEPTH and 0 <= left < 2**255 and 0 <= right < 2**255,
            'compression query domain')
    return pedersen_point(bottom_level | (left << 6) | (right << 261), 516)[0]


def path_for(leaves, position):
    tree = PerfectTree(leaves, compress)
    require(0 <= position < tree.count, 'position not allocated at cut')
    siblings = tuple(tree.interval(((position >> i) ^ 1) << i, 1 << i) for i in range(DEPTH))
    anchor = tree.interval(0, 1 << DEPTH)
    return anchor, siblings


def walk(leaf, position, siblings, *, representatives=None):
    require(type(position) is int and 0 <= position < 2**32, 'position width')
    require(len(siblings) == DEPTH, 'path depth')
    representatives = (None,) * DEPTH if representatives is None else representatives
    require(len(representatives) == DEPTH, 'decomposition count')
    node, queries = leaf, []
    for i, (sibling, rep) in enumerate(zip(siblings, representatives, strict=True)):
        own = node if rep is None else rep
        require(0 <= own < 2**255 and own % Q == node, 'incongruent node decomposition')
        left, right = (sibling, own) if (position >> i) & 1 else (own, sibling)
        node = compress(i, left, right)
        queries.append(dict(layer=31 - i, left=left, right=right, result=node))
    return node, queries


def fixture_key(seed, *, internal=False):
    secret = blake2b(seed, person=b'ZcashIP32Sapling').digest()[:32]
    sk, nsk = expand(secret, 0), expand(secret, 1)
    ak = scale(_find_group_hash(b'', b'Zcash_G_'), sk)
    proving_base = _find_group_hash(b'', b'Zcash_H_')
    nk = scale(proving_base, nsk)
    if internal:
        # ZIP 32 internal scope retains ak, but shifts nsk using the external FVK and dk.
        ovk, dk = expand_bytes(secret, 0x02)[:32], expand_bytes(secret, 0x10)[:32]
        scope = blake2b(enc(ak) + enc(nk) + ovk + dk, person=b'Zcash_SaplingInt', digest_size=32).digest()
        nsk = (nsk + expand(scope, 0x17)) % R
        nk = scale(proving_base, nsk)
    ivk = le(blake2s(enc(ak) + enc(nk), person=b'Zcashivk').digest()) & ((1 << 251) - 1)
    return ak, nsk, nk, ivk


def incoming(output, ivk):
    require(len(output) == 756, 'creator effect width')
    epk = output[64:96]
    shared = enc(scale(point(epk), 8 * ivk))
    key = blake2b(shared + epk, person=b'Zcash_SaplingKDF', digest_size=32).digest()
    try:
        plaintext = _decrypt(key, output[96:676])
    except ValueError:
        return None
    require(len(plaintext) == 564 and plaintext[0] == 2, 'creator plaintext version')
    d, value, rseed = plaintext[1:12], le(plaintext[12:20]), plaintext[20:52]
    gd = diversify(d)
    require(gd is not None, 'creator diversified base')
    pkd = enc(scale(gd, ivk))
    rcm, esk = expand(rseed, 4), expand(rseed, 5)
    cm = note_point(enc(gd), pkd, value, rcm)
    require(output[32:64] == raw_node(cm[0]) and epk == enc(scale(gd, esk)), 'creator note/ephemeral opening')
    return dict(value=value, gd=enc(gd).hex(), pkd=pkd.hex(), rcm=rcm, esk=esk,
                rseed=rseed.hex(), cm=enc(cm).hex(), diversifier=d.hex())


def nfp(cm, position, nk):
    require(0 <= position < 2**32, 'position mixing width')
    rho = add(cm, scale(_find_group_hash(b'', b'Zcash_J_'), position))
    preimage = enc(nk) + enc(rho)
    return preimage, blake2s(preimage, person=b'Zcash_nf').digest()


def value_commit(value, rcv):
    return enc(add(scale(_find_group_hash(b'v', b'Zcash_cv'), value),
                   scale(_find_group_hash(b'r', b'Zcash_cv'), rcv)))


def _chacha12(seed, counter):
    # rand_chacha 0.3.1: original 64-bit counter/64-bit stream (stream zero).
    mask = 2**32 - 1
    initial = [le(w) for w in (b'expa', b'nd 3', b'2-by', b'te k')]
    initial += [le(seed[i:i+4]) for i in range(0, 32, 4)] + [counter & mask, counter >> 32, 0, 0]
    state = initial[:]

    def quarter(a, b, c, d):
        for x, y, z, rot in ((a, b, d, 16), (c, d, b, 12), (a, b, d, 8), (c, d, b, 7)):
            state[x] = (state[x] + state[y]) & mask
            v = state[z] ^ state[x]
            state[z] = ((v << rot) | (v >> (32 - rot))) & mask

    for _ in range(6):
        for args in ((0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
                     (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)):
            quarter(*args)
    return b''.join(((a+b) & mask).to_bytes(4, 'little') for a, b in zip(initial, state, strict=True))


class FixtureRng:
    def __init__(self, domain):
        self.seed = bytes([domain]) * 32
        self.counter = 0
        self.buffer = b''

    def fill(self, count):
        # rand_core BlockRng<u32>::fill_bytes consumes whole words, even at 11 bytes.
        consumed = (count + 3) & ~3
        while len(self.buffer) < consumed:
            self.buffer += _chacha12(self.seed, self.counter)
            self.counter += 1
        result, self.buffer = self.buffer[:count], self.buffer[consumed:]
        return result

    def scalar(self):
        return le(self.fill(64)) % R

    def dummy(self):
        while True:
            d = self.fill(11)
            while not (ivk := le(self.fill(32)) & ((1 << 251) - 1)):
                pass
            gd = diversify(d)
            if gd is not None:
                return gd, enc(scale(gd, ivk))

    def shuffle_pair(self, rows):
        # SliceRandom's two-element Fisher–Yates via UniformInt<u32>::sample_single.
        while True:
            m = le(self.fill(4)) * 2
            if (m & (2**32 - 1)) <= 2**31 - 1:
                j = m >> 32
                return [rows[1], rows[0]] if j == 0 else rows


def fixture_draws(domain, output_note=None):
    """Sapling-only prepare order of the retained one-Spend/two-Output recipes.

    One output_note means an Output-only bundle with that real row and one
    dummy. Otherwise the recipe has one real Spend and two dummy Outputs.
    No randomness after the Spend's alpha draw is needed.
    """
    rng = FixtureRng(domain)
    rows = [output_note, rng.dummy()] if output_note is not None else [rng.dummy(), rng.dummy()]
    rows = rng.shuffle_pair(rows)
    spend_rcv = rng.scalar() if output_note is None else None
    output_draws = [(gd, pkd, rng.fill(32), rng.scalar()) for gd, pkd in rows]
    alpha = rng.scalar() if output_note is None else None
    return spend_rcv, alpha, output_draws


def output_equations(wire_outputs, draws, real_index=None, real_value=0):
    require(len(wire_outputs) == len(draws) == 2, 'fixture output count')
    result = []
    for i, (output, (gd, pkd, rseed, rcv)) in enumerate(zip(wire_outputs, draws, strict=True)):
        value = real_value if i == real_index else 0
        rcm, esk = expand(rseed, 4), expand(rseed, 5)
        cm = note_point(enc(gd), pkd, value, rcm)
        require(value_commit(value, rcv) == output[:32], f'Output {i} value commitment')
        require(raw_node(cm[0]) == output[32:64], f'Output {i} note commitment')
        require(enc(scale(gd, esk)) == output[64:96], f'Output {i} ephemeral key')
        result.append(dict(value=value, rcv=rcv, rseed=rseed.hex(), rcm=rcm, esk=esk,
                           gd=enc(gd).hex(), pkd=pkd.hex(), cm=enc(cm).hex()))
    return result
