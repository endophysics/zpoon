"""Independent original-occurrence, fixed-fixture witness and history equations.

The factory is not imported. The note equations below independently reconsume
only test-fixture openings, never Groth16 secrets or purported extracted witnesses.
"""
from collections import deque
from functools import cache
from hashlib import blake2b, blake2s, sha256
import json

import nu8_acceptance_projection as projection
from sapling_reference import IDENTITY, R, ReferenceError, add, encode, point, scale
from nu8_reports import identical
import v4_cases as v4
import v5_cases as v5
import v6_reference as v6


def need(ok, what):
    if not ok:
        raise ValueError(what)


def same(got, expected, what):
    need(identical(got, expected), what)


def wire(obj):
    return (json.dumps(obj, sort_keys=True, separators=(',', ':')) + '\n').encode()


def sha(raw):
    return sha256(raw).hexdigest()


def header(raw):
    return sha256(sha256(raw[:1487]).digest()).digest()


def frame(raw):
    return dict(sourceHex=raw.hex(), receivedAt=int.from_bytes(raw[100:104], 'little'))


def reverse(text):
    return bytes.fromhex(text)[::-1].hex()


def original_rows(raw, height):
    """Return exact indexed Sapling fields and spans, in original block order."""
    parsed = projection._parsed(raw)
    result = []
    for t in parsed['occurrences']:
        begin, end = t['span']
        fmt = t['format']
        occurrence = dict(height=height, block=header(raw).hex(), sourceSha256=sha(raw),
                          ordinal=t['ordinal'], format=fmt, txSpan=[begin, end],
                          transactionSha256=sha(raw[begin:end]))
        def field(f):
            a, b = map(int, f['location'])
            return [a, b, f['wireHex']]

        def selected(a_b_hex):
            a, b, h = a_b_hex
            same(raw[a:b].hex(), h, 'field does not belong to original span')
            return {'span': [a, b], 'wire': h}

        if fmt == 'v4':
            tx = v4._parse_v4_transaction(raw, begin)
            same(tx['stop'], end, 'V4 occurrence extent')
            sap = tx['rawSapling']
            spans = tx['spans']
            def old(row, span, name):
                return [*span['fields'][name], row[name]['wireHex']]
            spends = [dict(nf=selected(old(s, p, 'nullifier')), anchor=selected(old(s, p, 'anchor')),
                           proof=selected(old(s, p, 'proof')), signature=selected(old(s, p, 'spendAuthSig')))
                      for s, p in zip(sap['spends'], spans['spendSpans'], strict=True)]
            outputs = [dict(cmu=selected(old(o, p, 'cmu')), epk=selected(old(o, p, 'ephemeralKey')),
                            ciphertext=selected(old(o, p, 'encryptedCiphertext')), proof=selected(old(o, p, 'proof')))
                       for o, p in zip(sap['outputs'], spans['saplingOutputSpans'], strict=True)]
            balance = sap['saplingBalance']
        elif fmt in ('v5', 'v6'):
            tx = (v5.parse_v5 if fmt == 'v5' else v6.parse_v6)(raw, begin, end)
            same(tx['stop'], end, 'old-format occurrence extent')
            sap = tx['sapling']
            spends = [dict(nf=selected(field(s['nullifier'])), anchor=selected(field(sap['sharedAnchor'])),
                           proof=selected(field(s['proof'])), signature=selected(field(s['spendAuthSig'])))
                      for s in sap['spends']]
            outputs = [dict(cmu=selected(field(o['cmu'])), epk=selected(field(o['ephemeralKey'])),
                            ciphertext=selected(field(o['encryptedCiphertext'])), proof=selected(field(o['proof'])))
                       for o in sap['outputs']]
            balance = sap['valueBalance']['value'] if sap['valueBalance'] is not None else 0
        elif fmt == 'v7':
            sap, = [p for p in projection._modern_pools(dict(bytes=raw.hex(), start=str(begin), limit=str(end)))
                    if p['type'] == '2']
            need(sap['status'] in ('absent', 'projected'), 'opaque V7 Sapling bundle')
            def sel(f):
                return selected([int(f[0]), int(f[1]), f[2]])
            spends = [dict(nf=sel(row[1][1]), anchor=sel(sap['anchor']), proof=sel(p), signature=sel(s['signature']))
                      for row, p, s in zip(sap.get('spends', []), sap.get('spendProofs', []),
                                           sap.get('signatures', []), strict=True)]
            outputs = [dict(cmu=sel(row[1][1]), epk=sel(row[1][2]), ciphertext=sel(row[1][3]), proof=sel(p))
                       for row, p in zip(sap.get('outputs', []), sap.get('outputProofs', []), strict=True)]
            balance = int(sap['balance']) if sap['status'] == 'projected' else 0
        else:
            spends, outputs, balance = [], [], 0
        for i, s in enumerate(spends):
            s['index'] = i
        for i, o in enumerate(outputs):
            o['index'] = i
        result.append(occurrence | dict(spends=spends, outputs=outputs, balance=balance))
    return result


def original_blocks(initialize, advance):
    init = json.loads(initialize.read_bytes())
    genesis = bytes.fromhex(init['consensus']['genesis']['rawHex'])
    yield genesis
    parent = header(genesis)
    with advance.open('rb') as lines:
        for i, line in enumerate(lines):
            value = json.loads(line)
            child, = value['blocks']
            raw = bytes.fromhex(child['request']['sourceHex'])
            same((value['op'], value['generation'], raw[4:36]), ('advance', i, parent), 'original prefix chronology')
            yield raw
            parent = header(raw)


class SaplingHistory:
    def __init__(self):
        self.outputs = []
        self.nullifiers = {}
        self.cuts = {}
        self.recent = deque(maxlen=113)
        self.tip = bytes(32)
        self.tip_header = b''

    def append(self, raw, height, oracle=None):
        same(raw[4:36], self.tip, 'wrong chronological suffix / parent')
        same(height, len(self.cuts), 'omitted or displaced height')
        before = len(self.outputs)
        rows = original_rows(raw, height)
        for tx in rows:
            for s in tx['spends']:
                nf = s['nf']['wire']
                need(nf not in self.nullifiers, 'nullifier not fresh in full current prefix')
                self.nullifiers[nf] = [height, tx['ordinal'], s['index']]
            keep = {k: v for k, v in tx.items() if k not in ('spends', 'outputs')}
            for o in tx['outputs']:
                self.outputs.append(keep | o | {'position': len(self.outputs)})
        self.tip_header = raw[:1487]
        self.tip = header(self.tip_header)
        self.recent.append((int.from_bytes(raw[100:104], 'little'), int.from_bytes(raw[104:108], 'little')))
        self.cuts[height] = len(self.outputs)
        if oracle is None:
            return rows
        return rows, self.tree(oracle, height), [o['cmu']['wire'] for o in self.outputs[before:]]

    def tree(self, oracle, cut):
        from sapling_tree_reference import read_node
        nodes = [read_node(bytes.fromhex(o['cmu']['wire'])) for o in self.outputs[:self.cuts[cut]]]
        return oracle._tree('sapling', b'\x00\x00\x00', nodes)

    def select(self, position, source):
        need(type(position) is int and 0 <= position < len(self.outputs), 'creator position outside cut')
        origin = self.outputs[position]
        if source is not None:
            identity = ('height', 'ordinal', 'index', 'format', 'block', 'sourceSha256', 'txSpan',
                        'transactionSha256', 'position')
            same({k: source[k] for k in identity}, {k: origin[k] for k in identity}, 'wrong creator occurrence')
            payload = creator_payload(origin)
            same({k: source[k] for k in payload}, payload, 'creator payload differs from original Output bytes')
        return origin


def creator_payload(origin):
    return dict(cmu=origin['cmu']['wire'], epk=origin['epk']['wire'],
                compactCiphertext=origin['ciphertext']['wire'][:104])


# Sapling protocol group hashing with the rigidity block, independently of the
# SDK's precomputed generator constants and fixed-window tables.
GH = b'096b36a5804bfacef1691e173c366a47ff5ba84a44f26ddd7e8d9f79d5b42df0'


def group_hash(tag, domain):
    try:
        p = scale(point(blake2s(GH + tag, person=domain).digest()), 8)
    except ReferenceError:
        return None
    return p if p != IDENTITY else None


@cache
def generator(tag, domain):
    for i in range(256):
        if (p := group_hash(tag + bytes([i]), domain)) is not None:
            return p
    raise ValueError('missing group hash generator')


def pedersen(bits):
    total = IDENTITY
    for n, begin in enumerate(range(0, len(bits), 189)):
        scalar = 0
        for j, k in enumerate(range(begin, min(begin + 189, len(bits)), 3)):
            a, b, c = (bits[k:k + 3] + [0, 0])[:3]
            scalar += (1 + a + 2 * b) * (-1 if c else 1) * 16**j
        total = add(total, scale(generator(n.to_bytes(4, 'little'), b'Zcash_PH'), scalar % R))
    return total


def bits(raw):
    return [(b >> i) & 1 for b in raw for i in range(8)]


def expand(seed, tag):
    return int.from_bytes(blake2b(seed + bytes([tag]), person=b'Zcash_ExpandSeed').digest(), 'little') % R


@cache
def zip32_keys(seed):
    master = blake2b(bytes([seed]) * 32, person=b'ZcashIP32Sapling').digest()[:32]
    ak = scale(generator(b'', b'Zcash_G_'), expand(master, 0))
    nk = scale(generator(b'', b'Zcash_H_'), expand(master, 1))
    ivk = int.from_bytes(blake2s(bytes.fromhex(encode(ak) + encode(nk)), person=b'Zcashivk').digest(), 'little') & ((1 << 251) - 1)
    return ak, nk, ivk


def opening(witness, seed, position=None):
    recipient = bytes.fromhex(witness['recipient'])
    same(len(recipient), 43, 'fixture recipient width')
    gd = group_hash(recipient[:11], b'Zcash_gd')
    need(gd is not None, 'invalid fixture diversifier')
    _, nk, ivk = zip32_keys(seed)
    same(encode(scale(gd, ivk)), recipient[11:].hex(), 'fixture transmission key equation')
    randomness = bytes.fromhex(witness['randomness'])
    same(len(randomness), 32, 'fixture randomness width')
    version = witness['plaintextVersion']
    need(version in (1, 2), 'fixture plaintext version')
    rcm = expand(randomness, 4) if version == 2 else int.from_bytes(randomness, 'little')
    need(rcm < R, 'fixture trapdoor domain')
    raw = witness['value'].to_bytes(8, 'little') + bytes.fromhex(encode(gd)) + recipient[11:]
    cm = add(pedersen([1] * 6 + bits(raw)), scale(generator(b'r', b'Zcash_PH'), rcm))
    same(cm[0].to_bytes(32, 'little').hex(), witness['cmu'], 'fixture note commitment equation')
    if position is None:
        return None
    rho = add(cm, scale(generator(b'', b'Zcash_J_'), position))
    return blake2s(bytes.fromhex(encode(nk) + encode(rho)), person=b'Zcash_nf').hexdigest()


def fixture_proof_openings(test, visible, witness, specs, destinations):
    """Check selected test authority, value randomness and ephemeral equations.

    This deterministic reconstruction is not an extractor or evidence of
    uniqueness. The associated public fixture effects have already been
    compared byte-for-byte to the original transaction.
    """
    base = generator(b'v', b'Zcash_cv')
    randomness = generator(b'r', b'Zcash_cv')

    def check_value(opened, row, expected):
        value = opened['value']
        same(value, expected, 'assigned value commitment witness')
        rcv = int.from_bytes(bytes.fromhex(opened['rcv']), 'little')
        need(rcv < R, 'value trapdoor scalar domain')
        same(row['cv'], encode(add(scale(base, value), scale(randomness, rcv))), 'original value commitment equation')

    for local, spec in zip(witness['spends'], specs, strict=True):
        i = local['index']
        opened, row = test['spends'][i], visible['spends'][i]
        check_value(opened, row, local['opening']['value'])
        alpha = int.from_bytes(bytes.fromhex(opened['alpha']), 'little')
        need(alpha < R, 'spend randomizer scalar domain')
        ak, _, _ = zip32_keys(spec['seed'])
        same(row['rk'], encode(add(ak, scale(generator(b'', b'Zcash_G_'), alpha))), 'original randomized authority equation')

    for local, (_, value) in zip(witness['outputs'], destinations, strict=True):
        i = local['index']
        opened, row = test['outputs'][i], visible['outputs'][i]
        check_value(opened, row, value)
        esk = int.from_bytes(bytes.fromhex(opened['esk']), 'little')
        need(esk < R, 'ephemeral scalar domain')
        diversifier = bytes.fromhex(local['opening']['recipient'])[:11]
        gd = group_hash(diversifier, b'Zcash_gd')
        need(gd is not None, 'invalid test Output diversifier')
        same(row['epk'], encode(scale(gd, esk)), 'original ephemeral key equation')


def witness_path(oracle, tree, path, position, cmu, value, anchor):
    from sapling_tree_reference import raw_node, read_node
    siblings = [read_node(bytes.fromhex(h)) for h in path]
    same(len(siblings), 32, 'path depth')
    current = read_node(bytes.fromhex(cmu))
    for level, sibling in enumerate(siblings):
        side = (position >> level) & 1
        if value:
            same(sibling, tree.interval(((position >> level) ^ 1) << level, 1 << level), 'witness sibling is not from selected cut')
        left, right = (sibling, current) if side else (current, sibling)
        current = oracle._compress('sapling', level, left, right)
    if value:
        same(raw_node(current).hex(), anchor, 'nonzero witness anchor equation')
    else:
        need(raw_node(current).hex() != anchor, 'zero fixture did not exercise the membership waiver')
