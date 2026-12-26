"""Finite arithmetic oracle; no GroupHash implementation or input search.

The locked Rust literals are the point inputs, not an observed hash/commit
output. Independent Python affine arithmetic shares no Pallas implementation
with either observer. The Orchard key and empty-tree vectors are prior
upstream output anchors, also checked independently at their consumers.
"""

from dataclasses import dataclass
from hashlib import blake2b, sha256
from pathlib import Path
import re

Q = 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
R = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001
TREE = 'z.cash:Orchard-MerkleCRH'
NOTE = 'z.cash:Orchard-NoteCommit'
IVK = 'z.cash:Orchard-CommitIvk'
Q_DOMAINS = (TREE, NOTE + '-M', IVK + '-M')
R_DOMAINS = (NOTE, IVK)
SOURCES = {
    's.rs': 'sinsemilla-0.2.0/src/sinsemilla_s.rs',
    'q.rs': 'orchard-0.16.0/src/constants/sinsemilla.rs',
    'note-r.rs': 'orchard-0.16.0/src/constants/fixed_bases/note_commit_r.rs',
    'ivk-r.rs': 'orchard-0.16.0/src/constants/fixed_bases/commit_ivk_r.rs',
    'orchard-vectors.rs': 'orchard-0.16.0/src/test_vectors/keys.rs',
    'empty-roots.rs': 'orchard-0.16.0/src/test_vectors/commitment_tree.rs',
}
IDENTITY = ()
G = (Q - 1, 2)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def hex32(n):
    return n.to_bytes(32, 'little').hex()


def from_le(text):
    return int.from_bytes(bytes.fromhex(text), 'little')


def point_repr(point):
    if not point:
        return hex32(0)
    x, y = point
    return hex32(x | ((y & 1) << 255))


def extract(point):
    return None if point is None else hex32(point[0] if point else 0)


def point_out(point):
    if point is None:
        return {'status': 'undefined'}
    return {'status': 'point' if point else 'identity', 'repr': point_repr(point)}


def add(a, b):
    if not a:
        return b
    if not b:
        return a
    x, y = a
    u, v = b
    if x == u:
        if y != v:
            return IDENTITY
        top, bottom = 3*x*x, 2*y
    else:
        top, bottom = v - y, u - x
    slope = top * pow(bottom, -1, Q) % Q
    x2 = (slope*slope - x - u) % Q
    return x2, (slope*(x - x2) - y) % Q


def scale(k, p):
    if k < 0:
        return scale(-k, (p[0], -p[1] % Q) if p else p)
    total = IDENTITY
    while k:
        if k & 1:
            total = add(total, p)
        k >>= 1
        if k:
            p = add(p, p)
    return total


def incomplete(a, b, fault=''):
    if a is None or b is None:
        return None
    if fault != 'complete':
        if ((not a and fault != 'identity-left') or (not b and fault != 'identity-right')
                or (a and b and a[0] == b[0])):
            return None
    return add(a, b)


def fold(table, old, words, fault=''):
    for word in words:
        new = incomplete(old, table[word], fault)
        old = incomplete(new, new if fault == 'new-accumulator' else old, fault)
    return old


def source_bits(*fields):
    # Format one exact width at a time; each field starts at the next bit,
    # not a new byte. The first source bit is the leftmost character here.
    return ''.join(format(n, f'0{width}b')[::-1] for n, width in fields)


def words(bits, fault=''):
    sequence = bits
    if fault == 'byte-padding':
        sequence += '0' * (-len(sequence) % 8)
    if fault == 'one-padding':
        sequence += '1' * (-len(sequence) % 10)
    # No pre-padding needed: parsing each short block as a little-endian
    # integer puts zero in every unrepresented high position automatically.
    return [int(part if fault == 'bit-order' else part[::-1], 2)
            for i in range(0, len(sequence), 10) if (part := sequence[i:i+10])]


def array_bytes(source):
    return bytes(int(b, 16) if b.startswith('0x') else int(b)
                 for b in re.findall(r'0x[\da-f]+|\b\d+\b', source))


def orchard_generator(source, name):
    pair = re.search(rf'\b{name}:.*?=\s*\(\s*\[([^]]+)\],\s*\[([^]]+)\]', source).groups()
    return tuple(int.from_bytes(array_bytes(field), 'little') for field in pair)


@dataclass(frozen=True)
class Literals:
    s: tuple
    q: tuple
    r: tuple
    keys: dict
    empty: list


def literals(source_dir: Path, frozen: dict):
    source = {}
    require(set(frozen['sources']) == set(SOURCES), 'upstream source inventory')
    for name in SOURCES:
        data = (source_dir / name).read_bytes()
        require(sha256(data).hexdigest() == frozen['sources'][name], f'upstream source hash: {name}')
        source[name] = data.decode()
    coords = [sum(int(v, 16) << (64*i) for i, v in enumerate(re.findall(r'0x[\da-f_]+', coord)))
              for coord in re.findall(r'Base::from_raw\(\[([^]]+)\]\)', source['s.rs'])]
    require(len(coords) == 2048, 'locked S table width')
    s = tuple(zip(coords[::2], coords[1::2]))
    q = tuple(orchard_generator(source['q.rs'], name) for name in
              ('Q_MERKLE_CRH', 'Q_NOTE_COMMITMENT_M_GENERATOR', 'Q_COMMIT_IVK_M_GENERATOR'))
    r = tuple(orchard_generator(source[name], 'GENERATOR') for name in ('note-r.rs', 'ivk-r.rs'))
    require(all(0 < x < Q and 0 < y < Q and (y*y - x*x*x - 5) % Q == 0 for x, y in s + q + r),
            'published affine coordinates must be canonical Pallas points')
    first = source['orchard-vectors.rs'].split('TestVector {')[2]
    names = ('ak', 'nk', 'rivk', 'ivk', 'default_d', 'default_pk_d', 'note_rho', 'note_rseed', 'note_cmx')
    keys = {k: array_bytes(re.search(rf'\b{k}:\s*\[([^]]+)\]', first)[1]).hex() for k in names}
    keys['value'] = re.search(r'\bnote_v:\s*(\d+)', first)[1]
    roots_text = source['empty-roots.rs'].split('empty_roots: [', 2)[2]
    empty = [array_bytes(row).hex() for row in re.findall(r'\[(\s*0x[^]]+)\]', roots_text)]
    require(len(empty) == 33 and all(len(root) == 64 for root in empty), 'upstream empty root width')
    return Literals(s, q, r, keys, empty)


def requests(lit, frozen):
    def request(id, op, **args):
        return {'id': id, 'op': op, **args}

    def raw(id, bits, domain=TREE, op='hash', **args):
        return request(id, op, domain=domain, bits=bits, **args)

    def toy(id, kind, q, s=(), words=(), **args):
        return request(id, 'toy', kind=kind, q=q, s=list(s), words=list(words), **args)

    def tree(id, level, left, right):
        return request(id, 'tree', level=level, left=left, right=right)

    key = lit.keys
    rho = bytes.fromhex(key['note_rho'])
    seed = bytes.fromhex(key['note_rseed'])

    def prf(tag, modulus):
        b = blake2b(seed + bytes([tag]) + rho, person=b'Zcash_ExpandSeed').digest()
        return hex32(int.from_bytes(b, 'little') % modulus)

    left = key['note_cmx']
    right = hex32(Q - 1)  # includes the highest source bit; remains canonical
    maximum = ''.join('1' if (i * 13 + i // 7) % 19 < 8 else '0' for i in range(2529)) + '1'
    rows = [request('full-s-q-r', 'generators'),
            raw('empty-merkle', ''), raw('bit-1', '1'), raw('bits-9', '100011011'),
            raw('bits-10', '1000110110'), raw('bits-11', '10001101101'),
            raw('zero-padded-1', '1000000000'), raw('zero-11', '0'*11), raw('zero-520', '0'*520),
            raw('index-512', '0000000001'), raw('index-1023', '1111111111'),
            raw('exact-max', maximum), raw('one-over', maximum + '1', op='over-hash'),
            raw('unsupported-domain', '1', domain='z.cash:Orchard-Other', op='unsupported'),
            raw('after-rejections', '10001101101'),
            raw('empty-note', '', Q_DOMAINS[1]), raw('empty-ivk', '', Q_DOMAINS[2]),
            raw('hash-note-domain', '10001101101', Q_DOMAINS[1]),
            raw('hash-ivk-domain', '10001101101', Q_DOMAINS[2]),
            raw('commit-note-zero', '10001101101', NOTE, 'commit', r=hex32(0)),
            raw('commit-note-nonzero', '10001101101', NOTE, 'commit', r=hex32(17)),
            raw('commit-ivk-nonzero', '10001101101', IVK, 'commit', r=hex32(17)),
            raw('commit-exact-max', maximum, NOTE, 'commit', r=hex32(17)),
            raw('commit-one-over', maximum + '1', NOTE, 'over-commit', r=hex32(17)),
            raw('commit-after-rejection', '10001101101', NOTE, 'commit', r=hex32(17)),
            request('orchard-key-vector', 'ivk', ak=key['ak'], nk=key['nk'], r=key['rivk']),
            request('orchard-note-vector', 'note', gd=frozen['gd'], pk=key['default_pk_d'], value=key['value'],
                    d=key['default_d'], rseed=key['note_rseed'], rho=key['note_rho'], psi=prf(0x09, Q), r=prf(0x05, R)),
            request('empty-root-walk', 'empty-walk'),
            *(tree(f'tree-level-{i:02}', i, left, right) for i in range(32)),
            tree('tree-order-reversed', 0, right, left), tree('tree-repeated', 0, left, left),
            toy('toy-equal', 'incomplete', 1, [1]), toy('toy-opposite', 'incomplete', 1, [-1]),
            toy('toy-left-identity', 'incomplete', 0, [1]), toy('toy-right-identity', 'incomplete', 1, [0]),
            toy('toy-undefined-left', 'partial-left', 1), toy('toy-undefined-right', 'partial-right', 1),
            toy('toy-second-guard', 'step', 1, [-2]), toy('toy-old-accumulator', 'step', 1, [2]),
            toy('toy-fold-propagation', 'fold', 1, [1, 2], [0, 1]),
            toy('toy-blind-propagation', 'blind', 1, [1, 2], [0], r=1),
            toy('toy-hash-defined-identity', 'fold', 0),
            toy('toy-blind-defined-identity', 'blind', 1, [0, -1], [], r=1)]
    return rows


def observe(lit, row, engine, fault=''):
    op = row['op']
    if op in ('toy', 'unsupported') and engine == 'native':
        return None
    if op == 'generators':
        return {k: [point_repr(p) for p in getattr(lit, k)] for k in ('s', 'q', 'r')}
    if op == 'toy':
        old = scale(row['q'], G)
        table = [scale(n, G) for n in row['s']]
        if row['kind'] == 'incomplete':
            p = incomplete(old, table[0], fault)
        elif row['kind'].startswith('partial-'):
            p = incomplete(None, old) if row['kind'] == 'partial-left' else incomplete(old, None)
        else:
            p = fold(table, old, [0] if row['kind'] == 'step' else row['words'], fault)
            if row['kind'] == 'blind' and p is not None:
                delta = scale(row['r'], table[1])
                p = incomplete(p, delta) if fault == 'incomplete-blinding' else add(p, delta)
        return {'point': point_out(p), 'x': extract(p)}
    if op == 'unsupported':
        return {'status': 'unsupported'}
    if op.startswith('over-') and fault != 'limit-plus-one':
        return {'status': 'panic' if engine == 'native' else 'overlength'}
    if op == 'empty-walk':
        x = 2
        roots = [hex32(x)]
        for i in range(32):
            p = fold(lit.s, lit.q[0], words(source_bits((i, 10), (x, 255), (x, 255))))
            x = from_le(extract(p) or hex32(0))
            roots.append(hex32(x))
        require(roots == lit.empty, 'independent 32-level chain versus upstream vectors')
        return {'roots': roots}

    extra = {}
    r = row.get('r')
    if op == 'tree':
        level = 31 - row['level'] if fault == 'layer-reversal' else row['level']
        left, right = from_le(row['left']), from_le(row['right'])
        if fault == 'tree-order':
            left, right = right, left
        bits = source_bits((level, 10), (left, 255), (right, 255))
        domain = TREE
    elif op == 'note':
        bits = source_bits((from_le(row['gd']), 256), (from_le(row['pk']), 256), (int(row['value']), 64),
                           (from_le(row['rho']), 255), (from_le(row['psi']), 255))
        if fault == 'note-field-order':
            bits = bits[:576] + bits[831:] + bits[576:831]
        domain = NOTE
        extra['gd'] = row['gd']
    elif op == 'ivk':
        domain = IVK
        ak, nk = from_le(row['ak']), from_le(row['nk'])
        if fault == 'ivk-field-order':
            ak, nk = nk, ak
        bits = source_bits((ak, 255), (nk, 255))
    else:
        bits, domain = row['bits'], row['domain']
    js = words(bits, fault)
    ht = Q_DOMAINS.index(domain if r is None else domain + '-M')
    if fault == 'wrong-M':
        ht = 0
    js_to_fold = [(j + 1) % 1024 for j in js] if fault == 'off-by-one-generator' else js
    p = fold(lit.s, lit.q[ht], js_to_fold, fault)
    if r is not None and p is not None:
        index = R_DOMAINS.index(domain)
        if fault == 'wrong-r':
            index = 1 - index
        p = add(p, scale(from_le(r), lit.r[index]))
    x = extract(p)
    if op in ('note', 'ivk'):
        anchor = lit.keys['note_cmx' if op == 'note' else 'ivk']
        if not fault:
            require(x == anchor, f'independent arithmetic versus upstream {op} vector')
        extra['consumer'] = x
    if op == 'tree':
        extra['combined'] = x or hex32(0)
    return {'chunks': js, 'point': point_out(p), 'x': x, **extra}


def expected(lit, rows, engine):
    return [{'id': row['id'], 'result': result} for row in rows
            if (result := observe(lit, row, engine)) is not None]
