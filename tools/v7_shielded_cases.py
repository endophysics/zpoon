"""Deterministic, structurally valid dummy-byte witnesses and paired faults."""
import json
from pathlib import Path
from collections import Counter
from observations import canonical_hash
import v7_reference as outer

REQUESTS = Path(__file__).resolve().parents[1] / 'fixtures/v7-shielded-requests.json'
BUDGET = {'perMap': '1000', 'entries': '2000', 'payload': '200000', 'totalPayload': '500000', 'items': '1000'}
HEADER = ['2147483655', '2273813280', '933566043', '0']


def data(seed, n):
    return bytes((seed + 37 * i + i // 251) & 255 for i in range(n))


def sig(seed, info=b'\0'):
    return outer.compact(len(info)) + info + data(seed, 64)


def sapling(ns, no, seed=10, info=b'\0'):
    effect = outer.compact(ns) + b''.join(data(seed+i, 96) for i in range(ns))
    effect += outer.compact(no) + b''.join(data(seed+20+i, 756) for i in range(no))
    auth = (data(seed+40, 32) if ns else b'')
    auth += b''.join(data(seed+50+i, 192) for i in range(ns))
    auth += b''.join(sig(seed+60+i, info) for i in range(ns))
    auth += b''.join(data(seed+70+i, 192) for i in range(no)) + sig(seed+80, info)
    return effect, auth


def orchard(n, seed=100, flags=3, info=b'\0', proof_delta=0, duplicate=False):
    effect = outer.compact(n) + b''.join(data(seed+(0 if duplicate else i), 820) for i in range(n))
    effect += bytes([flags]) if n else b''
    proof = data(seed+20, 2720+2272*n+proof_delta)
    auth = data(seed+10, 32) + outer.compact(len(proof)) + proof
    auth += b''.join(sig(seed+30+i, info) for i in range(n)) + sig(seed+50, info)
    return effect, auth


def envelope(pairs=(), deltas=(), extra_effects=(), extra_auths=()):
    effects = [(str(t), str(v), e.hex()) for t, v, e, _ in pairs] + list(extra_effects)
    auths = [(str(t), str(v), a.hex()) for t, v, _, a in pairs] + list(extra_auths)
    value = {'header': HEADER, 'deltas': sorted([list(map(str, x)) for x in deltas], key=lambda x:int(x[0])),
             'effects': sorted(effects, key=lambda x:int(x[0])), 'auths': sorted(auths, key=lambda x:int(x[0]))}
    return outer.encode(value)


def request(raw, start=0, limit=None, budget=None):
    return {'bytes': raw.hex(), 'start': str(start), 'limit': str(len(raw) if limit is None else limit),
            'budget': dict(BUDGET if budget is None else budget)}


def cases():
    rows = []
    def add(ident, family, raw, **kw):
        req = request(raw, **kw)
        observed = outer.observe({**req, 'op': 'exact', 'queries': []})
        shape = {'bytes': len(raw), 'start': req['start'], 'limit': req['limit']}
        if 'error' in observed:
            shape['envelopeError'] = observed['error']
        else:
            shape['maps'] = [
                [[entry[0], entry[1], entry[2] if role == 'deltas' else len(entry[2]) // 2]
                 for entry in observed['value'][role]]
                for role in ('deltas', 'effects', 'auths')]
        rows.append({'id': ident, 'family': family, 'request': req, 'shape': shape})
    def pair(t, bodies, variant=0):
        return (t, variant, *bodies)
    s = sapling(2, 3); o = orchard(1); i = orchard(2, 160, 7)
    allwire = envelope([pair(2,s),pair(3,o),pair(4,i)], [(0,0,8),(1,0,9),(2,0,-12),(3,0,23),(4,0,-34)],
                       [('0','0','abcd'),('7','9','0102')], [('7','9','0304')])
    add('all-pools','positive', allwire)
    twin = orchard(2, 120)
    add('twins','owner',envelope([pair(3,twin),pair(4,twin)],[(3,0,7),(4,0,-8)]))
    add('distinct','owner',envelope([pair(3,orchard(2,31)),pair(4,orchard(2,151,7))],[(0,0,3),(3,0,19),(4,0,-29)], [('1','0','aabbcc')]))
    for ident, t, body in [('spend-only',2,sapling(1,0)),('output-only',2,sapling(0,2)),
                           ('unknown-info',2,sapling(1,1,info=b'\x91\x00\xfe')),
                           ('disabled',3,orchard(2,flags=0,duplicate=True)),
                           ('ironwood-cross',4,orchard(1,flags=7)),('orchard-one',3,o)]:
        add(ident,'positive',envelope([pair(t,body)]))
    add('absent','positive',envelope())
    add('unknown-variant','opaque',envelope([pair(3,(b'\xff',b'\x00'),9)],[(3,9,-1)]))
    add('signed-extremes','balance',envelope([pair(2,sapling(1,0)),pair(3,o)],[(2,0,-(1<<63)),(3,0,(1<<63)-1)]))
    add('bounded','framing',b'\xaa\xbb'+allwire+b'\xcc',start=2,limit=len(allwire)+2)
    add('outer-trailing','framing',allwire+b'\x00')
    add('outer-short','framing',allwire[:-1])
    add('missing-auth','pair',envelope(extra_effects=[('2','0','0100')]))
    add('delta-only','pair',envelope(deltas=[(2,0,1)]))
    add('wrong-variant','pair',bytes.fromhex('0700008020a387875b16a5370000000001020001000000000000000102010000'))
    faults = [
        ('empty-sapling',2,(b'\x00\x00',sig(1))),
        ('empty-actions',3,(b'\x00',b'')),
        ('short-proof',3,orchard(1,proof_delta=-1)),
        ('long-proof',3,orchard(1,proof_delta=1)),
        ('zero-proof',3,(o[0],data(110,32)+b'\x00'+sig(130)+sig(150))),
        ('short-signature',2,(s[0],s[1][:-1])),
        ('trailing-effect',2,(s[0]+b'\x00',s[1])),
        ('output-anchor',2,(sapling(0,1)[0],data(9,32)+sapling(0,1)[1])),
        ('zero-extra',2,sapling(1,0,info=b'\x00\x01')),
        ('empty-info',2,sapling(1,0,info=b'')),
        ('orchard-cross',3,orchard(1,flags=7)),
        ('reserved-flags',4,orchard(1,flags=8)),
        ('repeated-count',2,(s[0],s[1][:32]+b'\x02'+s[1][32:])),
        ('interleaved',2,(s[0],s[1][:32]+s[1][32:224]+s[1][416:482]+s[1][224:416]+s[1][482:])),
        ('effect-anchor',2,(s[0]+data(1,32),s[1])),
        ('nested-noncanonical-count',2,(b'\xfd\x01\x00'+sapling(1,0)[0][1:],sapling(1,0)[1])),
        ('huge-count-32',2,(b'\xfe\x00\x00\x01\x00',b'')),
        ('huge-count-64',2,(b'\xff'+b'\xff'*8,b'')),
        ('count-2pow32',2,(b'\xff\x00\x00\x00\x00\x01\x00\x00\x00',b'')),
        ('huge-info-32',2,(sapling(0,1)[0],sapling(0,1)[1][:192]+b'\xfe\x00\x00\x01\x00')),
        ('huge-info-64',2,(sapling(0,1)[0],sapling(0,1)[1][:192]+b'\xff'+b'\xff'*8)),
        ('info-2pow32',2,(sapling(0,1)[0],sapling(0,1)[1][:192]+b'\xff\x00\x00\x00\x00\x01\x00\x00\x00')),
        ('noncanonical-info',2,(sapling(0,1)[0],sapling(0,1)[1][:192]+b'\xfd\x01\x00'+sapling(0,1)[1][193:])),
        ('noncanonical-proof-size',3,(o[0],o[1][:32]+b'\xfe'+(4992).to_bytes(4,'little')+o[1][35:])),
        ('proof-2pow32',3,(o[0],o[1][:32]+b'\xff\x00\x00\x00\x00\x01\x00\x00\x00')),
    ]
    for ident,t,body in faults:
        add(ident,'adversarial',envelope([pair(t,body)]))
    # The next outer record cannot supply bytes to a truncated bounded inner payload.
    add('short-adjacent','framing',envelope([pair(2,(s[0][:-1],s[1])),pair(3,o)]))
    for n in (252,253,65535,65536):
        add(f'info-{n}','compact',envelope([pair(2,sapling(1,0,info=b'\x01'+data(5,n-1)))]))
    small = dict(BUDGET, items='1')
    add('items-refused','budget',envelope([pair(2,sapling(1,1))]),budget=small)
    add('items-exact','budget',envelope([pair(2,sapling(1,0))]),budget=small)
    for n in (252, 253):
        add(f'spends-{n}', 'count-boundary', envelope([pair(2,sapling(n,0))]))
        add(f'outputs-{n}', 'output-count-boundary', envelope([pair(2, sapling(0, n))]))
    # Only large Action-count witnesses need higher byte budgets. These are
    # request allowances, not changes to the protocol or probe transport.
    large = dict(BUDGET, payload='600000', totalPayload='850000')
    for typ, name, seed, flags in ((3, 'orchard', 100, 3), (4, 'ironwood', 160, 7)):
        for n in (252, 253):
            add(f'{name}-actions-{n}', 'action-count-boundary',
                envelope([pair(typ, orchard(n, seed, flags))]), budget=large)
        for n in (27, 28):
            for suffix, delta in (('', 0), ('-short', -1), ('-long', 1)):
                add(f'{name}-proof-{n}{suffix}', 'proof-length-neighbor' if delta else 'proof-length-boundary',
                    envelope([pair(typ, orchard(n, seed, flags, proof_delta=delta))]))
        add(f'{name}-proof-28-wrapped', 'proof-length-wrapped',
            envelope([pair(typ, orchard(28, seed, flags, proof_delta=-65536))]))
    add('swapped-balances','owner',envelope([pair(3,orchard(2,31)),pair(4,orchard(2,151,7))],[(0,0,3),(3,0,-29),(4,0,19)], [('1','0','aabbcc')]))
    add('alternate-signers','owner',envelope([pair(3,(o[0],orchard(1,111)[1])),pair(4,orchard(2,151,7))],[(3,0,19),(4,0,-29)]))
    add('borrowed-count-auth','adversarial',envelope([pair(3,(o[0],orchard(2,111)[1]))]))
    one = sapling(1,0)
    add('missing-spend-proof','adversarial',envelope([pair(2,(one[0],one[1][:32]+one[1][224:]))]))
    add('missing-spend-signature','adversarial',envelope([pair(2,(one[0],one[1][:224]+one[1][290:]))]))
    add('surplus-proof','adversarial',envelope([pair(2,(one[0],one[1]+data(7,192)))]))
    add('surplus-signature','adversarial',envelope([pair(2,(one[0],one[1]+sig(7)))]))
    add('trailing-auth','adversarial',envelope([pair(2,(one[0],one[1]+b'\x00'))]))
    add('short-auth-adjacent','framing',envelope([pair(2,(one[0],one[1][:-1])),pair(3,o)]))
    for typ in (3,4):
        add(f'pool-{typ}-unknown-info','metadata',envelope([pair(typ,orchard(2,seed=30+typ,info=b'\x80\x01\xff'))]))
    e, a = orchard(2, 60)
    # Anchor and aggregate proof, then two deliberately different records.
    prefix = 32 + len(outer.compact(7264)) + 7264
    a = a[:prefix] + sig(80,b'\x01\xaa') + sig(81,b'\x02\xbb\xcc') + sig(82)
    add('different-records','metadata',envelope([pair(3,(e,a))]))
    add('opaque-with-known','opaque',envelope([pair(2,one),pair(3,(b'\xff\xff',b'\xfd'),8),pair(4,i)],[(3,8,-2)]))
    raw = b'\x11\x22' + allwire + b'\xff\x00'
    add('bounded-corrupt-outside','framing',raw,start=2,limit=len(allwire)+2)
    cross = envelope([pair(2,sapling(1,1)),pair(3,orchard(1))])
    add('cross-items-exact','budget',cross,budget=dict(BUDGET,items='3'))
    add('cross-items-short','budget',cross,budget=dict(BUDGET,items='2'))
    add('payload-budget-short','budget',cross,budget=dict(BUDGET,payload='100'))
    add('payload-budget-fit','budget',cross)
    # All three nonminimal forms, separately targeting each nested prefix.
    for width, tag in ((2,253),(4,254),(8,255)):
        nonminimal = bytes([tag]) + (1).to_bytes(width,'little')
        add(f'noncanonical-spends-{width+1}','compact',envelope([pair(2,(nonminimal+one[0][1:],one[1]))]))
        add(f'noncanonical-outputs-{width+1}','compact',envelope([pair(2,(b'\x00'+nonminimal+sapling(0,1)[0][2:],sapling(0,1)[1]))]))
        add(f'noncanonical-actions-{width+1}','compact',envelope([pair(3,(nonminimal+o[0][1:],o[1]))]))
        add(f'noncanonical-proof-{width+1}','compact',envelope([pair(3,(o[0],o[1][:32]+nonminimal+o[1][35:]))]))
        out = sapling(0,1)
        add(f'noncanonical-info-{width+1}','compact',envelope([pair(2,(out[0],out[1][:192]+nonminimal+out[1][193:]))]))
    # Deterministic Cartesian coverage, with advertised shapes in row metadata.
    for j in range(12):
        ns, no, na = j % 3, (j // 3) % 3, 1 + j % 2
        if ns + no == 0: no = 1
        typ = 3 + j % 2
        body = sapling(ns,no,20+j, b'\x02\xaa' if j % 3 == 0 else b'\x00')
        other = orchard(na,80+j, (j % 4) | (4 if typ == 4 and j % 3 == 0 else 0))
        add(f'generated-{j:02d}','generated',envelope([pair(2,body),pair(typ,other)], [(typ,0,(-1 if j % 2 else 1)*(j+1))]))
        rows[-1]['shape'].update(spends=ns, outputs=no, actions=na, pool=typ)
    return rows


def distributions(rows):
    generated = [r['shape'] for r in rows if r['family'] == 'generated']
    return {key: dict(sorted(Counter(str(row[key]) for row in generated).items())) for key in ('spends','outputs','actions','pool')}


def validate_inventory(rows):
    manifest = json.loads(REQUESTS.read_text())
    inventory = {r['id']: {'family': r['family'], 'hash': canonical_hash(r['request']), 'shape': r.get('shape')} for r in rows}
    if len(inventory) != len(rows) or inventory != manifest['requests'] or distributions(rows) != manifest['generatedDistribution']:
        raise ValueError('shielded request inventory mismatch')
    return {ident: row['hash'] for ident, row in inventory.items()}
