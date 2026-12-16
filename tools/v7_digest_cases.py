"""Deterministic original-byte ZIP 248 digest qualification cases.

Data pattern and fixture seed are inherited from the independent V7 fixture
builders. No candidate executable or digest helper contributes expectations.
"""
from copy import deepcopy

import v7_reference as outer
import v7_transparent_cases as tr
import v7_shielded_cases as sh

SEED = 41


def cases():
    rows = []
    def add(family, ident, raw, *, op='roots', coins=None, **changes):
        request = {'id': ident, 'job': 17, 'occurrence': 23, 'source': raw.hex(),
                   'start': 0, 'limit': len(raw), 'branch': None, 'budget': 200000,
                   'op': op, 'route': 'pure', 'coins': coins, 'site': None,
                   'signature': None, 'fault': None}
        request.update(changes)
        rows.append((family, request))
        return request
    def envelope(effects=(), auths=(), deltas=(), header=None):
        return outer.encode({'header': header or sh.HEADER, 'deltas': [list(map(str, x)) for x in deltas],
                             'effects': [[str(t), str(v), b.hex()] for t,v,b in effects],
                             'auths': [[str(t), str(v), b.hex()] for t,v,b in auths]})
    def coin(seed, index, value, script=b''):
        return {'hash': tr.data(seed, 32).hex(), 'index': index, 'value': value, 'script': script.hex()}
    def pqcoin(seed, index, value, fmt, scheme, commitment):
        return {'hash': tr.data(seed, 32).hex(), 'index': index, 'value': value,
                'format': fmt, 'scheme': scheme, 'commitment': commitment.hex()}
    def ctx(legacy=(), pq=(), occurrence=23):
        return {'occurrence': occurrence, 'legacy': list(legacy), 'pq': list(pq)}
    empty = envelope()
    add('roots', 'empty-roots', empty)
    add('roots', 'empty-contextual', empty, branch=int(sh.HEADER[2]), route='concrete')
    # Same exact input as the downstream fallible exchange, for comparison
    # against both the ordinary checked route and the independent reader.
    add('roots', 'provider-roots', envelope(header=sh.HEADER[:2]+['1','0']),
        job=2, occurrence=9, budget=20000, branch=1, route='staged')
    add('roots', 'wrong-branch', empty, branch=1)
    zero_branch = envelope(header=sh.HEADER[:2]+['0',sh.HEADER[3]])
    add('roots', 'zero-branch-raw', zero_branch)
    add('roots', 'zero-branch-contextual', zero_branch, branch=0)
    add('roots', 'wrong-version', b'\x08'+empty[1:])
    add('roots', 'wrong-group', empty[:4]+b'\0\0\0\0'+empty[8:])
    add('source', 'bounded-slice', b'lead'+empty+b'tail', start=4, limit=4+len(empty))
    add('source', 'trailing-bytes', empty+b'!')
    add('source', 'truncated', empty[:-1])
    add('source', 'budget-refused', empty, budget=4)
    add('source', 'bounds-and-budget', empty, limit=len(empty)+1, budget=0)
    add('source', 'bounds-only', empty, limit=len(empty)+1)
    add('source', 'budget-only', empty, budget=0)
    add('deltas', 'delta-boundaries', envelope(deltas=[(5,0,-(1<<63)), (6,0,(1<<63)-1), (253,7,-1), (254,1,17)]))
    add('deltas', 'delta-positive', envelope(deltas=[(5,0,9), (6,0,12)]))
    add('deltas', 'delta-absent', empty)
    encoded_zero = bytearray(envelope(deltas=[(5,0,1)])); encoded_zero[19:27] = b'\0'*8
    add('deltas', 'delta-zero-noncanonical', bytes(encoded_zero))
    add('unsupported', 'unknown-effect', envelope(effects=[(253,7,b'opaque')]))
    add('unsupported', 'unknown-variant', envelope(effects=[(0,1,b'opaque')]))
    raw_cb = le32(3)+le64(50)+bytes(3)
    add('unsupported', 'unknown-auth-algorithm', envelope(effects=[(1,0,raw_cb)], auths=[(1,0,b'auth')]))

    l0, l1 = tr.inp(11, 99), tr.inp(12, 3)
    p0, p1 = tr.inp(21, 88), tr.inp(22, 4)
    legacy_coins = [coin(11,99,-2,b'\xa9\x14'+bytes(range(20))+b'\x87'), coin(12,3,7,b'\x51')]
    pq_coins = [pqcoin(21,88,9,0,1,tr.data(70,32)), pqcoin(22,4,-3,2,7,tr.data(71,32))]
    legacy_auth = tr.record(script=b'legacy-a')+tr.record(script=b'legacy-b')
    pq_auth = tr.record(script=b'pq-a')+tr.record(script=b'pq-b')
    legacy_raw = envelope(effects=[(0,0,tr.payload([l0,l1],[tr.legacy(8,b'\x51')],lock=123))], auths=[(0,0,legacy_auth)])
    pq_raw = envelope(effects=[(0,0,tr.payload(pins=[p0,p1],pouts=[tr.pq(5)],lock=456))], auths=[(0,0,pq_auth)])
    out_raw = envelope(effects=[(0,0,tr.payload(outs=[tr.legacy(-4,b'\x52')],pouts=[tr.pq(6)]))])
    add('transparent', 'legacy-all', legacy_raw, op='all', coins=ctx(legacy_coins))
    add('transparent', 'pq-all', pq_raw, op='all', coins=ctx(pq=pq_coins))
    add('transparent', 'outputs-only', out_raw, op='all', coins=ctx())
    mixed_effect = tr.payload([l0,l1], [tr.legacy(4,b'\x51')], [p0,p1], [tr.pq(6)], lock=0x10203040)
    sap_e, sap_a = sh.sapling(2,2,SEED)
    orc_e, orc_a = sh.orchard(2,SEED+20,flags=0)
    irn_e, irn_a = sh.orchard(2,SEED+20,flags=0)
    effects = [(0,0,mixed_effect),(2,0,sap_e),(3,0,orc_e),(4,0,irn_e)]
    auths = [(0,0,legacy_auth+pq_auth),(2,0,sap_a),(3,0,orc_a),(4,0,irn_a)]
    mixed = envelope(effects, auths, [(2,0,-9),(5,0,7),(6,0,2)])
    allcoins = ctx(legacy_coins,pq_coins)
    base = add('mixed', 'mixed-all', mixed, op='all', coins=allcoins, route='staged')
    add('mixed', 'mixed-pure', mixed, op='all', coins=allcoins)
    add('mixed', 'mixed-concrete', mixed, op='all', coins=allcoins, route='concrete')
    other_e, other_a = sh.orchard(2,SEED+40,flags=3)
    distinct_effects = effects[:3]+[(4,0,other_e)]
    distinct_auths = auths[:3]+[(4,0,other_a)]
    add('mixed', 'mixed-distinct-pools', envelope(distinct_effects,distinct_auths,[(2,0,-9),(5,0,7),(6,0,2)]), op='all', coins=allcoins)
    changed_auths = list(auths)
    changed_auths[1] = (2,0,bytes([sap_a[0] ^ 1])+sap_a[1:])
    add('noninterference', 'changed-sapling-anchor', envelope(effects,changed_auths,[(2,0,-9),(5,0,7),(6,0,2)]), op='all', coins=allcoins)
    changed_auths = list(auths)
    changed_auths[2] = (3,0,orc_a[:35]+bytes([orc_a[35] ^ 1])+orc_a[36:])
    add('noninterference', 'changed-orchard-proof', envelope(effects,changed_auths,[(2,0,-9),(5,0,7),(6,0,2)]), op='all', coins=allcoins)
    changed_effects = list(effects)
    changed_effects[0] = (0,0,mixed_effect[:-4]+bytes([0x11,0x22,0x33,0x44]))
    add('effects', 'changed-locktime', envelope(changed_effects,auths,[(2,0,-9),(5,0,7),(6,0,2)]), op='all', coins=allcoins)
    add('association', 'duplicate-occurrence', mixed, op='all', coins=ctx(legacy_coins,pq_coins,24), occurrence=24)
    add('association', 'wrong-occurrence', mixed, op='all', coins=allcoins, occurrence=24)
    swapped = deepcopy(allcoins); swapped['legacy'].reverse()
    add('association', 'reordered-coins', mixed, op='all', coins=swapped)
    extra = deepcopy(allcoins); extra['pq'].append(extra['pq'][0])
    add('association', 'extra-coin', mixed, op='all', coins=extra)
    missing = deepcopy(allcoins); missing['legacy'].pop()
    add('association', 'missing-coin', mixed, op='all', coins=missing)
    wrong_kind = deepcopy(allcoins)
    wrong_kind['legacy'][0]['hash'], wrong_kind['pq'][0]['hash'] = wrong_kind['pq'][0]['hash'], wrong_kind['legacy'][0]['hash']
    wrong_kind['legacy'][0]['index'], wrong_kind['pq'][0]['index'] = wrong_kind['pq'][0]['index'], wrong_kind['legacy'][0]['index']
    add('association', 'wrong-kind-outpoint', mixed, op='all', coins=wrong_kind)
    wrong_width = deepcopy(allcoins); wrong_width['pq'][0]['commitment'] = 'ab'*31
    add('association', 'wrong-pq-width', mixed, op='all', coins=wrong_width)
    changed = deepcopy(allcoins); changed['legacy'][0]['value'] += 1; changed['legacy'][1]['value'] -= 1
    add('spent', 'same-total-changed-values', mixed, op='all', coins=changed)
    changed = deepcopy(allcoins); changed['legacy'][0]['script'] = '51'
    add('spent', 'changed-script', mixed, op='all', coins=changed)
    changed = deepcopy(allcoins); changed['pq'][0]['commitment'] = 'ab'*32
    add('spent', 'changed-pq-commitment', mixed, op='all', coins=changed)
    extremes = deepcopy(allcoins)
    extremes['legacy'][0]['value'] = -(1<<63)
    extremes['legacy'][1]['value'] = (1<<63)-1
    extremes['pq'][0]['value'] = -(1<<63)
    extremes['pq'][1]['value'] = (1<<63)-1
    add('spent', 'spent-int64-boundaries', mixed, op='all', coins=extremes)
    underflow = deepcopy(allcoins); underflow['legacy'][0]['value'] = -(1<<63)-1
    add('spent', 'spent-int64-underflow', mixed, op='all', coins=underflow)
    overflow = deepcopy(allcoins); overflow['pq'][0]['value'] = 1<<63
    add('spent', 'spent-int64-overflow', mixed, op='all', coins=overflow)
    changed = deepcopy(allcoins); changed['legacy'][0]['script'] = '51'*253
    add('spent', 'long-legacy-script', mixed, op='all', coins=changed)
    add('spent', 'hash-budget-refused', legacy_raw, op='all', coins=ctx([dict(legacy_coins[0], script='51'*500),legacy_coins[1]]), budget=len(legacy_raw))
    for typ,kind,index in [(0,'legacy',1),(0,'pq',0),(0,'pq',1),(2,'spend',1),(2,'binding',None),(3,'action',1),(3,'binding',None),(4,'action',1),(4,'binding',None)]:
        site = {'type':typ,'variant':0,'kind':kind,'index':index}
        add('site', 'site-%s-%s-%s' % (typ,kind,'binding' if index is None else index), mixed, op='one', coins=allcoins, site=site)
    badsite = {'type':3,'variant':0,'kind':'action','index':9}
    add('site', 'missing-site', mixed, op='one', coins=allcoins, site=badsite)
    for name, bad in [
        ('wrong-type', {'type':1,'variant':0,'kind':'legacy','index':0}),
        ('wrong-variant', {'type':0,'variant':1,'kind':'legacy','index':0}),
        ('wrong-kind', {'type':2,'variant':0,'kind':'action','index':0}),
    ]:
        add('site', 'site-'+name, mixed, op='one', coins=allcoins, site=bad)
    site = {'type':0,'variant':0,'kind':'legacy','index':0}
    for name, signature in [('empty',''),('good','3001'),('bad','3002')]:
        add('demand', 'demand-'+name, mixed, op='demand', coins=allcoins, site=site, signature=signature)
    add('demand', 'demand-nonlegacy', mixed, op='demand', coins=allcoins,
        site={'type':2,'variant':0,'kind':'spend','index':0}, signature='3001')
    for ns,no,name in [(1,0,'spend-only'),(0,1,'output-only'),(2,1,'mixed')]:
        e,a = sh.sapling(ns,no,SEED)
        raw = envelope([(2,0,e)],[(2,0,a)])
        add('sapling', 'sapling-'+name, raw, op='all', coins=ctx())
    for typ in (3,4):
        e,a = sh.orchard(1,SEED,flags=0)
        add('protocol', 'pool-%s-disabled' % typ, envelope([(typ,0,e)],[(typ,0,a)]), op='all', coins=ctx())
    unknown_auth = tr.record(b'\x01\x12',b'opaque')
    unknown = envelope([(0,0,tr.payload([l0],lock=7))],[(0,0,unknown_auth)])
    add('metadata', 'unknown-metadata-roots', unknown)
    add('metadata', 'unknown-metadata-sign', unknown, op='all', coins=ctx(legacy_coins[:1]))
    mixed_info_auth = tr.record(b'\x01\x12',b'first') + tr.record(b'\0',b'second')
    mixed_info = envelope([(0,0,tr.payload([l0,l1],lock=7))],[(0,0,mixed_info_auth)])
    add('metadata', 'mixed-metadata-roots', mixed_info)
    add('metadata', 'mixed-metadata-all', mixed_info, op='all', coins=ctx(legacy_coins))
    add('metadata', 'mixed-metadata-select-supported', mixed_info, op='one', coins=ctx(legacy_coins),
        site={'type':0,'variant':0,'kind':'legacy','index':1})
    long_unknown = envelope([(0,0,tr.payload([l0],lock=7))],[(0,0,tr.record(bytes([1])+bytes([18])*252,b''))])
    add('metadata', 'long-unknown-metadata', long_unknown)
    malformed = envelope([(0,0,tr.payload([l0],lock=7))],[(0,0,tr.record(b'\0\x01',b''))])
    add('metadata', 'bad-zero-metadata', malformed)
    missing_info = envelope([(0,0,tr.payload([l0],lock=7))],[(0,0,tr.record(b'',b''))])
    add('metadata', 'missing-metadata', missing_info)
    add('source', 'missing-transparent-auth', envelope([(0,0,tr.payload([l0],lock=7))]))
    invalid_flag_e, invalid_flag_a = sh.orchard(1,SEED,flags=8)
    add('source', 'invalid-orchard-flags', envelope([(3,0,invalid_flag_e)],[(3,0,invalid_flag_a)]))
    cb = (le32(42)+le64((1<<64)-1)+outer.compact(2)+outer.compact(1)+le64(8)+outer.compact(253)+le64(9)+
          outer.compact(3)+b'abc'+outer.compact(2)+b'\x01\x02\x03\x04'+bytes(range(16)))
    add('coinbase', 'coinbase-raw-counts', envelope([(1,0,cb)]))
    cb_plain = raw_cb
    add('coinbase', 'coinbase-empty-internals', envelope([(1,0,cb_plain)]))
    add('coinbase', 'coinbase-plain-all', envelope([(1,0,cb_plain)]), op='all', coins=ctx())
    cb_sap_e, cb_sap_a = sh.sapling(0,1,SEED+7)
    cb_orc_e, cb_orc_a = sh.orchard(1,SEED+8,flags=2)
    add('coinbase', 'coinbase-shielded-signing', envelope(
        [(1,0,cb_plain),(2,0,cb_sap_e),(3,0,cb_orc_e)], [(2,0,cb_sap_a),(3,0,cb_orc_a)]),
        op='all', coins=ctx())
    duplicate_e, duplicate_a = sh.orchard(2,SEED,flags=3,duplicate=True)
    add('association', 'duplicate-actions', envelope([(3,0,duplicate_e)],[(3,0,duplicate_a)]), op='all', coins=ctx())
    original = {q['id']: q for _, q in rows}
    for label, source in [('roots', 'empty-roots'), ('zero', 'coinbase-plain-all'),
                          ('one', 'site-2-binding-binding')]:
        for fault in ('swap', 'omit', 'extra', 'signing'):
            rows.append(('fault', dict(original[source], id=f'fault-{label}-{fault}',
                                       route='staged', fault=fault)))
    for source in ('budget-only', 'unknown-effect'):
        rows.append(('fault', dict(original[source], id='fault-'+source,
                                   route='staged', fault='transport')))
    for fault in ('swap','omit','extra','width','job','occurrence','version','role','signing','input','person','transport'):
        add('fault', 'fault-'+fault, mixed, op='all', coins=allcoins, route='staged', fault=fault)
    # Repeat one associated input, authorization and coin in the component,
    # not in a purported network transaction or a 65537-signature hash plan.
    for kind in ('legacy', 'pq'):
        seed = original[kind+'-all']
        for label, index, count in [('65535', 65535, 65537), ('65536', 65536, 65537),
                                    ('missing', 65536, 65536), ('unassociated', 65535, 65537)]:
            component = dict(seed, id=f'{kind}-context-{label}', op='transparent-index',
                             kind=kind, index=index, count=count)
            if label == 'unassociated':
                component['coins'] = deepcopy(seed['coins'])
                component['coins'][kind][0]['index'] += 1
            rows.append(('transparent-index', component))
    for n in (0,1,255,256,65535,65536):
        rows.append(('index', {'id':'index-%s'%n, 'op':'index', 'index':n}))
    return rows


def le32(n):
    return n.to_bytes(4, 'little')


def le64(n):
    return n.to_bytes(8, 'little')
