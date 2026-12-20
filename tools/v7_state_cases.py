"""Original-byte state candidates. Synthetic old authorizations are not proofs.

The caller supplies the existing native fixture factory and tree primitive oracle;
no private witnesses or observations are stored here. All hash words are wire hex.
"""
from copy import deepcopy

import mixed_block_cases as old
import typed_coin_cases as coin
import v6_reference as v6
import v7_authorization_cases as auth
import v7_block_cases as block
import v7_block_reference as blockref
import v7_reference as wire
import v7_transparent_cases as transparent

POOLS = ('sapling', 'orchard', 'ironwood')
# The orchard binding signature's scalar low byte is flipped after signing.
NATIVE_INVALID_CALLS = {'native-invalid-orchard-binding': ('orchard', 'binding', None)}
CONTINUATIONS = [('native-invalid-orchard-binding', 'native-orchard'),
                 ('native-valid-ineligible-orchard', 'ineligible-continuation'),
                 ('mixed-authorized-old', 'mixed-5-6-7')] + [
    ('capacity-' + p, 'capacity-continuation-' + p) for p in POOLS]
CONTEXT_FAILURES = (['balance-orchard-negative-balance', 'balance-zip219-deposit',
                     'offsetting-forbidden-deposit', 'old-duplicate-action',
                     'duplicate-across-formats', 'duplicate-coinbase-ordinary',
                     'old-anchor-current-spent', 'candidate-anchor-sapling',
                     'noncanonical-commitment-ironwood', 'unsupported-v4'] +
                    [prefix + p for p in POOLS for prefix in
                     ('anchor-missing-', 'anchor-wrong-owner-', 'parent-duplicate-',
                      'intermediate-anchor-', 'one-past-capacity-')])
CONTINUATIONS += [(ident, 'healthy-after-' + ident) for ident in CONTEXT_FAILURES]


def _rows(values):
    return [[x, x] for x in sorted(set(values), key=lambda x: int.from_bytes(bytes.fromhex(x), 'little'))]


def _pool(q, ordinal, typ):
    return auth._read_pool(q, ordinal, typ)


def _base_request(parent, txs, ident, trees, *, authorize=False):
    resolver = deepcopy(parent)
    resolver.pop('transactions')
    raw = bytearray(old._block(txs))
    cut = deepcopy(resolver['context'])
    raw[4:36] = bytes.fromhex(cut['parentId'])
    q = {'id': ident, 'job': 1, 'sourceHex': raw.hex(), 'start': 0, 'limit': len(raw),
         'countBudget': 1000, 'budget': 200000,
         'context': {'history': '13'*32, 'epoch': int(resolver['epoch']),
                     'mode': 'historyAuthorization', 'cut': cut}}
    block._set_roots(q)
    resolver.update(id=ident, job='1', budget=str(q['budget']))
    q['resolver'] = resolver
    balances = resolver['balances']
    pools = {}
    for i, name in enumerate(POOLS):
        tree = trees.empty(name)
        pools[name] = dict(tree, balance=balances[i+2], active=True,
                           anchors=_rows([tree['root']]), nullifiers=[])
    q['retained'] = {'height': int(cut['parent']), 'tip': cut['parentId'],
                     'history': bytes.fromhex(q['context']['history'])[::-1].hex(), 'transparent': balances[0],
                     'sprout': balances[1], 'deferred': balances[5],
                     'reserve': resolver['reserve'], 'pools': pools}
    q['authorize'] = authorize
    return q


def _source_bytes(parent):
    return [bytes.fromhex(t['source']['bytes']) for t in parent['transactions']]


def _reheader(q):
    plain = {k: v for k, v in q.items() if k not in ('resolver', 'retained', 'authorize')}
    block._set_roots(plain)
    q['sourceHex'] = plain['sourceHex']


def _replace(q, field, value):
    a, b = map(int, field[:2])
    raw = bytearray.fromhex(q['sourceHex'])
    data = bytes.fromhex(value)
    if len(data) != b-a:
        raise ValueError('replacement width')
    raw[a:b] = data
    q['sourceHex'] = raw.hex()
    _reheader(q)


def _block_pools(q):
    result = blockref.expected({k: v for k, v in q.items() if k not in ('retained', 'authorize')})
    if result.get('status') != 'ok':
        raise ValueError(result)
    return [o['shielded']['pools'] for o in result['occurrences'] if o['format'] == 'v7']


def _admit(q, parent):
    """Use anchors read from the original fixtures, not from the candidate result."""
    anchors = {name: [q['retained']['pools'][name]['root']] for name in POOLS}
    for i in range(len(parent['transactions'])):
        for typ, name in enumerate(POOLS, 2):
            p = _pool(parent, i, typ)
            if p['status'] == 'projected' and p['anchor'] is not None:
                anchors[name].append(p['anchor'][2])
    for name in POOLS:
        q['retained']['pools'][name]['anchors'] = _rows(anchors[name])


def _with_tree(q, name, tree):
    p = q['retained']['pools'][name]
    p.update(tree)
    p['anchors'] = _rows([*map(lambda row: row[0], p['anchors']), tree['root']])


def _legacy_tx(version, src, tag, epoch, *, actions=1, duplicate=False,
               source_nullifier=False, shared_nullifier=False):
    """V5/V6 source fields, copied from genuine effects, with synthetic auth."""
    s, o, i = (_pool(src, 1, t) for t in (2, 3, 4))
    def body(item):
        return b''.join(bytes.fromhex(f[2]) for f in item[1])
    c = coin._coin(60 + tag, 20)
    inp = coin._input(c)[:36] + b'\x00' + b'\xff'*4
    def fresh(item, domain):
        data = bytearray(body(item))
        if not source_nullifier:
            data[32:64] = (tag if shared_nullifier else 1000 * domain + tag).to_bytes(32, 'little')
        return bytes(data)
    first = fresh(o['actions'][0], 2)
    second = bytearray(first)
    if not duplicate:
        second[32:64] = (2000 + tag + 100).to_bytes(32, 'little')
    orchard_actions = [first] + ([bytes(second)] if actions == 2 else [])
    kw = dict(branch=epoch, lock_time=tag, expiry_height=500 + tag,
              inputs=[inp], outputs=[transparent.legacy(20, b'\x51')],
              spends=[fresh(s['spends'][0], 1)], sapling_outputs=[body(s['outputs'][0])],
              sapling_anchor=bytes.fromhex(s['anchor'][2]), spend_proofs=[bytes(192)],
              spend_signatures=[bytes(64)], output_proofs=[bytes(192)], sapling_binding=bytes(64),
              orchard_actions=orchard_actions, orchard_flags=0, orchard_proof=b'\x00')
    if version == 6:
        kw.update(ironwood_actions=[fresh(i['actions'][0], 3)], ironwood_flags=0, ironwood_proof=b'\x00')
    raw = bytearray(v6.v6_bytes(**kw))
    view = v6.parse_v6(bytes(raw), 0, len(raw))
    for pool, fixture_pool in (('orchard', o), ('ironwood', i)):
        if view[pool]['actions']:
            a, b = view[pool]['anchor']['location']
            raw[a:b] = bytes.fromhex(fixture_pool['anchor'][2])
    raw = bytes(raw)
    if version == 5:
        raw = bytes.fromhex('050000800a27a726') + raw[8:-1]
    return raw, c


def cases(fixture, trees):
    """Return (case id, family, runtime request); no expected candidate observations."""
    rows = []
    made = {}
    for label, names, cb in (
        ('sapling', {2: 'sapling'}, False), ('output', {2: 'output'}, False),
        ('orchard', {3: 'orchard'}, False), ('ironwood', {4: 'ironwood'}, False),
        ('three-pool', {2: 'sapling', 3: 'orchard', 4: 'ironwood'}, False),
        ('coinbase-ironwood', {4: 'coinbase'}, True)):
        parent, ordinal = auth._make(fixture, names, coinbase=cb)
        made[label] = parent
        ident = 'native-' + label
        q = _base_request(parent, _source_bytes(parent), ident, trees, authorize=True)
        _admit(q, parent)
        rows.append((ident, 'native-positive', q))

    # Change public balances and their transparent counterpart on the existing
    # raw fixtures. These are contextual-only, not valid-proof claims.
    for label, name, typ, amount in (
        ('sapling-positive-balance', 'sapling', 2, 1),
        ('orchard-positive-balance', 'orchard', 3, 1),
        ('ironwood-positive-balance', 'ironwood', 4, 1),
        ('ironwood-negative-balance', 'ironwood', 4, -1),
        ('orchard-negative-balance', 'orchard', 3, -1),
        ('zip219-deposit', 'sapling', 2, -1)):
        parent = deepcopy(made[name])
        source = parent['transactions'][1]['source']
        b = {k: parent['budget'] for k in ('perMap', 'entries', 'payload', 'totalPayload', 'items')}
        envelope = wire.observe({**source, 'op': 'exact', 'queries': [], 'budget': b})['value']
        effect = next(x[2] for x in envelope['effects'] if int(x[0]) == typ)
        signed = next(x[2] for x in envelope['auths'] if int(x[0]) == typ)
        materials = {typ: {'effect': effect, 'auth': signed, 'balance': 0}}
        legacy = coin._coin(9, 20)
        pq = coin._coin(12, 10, kind='pq', created=499, version=7)
        parent['balances'][2:5] = ['100', '100', '100']
        parent['transactions'][1]['source'] = auth._envelope(
            materials, legacy, pq, balance_override=(typ, amount))
        ident = 'balance-' + label
        q = _base_request(parent, _source_bytes(parent), ident, trees)
        _admit(q, parent)
        rows.append((ident, 'balance', q))

    def add(ident, family, original, edit=None):
        q = deepcopy(original)
        q['id'] = q['resolver']['id'] = ident
        if edit:
            edit(q)
        rows.append((ident, family, q))
        return q

    base = next(q for i, _, q in rows if i == 'native-three-pool')
    context = deepcopy(base); context['authorize'] = False
    add('context-three-pool', 'contextual', context)
    add('coinbase-ironwood-effects', 'coinbase-effects',
        next(q for i, _, q in rows if i == 'native-coinbase-ironwood'),
        lambda q: q.update(authorize=False))
    negative = next(q for i, _, q in rows if i == 'balance-zip219-deposit')
    def offsetting(q):
        observation = blockref.expected({k: v for k, v in q.items() if k not in ('retained', 'authorize')})
        txs = [bytes.fromhex(o['rawHex']) for o in observation['occurrences']]
        original = made['sapling']['transactions'][1]['source']
        budget = {k: '200000' for k in ('perMap', 'entries', 'payload', 'totalPayload', 'items')}
        envelope = wire.observe({**original, 'op': 'exact', 'queries': [], 'budget': budget})['value']
        effect = next(x[2] for x in envelope['effects'] if x[0] == '2')
        signed = next(x[2] for x in envelope['auths'] if x[0] == '2')
        legacy = coin._coin(31, 20)
        pq = coin._coin(32, 10, kind='pq', created=499, version=7)
        q['resolver']['entries'].extend([coin._entry(legacy), coin._entry(pq)])
        source = auth._envelope({2: {'effect': effect, 'auth': signed, 'balance': 0}},
                                legacy, pq, balance_override=(2, 1))
        txs.append(bytes.fromhex(source['bytes']))
        raw = bytearray(old._block(txs))
        raw[4:36] = bytes.fromhex(q['context']['cut']['parentId'])
        q['sourceHex'], q['limit'] = raw.hex(), len(raw)
        _reheader(q)
    add('offsetting-forbidden-deposit', 'balance', negative, offsetting)
    for name, typ in zip(POOLS, (2, 3, 4)):
        pool = next(p for ps in _block_pools(context) for p in ps
                    if p['type'] == str(typ) and p['status'] == 'projected')
        anchor = pool['anchor'][2]
        leaf = pool['outputs'][0][1][1][2] if typ == 2 else pool['actions'][0][1][3][2]
        def remove(q, name=name, anchor=anchor, leaf=leaf):
            p = q['retained']['pools'][name]
            if p['root'] == anchor:
                _with_tree(q, name, trees.append(name, trees.empty(name), [leaf]))
            p['anchors'] = [r for r in p['anchors'] if r[0] != anchor]
        add('anchor-missing-' + name, 'anchor', context, remove)
        def wrong(q, name=name, anchor=anchor, leaf=leaf):
            remove(q, name, anchor, leaf)
            other = POOLS[(POOLS.index(name)+1) % 3]
            p = q['retained']['pools'][other]
            p['anchors'] = _rows([*(r[0] for r in p['anchors']), anchor])
        add('anchor-wrong-owner-' + name, 'anchor', context, wrong)
        item = pool['spends'][0] if typ == 2 else pool['actions'][0]
        nf = item[1][1][2]
        add('parent-duplicate-' + name, 'duplicate', context,
            lambda q, name=name, nf=nf: q['retained']['pools'][name].update(nullifiers=_rows([nf])))
        add('parent-encoding-' + name, 'parent-encoding', context,
            lambda q, name=name: q['retained']['pools'][name].update(frontier='ff'))
        add('parent-count-' + name, 'parent-count', context,
            lambda q, name=name: q['retained']['pools'][name].update(count=1))
        add('parent-root-' + name, 'parent-root', context,
            lambda q, name=name: q['retained']['pools'][name].update(root='ff'*32))
        def full(q, name=name):
            _with_tree(q, name, trees.boundary(name, 1 << 32))
        failed = add('capacity-' + name, 'capacity', context, full)
        def continuation(q):
            raw = bytearray(old._block([_source_bytes(made['three-pool'])[0]]))
            raw[4:36] = bytes.fromhex(q['context']['cut']['parentId'])
            q['sourceHex'], q['limit'] = raw.hex(), len(raw)
            _reheader(q)
        add('capacity-continuation-' + name, 'continuation', failed, continuation)
        count = len(pool['outputs'] if typ == 2 else pool['actions'])
        def exact(q, name=name, count=count):
            _with_tree(q, name, trees.boundary(name, (1 << 32)-count))
        add('capacity-exact-' + name, 'capacity-exact', context, exact)
        add('one-past-capacity-' + name, 'capacity', context,
            lambda q: _with_tree(q, name, trees.boundary(name, (1 << 32) - count + 1)))

    orchard = next(q for i, _, q in rows if i == 'native-orchard')
    p = next(p for ps in _block_pools(orchard) for p in ps if p['type'] == '3' and p['status'] == 'projected')
    sig = p['binding']['signature']
    altered = bytearray.fromhex(sig[2])
    altered[32] ^= 1
    add('native-invalid-orchard-binding', 'native-invalid', orchard,
        lambda q: _replace(q, sig, altered.hex()))
    # Identical signed bytes with the actual proof anchor removed: verification is
    # unchanged, but admission must stop before any native call.
    def ineligible(q):
        pool = q['retained']['pools']['orchard']
        if pool['root'] == p['anchor'][2]:
            leaf = p['actions'][0][1][3][2]
            _with_tree(q, 'orchard', trees.append('orchard', trees.empty('orchard'), [leaf]))
        pool['anchors'] = [r for r in pool['anchors'] if r[0] != p['anchor'][2]]
    failed = add('native-valid-ineligible-orchard', 'anchor', orchard, ineligible)
    def ineligible_continuation(q):
        raw = bytearray(old._block([_source_bytes(made['orchard'])[0]]))
        raw[4:36] = bytes.fromhex(q['context']['cut']['parentId'])
        q['sourceHex'], q['limit'], q['authorize'] = raw.hex(), len(raw), False
        _reheader(q)
    add('ineligible-continuation', 'continuation', failed, ineligible_continuation)

    # Distinct old occurrences use the same source-authored public fields;
    # different parent coins, transaction versions and expiry words preserve IDs.
    src = made['three-pool']
    for versions in ((5,), (6,), (5, 6), (5, 6, 7), (5, 7, 6), (5, 7, 6, 7)):
        parent = deepcopy(src)
        txs = [_source_bytes(src)[0]]
        seen_v7 = False
        for n, version in enumerate(versions):
            if version == 7:
                if seen_v7:
                    extra_coin = coin._coin(90, 20)
                    parent['entries'].append(coin._entry(extra_coin))
                    source = coin._tx(ins=[coin._input(extra_coin)],
                                      outs=[transparent.legacy(20, b'\x51')])
                    txs.append(bytes.fromhex(auth._source(bytes.fromhex(source['bytes']))['bytes']))
                else:
                    txs.append(_source_bytes(src)[1])
                    seen_v7 = True
                continue
            tx, c = _legacy_tx(version, src, n + 1, int(parent['epoch']))
            txs.append(tx); parent['entries'].append(coin._entry(c))
        ident = 'mixed-' + '-'.join(map(str, versions))
        q = _base_request(parent, txs, ident, trees)
        _admit(q, src)
        rows.append((ident, 'old-source' if len(versions) == 1 else 'mixed-source', q))
    # Legacy-format coinbase and ordinary source rows, without a V7 occurrence.
    for versions in ((5,), (6,), (5, 6)):
        parent = deepcopy(src)
        parent['funding']['deposits'] = []
        cb_version = versions[0]
        cb_in = bytes(32) + b'\xff'*4 + b'\x03\x02\xf4\x01' + b'\xff'*4
        cb = v6.v6_bytes(branch=int(parent['epoch']), lock_time=0, expiry_height=0,
                         inputs=[cb_in], outputs=[transparent.legacy(10, b'\x51')])
        if cb_version == 5:
            cb = bytes.fromhex('050000800a27a726') + cb[8:-1]
        txs = [cb]
        for n, version in enumerate(versions):
            tx, c = _legacy_tx(version, src, n + 30, int(parent['epoch']))
            txs.append(tx)
            parent['entries'].append(coin._entry(c))
        ident = 'old-only-' + '-'.join(map(str, versions))
        q = _base_request(parent, txs, ident, trees)
        _admit(q, src)
        rows.append((ident, 'old-source', q))
    for duplicate in (False, True):
        parent = deepcopy(src)
        tx, c = _legacy_tx(6, src, 9, int(parent['epoch']), actions=2, duplicate=duplicate)
        parent['entries'].append(coin._entry(c))
        ident = 'old-duplicate-action' if duplicate else 'old-equal-leaves'
        q = _base_request(parent, [_source_bytes(src)[0], tx], ident, trees)
        _admit(q, src)
        rows.append((ident, 'duplicate' if duplicate else 'equal-leaves', q))
    for label, kwargs, include_v7 in (
        ('duplicate-across-formats', {'source_nullifier': True}, True),
        ('equal-nullifiers-across-pools', {'shared_nullifier': True}, False)):
        parent = deepcopy(src)
        tx, c = _legacy_tx(6, src, 20, int(parent['epoch']), **kwargs)
        parent['entries'].append(coin._entry(c))
        txs = [_source_bytes(src)[0], tx]
        if include_v7:
            txs.append(_source_bytes(src)[1])
        q = _base_request(parent, txs, label, trees)
        _admit(q, src)
        rows.append((label, 'duplicate' if include_v7 else 'cross-pool', q))
    mixed = next(q for i, _, q in rows if i == 'mixed-5-6-7')
    add('mixed-authorized-old', 'old-authorization', mixed, lambda q: q.update(authorize=True))
    for label, change in (
        ('height', lambda q: q['retained'].__setitem__('height', q['retained']['height'] + 1)),
        ('history', lambda q: q['retained'].__setitem__('history', 'fe'*32)),
        ('reserve', lambda q: q['retained'].__setitem__('reserve', str(int(q['retained']['reserve']) + 1))),
        ('balance', lambda q: q['retained']['pools']['sapling'].__setitem__('balance',
                             str(int(q['retained']['pools']['sapling']['balance']) + 1))),
        ('active', lambda q: q['retained']['pools']['ironwood'].__setitem__('active', False))):
        add('parent-disagreement-' + label, 'parent', context, change)
    def unrelated(q):
        for p in q['retained']['pools'].values():
            p['anchors'].append(['fd'*32, 'fc'*32])
            p['nullifiers'].append(['fb'*32, 'fa'*32])
            for field in ('anchors', 'nullifiers'):
                p[field].sort(key=lambda row: int.from_bytes(bytes.fromhex(row[0]), 'little'))
    add('unrelated-map-preserved', 'contextual', context, unrelated)
    sapling_pool = next(p for ps in _block_pools(context) for p in ps
                        if p['type'] == '2' and p['status'] == 'projected')
    leaves = [item[1][1][2] for item in sapling_pool['outputs']]
    final_root = trees.append('sapling', trees.empty('sapling'), leaves)['root']
    add('candidate-anchor-sapling', 'anchor', context,
        lambda q: _replace(q, sapling_pool['anchor'], final_root))
    def old_spent(q):
        p = q['retained']['pools']['sapling']
        anchor = sapling_pool['anchor'][2]
        if p['root'] == anchor:
            _with_tree(q, 'sapling', trees.append('sapling', trees.empty('sapling'), [leaves[0]]))
        p['anchors'] = _rows([*(r[0] for r in p['anchors']), anchor])
        p['nullifiers'] = _rows([sapling_pool['spends'][0][1][1][2]])
    add('old-anchor-current-spent', 'duplicate', context, old_spent)
    def prior_anchors(q):
        for name, typ in zip(POOLS, (2, 3, 4)):
            bundle = _pool(made['three-pool'], 1, typ)
            leaf = (bundle['outputs'][0][1][1] if typ == 2 else bundle['actions'][0][1][3])[2]
            _with_tree(q, name, trees.append(name, trees.empty(name), [leaf]))
    add('prior-anchors-three-pool', 'contextual', context, prior_anchors)
    iron_pool = next(p for ps in _block_pools(context) for p in ps
                     if p['type'] == '4' and p['status'] == 'projected')
    add('noncanonical-commitment-ironwood', 'commitment', context,
        lambda q: _replace(q, iron_pool['actions'][0][1][3], 'ff'*32))
    def unsupported(q):
        raw = bytearray(old._block([_source_bytes(made['three-pool'])[0], old._v4(5, 6)]))
        raw[4:36] = bytes.fromhex(q['context']['cut']['parentId'])
        q['sourceHex'], q['limit'] = raw.hex(), len(raw)
        _reheader(q)
    add('unsupported-v4', 'unsupported', context, unsupported)
    parent = deepcopy(made['ironwood'])
    parent['transactions'][0]['source'] = deepcopy(made['coinbase-ironwood']['transactions'][0]['source'])
    cb_pool = _pool(parent, 0, 4)
    ordinary_pool = _pool(parent, 1, 4)
    auth._replace(parent, 1, ordinary_pool['actions'][0][1][1], bytes.fromhex(cb_pool['actions'][0][1][1][2]))
    q = _base_request(parent, _source_bytes(parent), 'duplicate-coinbase-ordinary', trees)
    _admit(q, parent)
    rows.append(('duplicate-coinbase-ordinary', 'duplicate', q))
    parsed = _block_pools(mixed)
    for name, typ in zip(POOLS, (2, 3, 4)):
        v7pool = next(p for ps in parsed for p in ps
                      if p['type'] == str(typ) and p['status'] == 'projected')
        leaf = (v7pool['outputs'][0][1][1][2] if typ == 2
                else v7pool['actions'][0][1][3][2])
        root = trees.append(name, trees.empty(name), [leaf])['root']
        if root not in [r[0] for r in mixed['retained']['pools'][name]['anchors']]:
            add('intermediate-anchor-' + name, 'anchor', mixed,
                lambda q, field=v7pool['anchor'], root=root: _replace(q, field, root))
    for ident in CONTEXT_FAILURES:
        original = next(q for i, _, q in rows if i == ident)
        def healthy(q):
            raw = bytearray(old._block([_source_bytes(made['three-pool'])[0]]))
            raw[4:36] = bytes.fromhex(q['context']['cut']['parentId'])
            q['sourceHex'], q['limit'], q['authorize'] = raw.hex(), len(raw), False
            _reheader(q)
        add('healthy-after-' + ident, 'continuation', original, healthy)
    return rows
