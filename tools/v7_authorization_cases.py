"""Genuine fixture-driven V7 cases; all expectations precede native verification."""
from copy import deepcopy

import fees_cases
import typed_coin_cases as tc
import typed_coin_reference as coinref
import v7_authorization_reference as ref
import v7_reference as wire
import v7_shielded_reference as shielded
import v7_transparent_cases as tr

EPOCH = str(0x42e13092)


def _source(raw):
    return tc._source(raw[:8] + int(EPOCH).to_bytes(4, 'little') + raw[12:])


def _base():
    q = tc._request()
    q['epoch'] = EPOCH
    source = q['transactions'][0]['source']
    q['transactions'][0]['source'] = _source(bytes.fromhex(source['bytes']))
    return q


def _read_pool(q, ordinal, typ):
    source = q['transactions'][ordinal]['source']
    b = {k: q['budget'] for k in ('perMap', 'entries', 'payload', 'totalPayload', 'items')}
    result = shielded.observe({**source, 'budget': b})
    if 'error' in result:
        raise ValueError(result)
    return next(p for p in result['pools'] if int(p['type']) == typ)


def _replace(q, ordinal, span, data):
    source = q['transactions'][ordinal]['source']
    raw = bytes.fromhex(source['bytes']); a, b = map(int, span[:2])
    if len(data) != b-a:
        raise ValueError('replacement must preserve source intervals')
    source['bytes'] = (raw[:a] + data + raw[b:]).hex()


def _splice_auth(q, ordinal, typ, field, replacement):
    source = q['transactions'][ordinal]['source']
    b = {k: q['budget'] for k in ('perMap', 'entries', 'payload', 'totalPayload', 'items')}
    env = wire.observe({**source, 'op': 'exact', 'queries': [], 'budget': b})
    entries = env['value']['auths']
    index = next(i for i, x in enumerate(entries) if int(x[0]) == typ)
    start = int(env['maps'][2]['records'][index]['payloadSpan'][0])
    a, z = (int(x) - start for x in field[:2])
    payload = bytes.fromhex(entries[index][2])
    entries[index][2] = (payload[:a] + replacement + payload[z:]).hex()
    q['transactions'][ordinal]['source'] = _source(wire.encode(env['value']))


def _envelope(fixtures, legacy, pq, *, coinbase=False, balance_override=None, height=500):
    effects, auths, deltas = [], [], []
    if coinbase:
        effects.append(('1', '0', fees_cases.cb(height, 10, ((0, 2),)).hex()))
        deltas.append(('1', '0', '8'))
        effect = tr.payload(outs=[tr.legacy(3, b'\x51')])
        delta = -3
    else:
        total = sum(balance_override[1] if balance_override and typ == balance_override[0]
                    else value['balance'] for typ, value in fixtures.items())
        effect = tr.payload(ins=[tc._input(legacy)], pins=[tc._input(pq)],
                            outs=[tr.legacy(15 + total, b'\x51')], pouts=[tr.pq(15)])
        delta = -total if total else None
    for typ, value in fixtures.items():
        effects.append((str(typ), '0', value['effect']))
        auths.append((str(typ), '0', value['auth']))
        balance = balance_override[1] if balance_override and typ == balance_override[0] else value['balance']
        if balance:
            deltas.append((str(typ), '0', str(balance)))
    return _source(tr.envelope(effect, None if coinbase else tr.record()*2, delta,
                               extra_effects=effects, extra_auths=auths, extra_deltas=deltas))


def _make(fixture, names, *, coinbase=False, stale=False, binding_index_zero=False,
          balance_override=None, flags_only=False, height=500):
    q = _base()
    if any('positive-balance' in name or 'negative-balance' in name for name in names.values()):
        q['balances'][2:5] = ['100', '100', '100']
    if balance_override:
        q['balances'][balance_override[0]] = '100'
    q['context'].update(parent=str(height - 1), height=str(height))
    q['funding']['cut'] = deepcopy(q['context'])
    legacy = tc._coin(9, 20)
    pq = tc._coin(12, 10, kind='pq', created=499, version=7)
    q['entries'] = [] if coinbase else [tc._entry(legacy), tc._entry(pq)]
    unsigned = {typ: fixture(name, []) for typ, name in names.items()}
    if flags_only:
        for value in unsigned.values():
            effect = bytearray.fromhex(value['effect'])
            effect[-1] ^= 2
            value['effect'] = effect.hex()
    ordinal = 0 if coinbase else 1
    source = _envelope(unsigned, legacy, pq, coinbase=coinbase, balance_override=balance_override, height=height)
    if coinbase:
        q['transactions'][0]['source'] = source
    else:
        tc._add(q, source)
    inventory = ref.inventory(q, ordinal)
    signed = {}
    for plan in inventory:
        typ = {'sapling': 2, 'orchard': 3, 'ironwood': 4}[plan['pool']]
        b = plan['bundle']
        sites = b.get('spends', b.get('actions', []))
        messages = [x['auth']['message'] for x in sites] + [b['binding']['message']]
        if len(set(messages)) != len(messages):
            raise ValueError('fixture signing sites must have distinct messages')
        if stale:
            messages = [messages[0]] * len(messages)
        elif binding_index_zero:
            messages[-1] = messages[0]
        signed[typ] = fixture(names[typ], messages)
        if flags_only:
            effect = bytearray.fromhex(signed[typ]['effect'])
            effect[-1] ^= 2
            signed[typ]['effect'] = effect.hex()
        if signed[typ]['effect'] != unsigned[typ]['effect'] or signed[typ]['balance'] != unsigned[typ]['balance']:
            raise ValueError('fixture changed effects or balance when signing')
    q['transactions'][ordinal]['source'] = _envelope(signed, legacy, pq, coinbase=coinbase,
                                                       balance_override=balance_override, height=height)
    signed_inventory = ref.inventory(q, ordinal)
    for before, after in zip(inventory, signed_inventory, strict=True):
        if [c['args'] for c in before['calls'] if c['args']['kind'] == 'proof'] != [
                c['args'] for c in after['calls'] if c['args']['kind'] == 'proof']:
            raise ValueError('fixture changed proof inputs when signing')
    return q, ordinal


def cases(fixture):
    rows = []
    def add(ident, q, ordinal, classification='positive', rejected=(), native=True, error=None):
        q = deepcopy(q); q['id'] = ident
        normalized = deepcopy(q)
        for tx in normalized['transactions']:
            tx['selection'] = None
        expected = coinref.expected(normalized)
        if classification in ('positive', 'crypto') and 'error' in expected:
            raise ValueError(ident + ': unexpected typed-coin rejection: ' + expected['error'])
        plans = ref.inventory(q, ordinal) if native else []
        for p in plans:
            for call in p['calls']:
                if (p['pool'], call['role'], call['index']) in rejected:
                    call['accepted'] = False
        row = {'id': ident, 'request': q, 'expected': expected, 'native': plans,
               'classification': classification}
        if error is not None:
            row['error'] = error
        rows.append(row)
    empty = _base()
    add('absent-bundles', empty, 0)
    made = {}
    for label, names, cb in (
        ('sapling', {2: 'sapling'}, False), ('output-only', {2: 'output'}, False),
        ('orchard', {3: 'orchard'}, False), ('ironwood', {4: 'ironwood'}, False),
        ('three-pool', {2: 'sapling', 3: 'orchard', 4: 'ironwood'}, False),
        ('coinbase-ironwood', {4: 'coinbase'}, True)):
        q, ordinal = _make(fixture, names, coinbase=cb)
        made[label] = (q, ordinal)
        add(label, q, ordinal)
    for label, names in (
        ('sapling-positive-balance', {2: 'sapling-positive-balance'}),
        ('orchard-positive-balance', {3: 'orchard-positive-balance'}),
        ('ironwood-positive-balance', {4: 'ironwood-positive-balance'}),
        ('ironwood-negative-balance', {4: 'ironwood-negative-balance'}),
        ('three-pool-nonzero', {2: 'sapling-positive-balance',
                                3: 'orchard-positive-balance',
                                4: 'ironwood-negative-balance'}),
    ):
        q, ordinal = _make(fixture, names)
        add(label, q, ordinal)
    # ZIP 2006 forbids negative Orchard value balance from NU6.3 onward.
    q, ordinal = _make(fixture, {3: 'orchard-negative-balance'})
    add('orchard-negative-balance', q, ordinal, 'policy', native=False, error='bundleRange')
    for name, typ in (('orchard', 3), ('ironwood', 4)):
        q, ordinal = _make(fixture, {typ: name}, flags_only=True)
        add(name + '-proof-flags-only', q, ordinal, 'crypto',
            [(name, 'aggregateProof', None)])
    # Pre-activation is a deployment refusal, before any native observations.
    for height in (481, 482):
        q, ordinal = _make(fixture, {4: 'coinbase'}, coinbase=True, height=height)
        add('activation-height-' + str(height), q, ordinal)
        if height == 481:
            pre, pre_ordinal = _make(fixture, {4: 'coinbase'}, coinbase=True, height=480)
            add('activation-height-480', pre, pre_ordinal, 'policy', native=False, error='inactive')
            forged = deepcopy(q)
            forged['context']['height'] = '482'
            forged['funding']['cut'] = deepcopy(forged['context'])
            add('activation-height-parent-disagreement', forged, ordinal, 'policy',
                native=False, error='unresolvedCandidate')
    # Same proof, keys, root and effect bytes; only the V7 pool domain changes.
    equal, pos = _make(fixture, {3: 'orchard', 4: 'orchard'})
    add('equal-pool-inputs', equal, pos)
    left, right = (_read_pool(equal, pos, t) for t in (3, 4))
    crossed = deepcopy(equal)
    for a, b in zip(left['signatures'], right['signatures'], strict=True):
        _replace(crossed, pos, a['signature'], bytes.fromhex(b['signature'][2]))
        _replace(crossed, pos, b['signature'], bytes.fromhex(a['signature'][2]))
    add('equal-key-cross-pool-exchange', crossed, pos, 'crypto',
        [(pool, 'actionSignature', i) for pool in ('orchard', 'ironwood') for i in range(2)])
    q, n = made['three-pool']
    window = deepcopy(q)
    interval = window['transactions'][n]['source']
    interval.update(bytes='aabb' + interval['bytes'] + 'cc', start='2', limit=str(2 + int(interval['limit'])))
    add('nonzero-owner-interval', window, n)
    multiple = deepcopy(q)
    multiple['transactions'][0] = deepcopy(made['coinbase-ironwood'][0]['transactions'][0])
    add('multi-occurrence', multiple, n)
    rows[-1]['native'] = ref.inventory(multiple, 0) + rows[-1]['native']
    selected = deepcopy(q)
    selected['transactions'][n]['selection'] = {'type': 3, 'variant': 0, 'kind': 'action', 'index': 0}
    add('selection-does-not-suppress-coverage', selected, n)
    reordered = deepcopy(q)
    reordered['entries'].reverse()
    add('parent-entries-not-spend-order', reordered, n)
    wrong_epoch = deepcopy(q)
    wrong_epoch['epoch'] = '1'
    add('wrong-epoch', wrong_epoch, n, 'policy', native=False, error='epoch')
    wrong_branch = deepcopy(q)
    src = wrong_branch['transactions'][n]['source']
    raw = bytes.fromhex(src['bytes'])
    src['bytes'] = (raw[:8] + (0x37a5165b).to_bytes(4, 'little') + raw[12:]).hex()
    add('original-branch-wrong', wrong_branch, n, 'policy', native=False)
    # ZIP 219 excludes a negative Sapling value balance, including an
    # otherwise structurally complete output-only bundle.
    zip219, zn = made['output-only']
    zip219 = deepcopy(zip219)
    src = zip219['transactions'][zn]['source']
    budgets = {k: zip219['budget'] for k in ('perMap', 'entries', 'payload', 'totalPayload', 'items')}
    env = wire.observe({**src, 'op': 'exact', 'queries': [], 'budget': budgets})
    legacy = next(e['coin'] for e in zip219['entries'] if e['coin']['kind'] == 'legacy')
    pq = next(e['coin'] for e in zip219['entries'] if e['coin']['kind'] == 'pq')
    transparent = next(x for x in env['value']['effects'] if x[0] == '0')
    transparent[2] = tr.payload(ins=[tc._input(legacy)], pins=[tc._input(pq)],
                                outs=[tr.legacy(14, b'\x51')], pouts=[tr.pq(15)]).hex()
    env['value']['deltas'].extend([['0', '0', '1'], ['2', '0', '-1']])
    env['value']['deltas'].sort(key=lambda row: int(row[0]))
    zip219['transactions'][zn]['source'] = _source(wire.encode(env['value']))
    add('sapling-zip219-negative', zip219, zn, 'policy', native=False)
    # This is deliberately an Orchard, not Ironwood, coinbase: disabled
    # spends alone do not authorize Orchard coinbase use.
    orchard_cb = _base()
    src = made['orchard'][0]['transactions'][1]['source']
    env = wire.observe({**src, 'op': 'exact', 'queries': [], 'budget': budgets})
    effect = bytes.fromhex(next(x[2] for x in env['value']['effects'] if x[0] == '3'))
    effect = effect[:-1] + bytes([effect[-1] & ~1])
    auth = next(x[2] for x in env['value']['auths'] if x[0] == '3')
    orchard_cb['transactions'][0]['source'] = _source(tr.envelope(
        tr.payload(outs=[tr.legacy(8, b'\x51')]), delta=-8,
        extra_effects=[('1', '0', fees_cases.cb(500, 10, ((0, 2),)).hex()),
                       ('3', '0', effect.hex())],
        extra_auths=[('3', '0', auth)], extra_deltas=[('1', '0', '8')]))
    add('orchard-coinbase-forbidden', orchard_cb, 0, 'policy', native=False,
        error='coinbaseShielded')
    for typ, name, role in ((2, 'sapling', 'spendSignature'), (3, 'orchard', 'actionSignature'), (4, 'ironwood', 'actionSignature')):
        q, n = made[name]; pool = _read_pool(q, n, typ)
        changed = deepcopy(q); s = pool['signatures'][1]['signature']; raw = bytearray.fromhex(s[2]); raw[0] ^= 1
        _replace(changed, n, s, raw)
        add(name+'-late-signature-failure', changed, n, 'crypto', [(name, role, 1)])
        exchanged = deepcopy(q); a, b = (s['signature'] for s in pool['signatures'][:2])
        _replace(exchanged, n, a, bytes.fromhex(b[2])); _replace(exchanged, n, b, bytes.fromhex(a[2]))
        add(name+'-exchange-signatures', exchanged, n, 'crypto', [(name, role, 0), (name, role, 1)])
        stale, sn = _make(fixture, {typ: name}, stale=True)
        add(name+'-stale-common-message', stale, sn, 'crypto', [(name, role, 1), (name, 'binding', None)])
        binding, bn = _make(fixture, {typ: name}, binding_index_zero=True)
        add(name+'-binding-index-zero-message', binding, bn, 'crypto', [(name, 'binding', None)])
        rebalanced, rn = _make(fixture, {typ: name}, balance_override=(typ, 1))
        add(name+'-rebalanced-wrong-binding-key', rebalanced, rn, 'crypto', [(name, 'binding', None)])
    q, n = made['sapling']; pool = _read_pool(q, n, 2)
    wrong = deepcopy(q); anchor = pool['anchor']
    old = int.from_bytes(bytes.fromhex(anchor[2]), 'little')
    _replace(wrong, n, anchor, (0 if old else 1).to_bytes(32, 'little'))
    add('sapling-wrong-anchor', wrong, n, 'crypto',
        [('sapling', 'spendProof', i) for i in range(len(pool['spends']))])
    swapped = deepcopy(q); a, b = pool['spendProofs'][:2]
    _replace(swapped, n, a, bytes.fromhex(b[2])); _replace(swapped, n, b, bytes.fromhex(a[2]))
    add('sapling-exchanged-spend-proofs', swapped, n, 'crypto',
        [('sapling', 'spendProof', 0), ('sapling', 'spendProof', 1)])
    # The first pool is fully valid before a later pool fails.
    q, n = made['three-pool']; pool = _read_pool(q, n, 4)
    late = deepcopy(q); s = pool['signatures'][1]['signature']; raw = bytearray.fromhex(s[2]); raw[0] ^= 1
    _replace(late, n, s, raw)
    add('late-ironwood-after-valid-pools', late, n, 'crypto', [('ironwood', 'actionSignature', 1)])
    add('healthy-after-late-failure', q, n)
    # Exchange actual aggregate proofs without changing effects or either message.
    q, n = made['three-pool']
    orchard = _read_pool(q, n, 3); ironwood = _read_pool(q, n, 4)
    if len(orchard['proof'][2]) != len(ironwood['proof'][2]):
        raise ValueError('proof exchange requires equal Action counts')
    swapped = deepcopy(q)
    _replace(swapped, n, orchard['proof'], bytes.fromhex(ironwood['proof'][2]))
    _replace(swapped, n, ironwood['proof'], bytes.fromhex(orchard['proof'][2]))
    add('cross-pool-proof-exchange', swapped, n, 'crypto',
        [('orchard', 'aggregateProof', None), ('ironwood', 'aggregateProof', None)])
    for name in ('orchard', 'ironwood'):
        q, n = made[name]; typ = 3 if name == 'orchard' else 4
        pool = _read_pool(q, n, typ)
        changed = deepcopy(q)
        flags = int(pool['flags'][2], 16)
        _replace(changed, n, pool['flags'], bytes([flags ^ 2]))
        reject = [(name, 'aggregateProof', None)] + [
            (name, c['role'], c['index']) for c in ref.inventory(changed, n)[0]['calls']
            if c['args']['kind'] == 'signature']
        add(name+'-wrong-flags', changed, n, 'crypto', reject)
    for name in ('orchard', 'ironwood'):
        q, n = made[name]; typ = 3 if name == 'orchard' else 4; pool = _read_pool(q, n, typ)
        wrong = deepcopy(q); anchor = pool['anchor']; old = int.from_bytes(bytes.fromhex(anchor[2]), 'little')
        _replace(wrong, n, anchor, (0 if old else 1).to_bytes(32, 'little'))
        add(name+'-wrong-anchor', wrong, n, 'crypto', [(name, 'aggregateProof', None)])
    # Change the original public delta, not a provider-supplied key. The
    # unchanged funding/economic context must reject the wrong source balance.
    q, n = made['three-pool']
    wrong_balance = deepcopy(q)
    source = wrong_balance['transactions'][n]['source']
    budgets = {k: wrong_balance['budget'] for k in ('perMap', 'entries', 'payload', 'totalPayload', 'items')}
    env = wire.observe({**source, 'op': 'exact', 'queries': [], 'budget': budgets})
    env['value']['deltas'].append(['4', '0', '1'])
    env['value']['deltas'].sort(key=lambda row: int(row[0]))
    wrong_balance['transactions'][n]['source'] = _source(wire.encode(env['value']))
    add('wrong-source-balance', wrong_balance, n, 'policy', native=False)
    for kind in ('legacy', 'pq'):
        changed = deepcopy(made['three-pool'][0]); n = made['three-pool'][1]
        entry = next(x['coin'] for x in changed['entries'] if x['coin']['kind'] == kind)
        if kind == 'legacy': entry['script'] = '52'
        else: entry['commitment'] = 'ab'*32
        rejects = [(p['pool'], c['role'], c['index']) for p in ref.inventory(changed, n)
                   for c in p['calls'] if c['args']['kind'] == 'signature']
        add('changed-'+kind+'-resolved-coin', changed, n, 'crypto', rejects)
    # Invalid variant is parsed losslessly but must not be sent to a verifier.
    for typ, name in ((2, 'sapling'), (3, 'orchard'), (4, 'ironwood')):
        q, n = made[name]; pool = _read_pool(q, n, typ)
        bad = deepcopy(q); _replace(bad, n, pool['signatures'][0]['info'], b'\x01')
        add(name+'-inactive-variant', bad, n, 'metadata', native=False)
        for label, replacement in (('missing-metadata', b'\x00'),
                                   ('associated-data', b'\x02\x00\x01')):
            bad = deepcopy(q)
            _splice_auth(bad, n, typ, [pool['signatures'][0]['length'][0],
                                     pool['signatures'][0]['info'][1]], replacement)
            add(name+'-'+label, bad, n, 'metadata', native=False)
    return rows
