"""Curated deterministic construction witnesses, not accepted-block claims."""
from copy import deepcopy

import mixed_block_cases as old
import orchard_action_reference as action
import sapling_reference as sapling
import v7_authorization_reference as native_inputs
from v7_authorization_qualification import scope
import v7_reference as wire
import v7_transparent_cases as tr
import v7_shielded_cases as sh
import typed_coin_cases as coin_cases
import v7_legacy_cases as authorization
import v7_block_reference as ref


def mathematical_answers(q, block):
    """Fixture and truth comparison only; never used to predict completion."""
    request = dict(q['resolver'], transactions=ref.manifest(q, block['occurrences']))
    answers = []
    for i, row in enumerate(block['resolver']['rows']):
        if not any(s['kind'] == 'binding' for s in row['signing']['signatures']):
            continue
        for bundle in native_inputs.inventory(request, i):
            calls = bundle.pop('calls')
            bundle['scope'] = scope(request, row['signing'], bundle['pool'])
            answers.append(dict(request=bundle, calls=calls, derived=calls[-1]['args']['key']))
    return answers


def _set_roots(q):
    roots = ref.expected({k: v for k, v in q.items() if k not in ('resolver', 'interpreted')})
    raw = bytearray.fromhex(q['sourceHex'])
    start = q['start']
    raw[start+36:start+68] = bytes.fromhex(roots['transactionRoot'])[::-1]
    raw[start+68:start+100] = bytes.fromhex(roots['combinedCommitment'])[::-1]
    q['sourceHex'] = raw.hex()


def _key_cases(rows, pool, positive):
    key = bytearray.fromhex(positive['interpreted'][0]['derived'])
    key[-1] ^= 0x80
    if pool == 'sapling':
        sapling.point(key, non_small=True)
        variants = ('coherent',)
    else:
        action._point(key, 'binding')
        variants = ('derived-only', 'binding-only', 'coherent', 'coherent-false-proof')
    for label in variants:
        q = _variant(rows, positive['id'], f'resolver-{pool}-{label}', 'resolver-binding')
        answer = q['interpreted'][0]
        if label != 'binding-only':
            answer['derived'] = key.hex()
        if label != 'derived-only':
            answer['calls'][-1]['args']['key'] = key.hex()
        if label == 'coherent-false-proof':
            answer['calls'][0]['accepted'] = False


def _raw_case(rows, positive, label, owner, field, replacement):
    """Change one effect word, then rebind the header, echo and signing calls."""
    q = _variant(rows, positive['id'], 'resolver-' + label, 'resolver-representation')
    answer, = q.pop('interpreted')
    old = ref.expected(positive)
    pool = next(p for p in old['occurrences'][1]['shielded']['pools'] if p['status'] == 'projected')
    start, stop, _ = pool[owner][0][1][field]
    raw = bytearray.fromhex(q['sourceHex'])
    raw[int(start):int(stop)] = replacement
    q['sourceHex'] = raw.hex()
    _set_roots(q)
    block = ref.expected(q)
    request = dict(q['resolver'], transactions=ref.manifest(q, block['occurrences']))
    job, = ref.schedule(request, block['resolver'], block['occurrences'])
    answer['request'] = job
    body = job['bundle']
    local = body['actions'] if owner == 'actions' else body['spends']
    for call in answer['calls']:
        if call['args']['kind'] == 'signature':
            site = body['binding'] if call['role'] == 'binding' else local[call['index']]['auth']
            call['args'].update(site)
    q['interpreted'] = [answer]
    return answer['calls']


def cases():
    rows = []
    def add(ident, family, raw, *, offset=False, suffix=b'', **options):
        lead = b'block-prefix\0' if offset else b''
        request = {'id':ident, 'job':len(rows)+1, 'sourceHex':(lead+raw+suffix).hex(),
                   'start':len(lead), 'limit':len(lead)+len(raw),
                   'countBudget':1000, 'budget':200000}
        request.update(options)
        rows.append((ident, family, request))
        return request
    def block(*txs): return old._block(list(txs))
    def empty(tag=0):
        return wire.encode({'header':sh.HEADER[:3]+[str(tag)], 'deltas':[], 'effects':[], 'auths':[]})
    v1, v2 = old._v1(1), old._effective_v2(7, 2)
    v3, v4 = old._v3(3,4), old._v4(5,6)
    v5, v6 = old._v5_empty(0), old._v6()
    v7a, v7b, v7c = empty(1), empty(2), empty(3)
    for name, tx in [('v1',v1),('effective-v2',v2),('v3',v3),('v4',v4),('v5',v5),('v6',v6),('v7',v7a)]:
        add('single-'+name, 'grammar', block(tx))
    add('all-grammars', 'mixture', block(v1,v2,v3,v4,v5,v6,v7a), offset=True, suffix=b'outside')
    def output(value):
        return tr.envelope(tr.payload(outs=[tr.legacy(value, b'\x51')]))
    add('three-distinct-v7', 'multiple-v7', block(v7a,output(2),output(3)))
    add('same-width-substitution', 'multiple-v7', block(v7a,output(3),output(2)))
    add('duplicate-final-pair', 'tree-duplicate', block(v1,v7a,v7b,v7b))
    add('duplicate-nontail', 'tree-duplicate', block(v7a,v7a,v7b,v7c))
    add('duplicate-odd', 'tree-duplicate', block(v7a,v7b,v7a))
    add('legacy-placeholder-padding', 'tree-padding', block(v1,v7a,v7b))
    add('zero-count-framing', 'empty', block(), framingOnly=True)
    add('zero-count-computed', 'empty', block())
    add('prefix-suffix', 'bounds', block(v7a)+b'\x99', prefix=True, framingOnly=True)
    add('exact-suffix', 'bounds', block(v7a)+b'\x99')
    add('header-truncated', 'malformed', old._header()[:90])
    add('count-truncated', 'malformed', old._header()+b'\xfd\x01')
    add('count-noncanonical', 'malformed', old._header()+b'\xfd\x01\x00'+v7a)
    add('transaction-truncated', 'malformed', block(v7a)[:-1])
    add('late-transaction-truncated', 'malformed', block(v7a,v7b)[:-1])
    add('late-old-truncated', 'malformed', block(v7a,v6)[:-1])
    add('late-old-admission', 'malformed', block(v7a,old._orchard_action(30,31,0x80)))
    add('map-truncated', 'malformed', block(v7a[:16]+b'\x00\x01\x00'))
    add('count-poison', 'malformed', old._header()+bytes([2])+v7a)
    add('header-poison', 'malformed', old._header()[:140]+bytes([253,1]))
    add('wrong-group', 'selector', block(v7a[:4]+bytes(4)+v7a[8:]))
    add('unknown-flagged-version', 'selector', block(bytes.fromhex('08000080')+v7a[4:]))
    add('unflagged-seven-alias', 'selector', block(old._effective_v2(7, 7)))
    opaque = wire.encode({'header':sh.HEADER,'deltas':[], 'effects':[['253','7','010203']], 'auths':[]})
    add('opaque-framed', 'opaque', block(opaque), framingOnly=True)
    add('opaque-unsupported', 'opaque', block(opaque))
    add('opaque-late', 'opaque', block(v7a,v7b,opaque))
    bad_cb = wire.encode({'header':sh.HEADER, 'deltas':[], 'effects':[['1','0','00']], 'auths':[]})
    add('late-bad-payload', 'malformed', block(v7a,v7b,bad_cb))
    add('count-budget', 'resource', block(v7a,v7b), countBudget=1)
    add('infeasible-count', 'resource', old._header()+wire.compact(262145), countBudget=262145)
    add('payload-budget', 'resource', block(v7a), budget=4)
    # Auth records contain deliberately invalid signatures, but structurally valid bytes.
    inp = tr.inp(11, 0)
    effect = tr.payload([inp], [tr.legacy(8,b'\x51')], lock=5)
    auth1, auth2 = tr.record(script=b'\x01'), tr.record(script=b'\x01\x02\x03')
    def withauth(auth):
        return wire.encode({'header':sh.HEADER,'deltas':[],
            'effects':[['0','0',effect.hex()]], 'auths':[['0','0',auth.hex()]]})
    add('auth-length-original', 'auth-only', block(withauth(auth1),v7b))
    add('auth-length-changed', 'auth-only', block(withauth(auth2),v7b))
    effect2 = tr.payload(pins=[tr.inp(33,1)], pouts=[tr.pq(8)], lock=9)
    pq = wire.encode({'header':sh.HEADER,'deltas':[], 'effects':[['0','0',effect2.hex()]],
                      'auths':[['0','0',tr.record(script=b'pq').hex()]]})
    sap_e, sap_a = sh.sapling(1,1)
    orchard_e, orchard_a = sh.orchard(1)
    shield = sh.envelope([(2,0,sap_e,sap_a),(3,0,orchard_e,orchard_a)])
    add('pq-and-shielded', 'typed', block(pq,shield,v7a))
    def resolve(ident, family, request, txs, *, budget=200000):
        resolver = deepcopy(request)
        resolver.pop('transactions')
        raw = bytearray(block(*txs))
        cut = deepcopy(resolver['context'])
        ctx = {'history':'13'*32, 'epoch':int(resolver['epoch']),
               'mode':'historyAuthorization', 'cut':cut}
        raw[4:36] = bytes.fromhex(cut['parentId'])
        q = add(ident, 'resolver-'+family, bytes(raw), context=ctx, budget=budget)
        resolver.update(id=ident, job=str(q['job']), budget=str(q['budget']))
        _set_roots(q)
        q['resolver'] = resolver
        return q
    # Authorization.submit fixes its own epoch. Build each dependency *after*
    # selecting that epoch: rewriting it later would invalidate the outpoints.
    base = authorization._base()
    cb = bytes.fromhex(base['transactions'][0]['source']['bytes'])
    resolve('resolver-single-positive', 'dependencies', base, [cb])
    resolve('resolver-old-alias', 'dependencies', base, [cb, v2])
    foreign = coin_cases._request()
    resolve('resolver-other-epoch', 'dependencies', foreign,
            [bytes.fromhex(foreign['transactions'][0]['source']['bytes'])])
    pq_coin = coin_cases._coin(12, 20, kind='pq', created=499, version=7)
    pq_request = dict(base, entries=[coin_cases._entry(pq_coin)])
    pq_spend = authorization._branch(coin_cases._tx(pins=[coin_cases._input(pq_coin)], pouts=[tr.pq(20)]))
    resolve('resolver-pq-parent-spend', 'pq', pq_request, [cb, bytes.fromhex(pq_spend['bytes'])])

    coin = coin_cases._coin()
    request = dict(base, entries=[coin_cases._entry(coin)])
    def spend(version, prevout, script):
        if version == 7:
            source = coin_cases._tx(ins=[coin_cases._input(prevout)], outs=[tr.legacy(20, script)])
        else:
            source = coin_cases._old(version, prevout, script=script)
        return authorization._branch(source)

    def created(source, ordinal):
        tx = {'source':source, 'ordinal':str(ordinal), 'selection':None}
        return {'hash':ref.coins._frame(request, tx)[1], 'index':'0'}

    first = spend(7, coin, b'\x51')
    second = spend(7, created(first, 1), b'\x52')
    a, b = bytes.fromhex(first['bytes']), bytes.fromhex(second['bytes'])
    resolve('resolver-two-level-chain', 'dependencies', request, [cb, a, b])
    resolve('resolver-forward-reference', 'dependencies', request, [cb, b, a])
    first = spend(5, coin, b'\x51')
    second = spend(7, created(first, 1), b'\x52')
    third = spend(6, created(second, 2), b'\x53')
    resolve('resolver-mixed-v5-v7-v6', 'dependencies', request,
            [cb, *(bytes.fromhex(t['bytes']) for t in (first, second, third))])
    # Parent context uses the actual retained parent cut, independent of the block.
    cut = deepcopy(coin_cases._request()['context'])
    history = '13'*32
    ctx = {'history':history, 'epoch':int(sh.HEADER[2]), 'mode':'historyAuthorization', 'cut':cut}
    raw = bytearray(block(v7a,v7b))
    raw[4:36] = bytes.fromhex(cut['parentId'])
    initial = add('context-base', 'context', bytes(raw), context=deepcopy(ctx))
    observation = ref.expected(initial)
    raw[36:68] = bytes.fromhex(observation['transactionRoot'])[::-1]
    raw[68:100] = bytes.fromhex(observation['combinedCommitment'])[::-1]
    add('context-match', 'context', bytes(raw), context=deepcopy(ctx))
    mismatch = bytearray(raw); mismatch[68] ^= 1
    add('context-header-mismatch', 'context', bytes(mismatch), context=deepcopy(ctx))
    mismatch = bytearray(raw); mismatch[4] ^= 1
    add('context-parent-mismatch', 'context', bytes(mismatch), context=deepcopy(ctx))
    reset = deepcopy(ctx); reset['history'] = '00'*32
    add('context-reset-history', 'context', bytes(raw), context=reset)
    branch = deepcopy(ctx); branch['epoch'] += 1
    add('context-branch-mismatch', 'context', bytes(raw), context=branch)
    branch = deepcopy(ctx); branch['epoch'] = 0
    add('context-zero-epoch', 'context', bytes(raw), context=branch)
    mode = deepcopy(ctx); mode['mode'] = 'other'
    add('context-other-mode', 'context', bytes(raw), context=mode)

    positive = next(q for ident, _, q in rows if ident == 'resolver-single-positive')
    for ident, coherent in [('resolver-cut-height', False), ('resolver-cut-successor', True)]:
        q = deepcopy(positive)
        q['id'], q['job'] = ident, len(rows) + 1
        q['resolver']['id'], q['resolver']['job'] = ident, str(q['job'])
        cut = q['context']['cut']
        cut['height'] = str(int(cut['height']) + 1)
        if coherent:
            cut['parent'] = str(int(cut['parent']) + 1)
        rows.append((ident, 'resolver-cut', q))

    add('infeasible-count-low-budget', 'resource', old._header()+wire.compact(262145), countBudget=1)
    add('zero-count-exact-suffix', 'bounds', block()+b'\x99')
    add('zero-count-prefix-suffix', 'bounds', block()+b'\x99', prefix=True, framingOnly=True)
    add('prefix-computed-malformed', 'bounds', b'', prefix=True)
    add('unsupported-then-truncated', 'malformed', block(opaque, v7a)[:-1])
    add('unsupported-then-bad-payload', 'malformed', block(opaque, bad_cb))

    # Identical payloads at distinct positions. Different expiry heights avoid
    # the resolver's duplicate-TxID refusal. The proofs and signatures are
    # structural bytes, not native verification vectors.
    point = bytes.fromhex(action._point_hex(action.VALUE_BASE))
    effect, auth = sh.orchard(1)
    effect = effect[:1] + point + bytes(32) + point + bytes(32) + point + effect[161:]
    auth = bytes(32) + auth[32:]
    def shielded_tx(typ, effect, auth, expiry):
        return wire.encode({'header':sh.HEADER[:2] + [base['epoch'], str(expiry)], 'deltas':[],
                            'effects':[[typ,'0',effect.hex()]], 'auths':[[typ,'0',auth.hex()]]})

    def positive_jobs(ident, txs, family='binding'):
        q = resolve('resolver-' + ident, family, base, [cb, *txs])
        q['interpreted'] = mathematical_answers(q, ref.expected(q))
        return q

    first, second = (shielded_tx('3', effect, auth, expiry) for expiry in (501, 502))
    single = positive_jobs('shielded-single', [first], 'shielded')
    finished = positive_jobs('shielded-finish', [first, second], 'shielded')

    for version in (5, 6):
        frame = bytes.fromhex(spend(version, coin, b'\x51' * 400)['bytes'])
        for label, budget in [('exact', len(frame)), ('below', len(frame)-1), ('256', 256)]:
            resolve(f'resolver-v{version}-budget-{label}', 'frame', request, [cb, frame], budget=budget)
        if version == 5:
            resolve('resolver-frame-before-unsupported', 'frame', request, [cb, frame, v1], budget=256)

    # Both original V7 frames and their roots fit. Only the signing message
    # incorporates the longer retained script, not the transaction's bytes.
    retained = dict(coin, script='51' * 100)
    signing = dict(base, entries=[coin_cases._entry(retained)])
    for label, budget in [('positive', 512), ('budget', 256)]:
        resolve('resolver-signing-' + label, 'signing', signing, [cb, a], budget=budget)

    alias = _variant(rows, 'resolver-old-alias', 'resolver-interpreted-old-alias', 'resolver-capability')
    alias['interpreted'] = []
    for label, job, call in [('first-proof', 0, 0), ('first-binding', 0, -1), ('second-proof', 1, 0)]:
        q = _variant(rows, 'resolver-shielded-finish', 'resolver-shielded-false-' + label, 'resolver-shielded')
        q['interpreted'][job]['calls'][call]['accepted'] = False
    q = _variant(rows, 'resolver-shielded-finish', 'resolver-shielded-wrong-message', 'resolver-shielded')
    args = q['interpreted'][0]['calls'][-1]['args']
    args['message'] = bytes([int(args['message'][:2], 16) ^ 1]).hex() + args['message'][2:]

    _key_cases(rows, 'orchard', finished)
    ironwood = positive_jobs('ironwood-positive', [
        shielded_tx('4', effect[:-1] + b'\x07', auth, expiry) for expiry in (501, 502)])
    _key_cases(rows, 'ironwood', ironwood)

    # A spend and an output with different CVs give a nonidentity binding
    # key at zero balance. Both directions are present without a coin input.
    sap_effect, sap_auth = sh.sapling(1, 1)
    generator = bytes.fromhex(sapling.encode(sapling.VALUE_BASE))
    double = bytes.fromhex(sapling.encode(sapling.scale(sapling.VALUE_BASE, 2)))
    sap_effect = (wire.compact(1) + generator + bytes(32) + generator +
                  wire.compact(1) + double + bytes(32) + generator + sap_effect[-660:])
    sap_auth = bytes(32) + sap_auth[32:]
    sap = positive_jobs('sapling-positive', [shielded_tx('2', sap_effect, sap_auth, 501)])
    _key_cases(rows, 'sapling', sap)

    _raw_case(rows, single, 'orchard-identity-epk', 'actions', 4, bytes(32))
    # Match the raw field even in the hint. Only field range or point
    # admission, not a stale public-input row, should distinguish these.
    nf = action.PALLAS_Q.to_bytes(32, 'little')
    calls = _raw_case(rows, single, 'orchard-noncanonical-nf', 'actions', 1, nf)
    calls[0]['args']['instances'][0][3] = nf.hex()
    identity = bytes.fromhex(sapling.encode(sapling.IDENTITY))
    calls = _raw_case(rows, sap, 'sapling-identity-epk', 'outputs', 2, identity)
    output = next(c for c in calls if c['role'] == 'outputProof')
    output['args']['instances'][0][2:4] = list(map(sapling.le32, sapling.IDENTITY))
    return rows


def _variant(rows, original, ident, family):
    """Keep the original job, bytes, echoes and schedule; change only the case ID."""
    q = deepcopy(next(q for name, _, q in rows if name == original))
    q['id'] = q['resolver']['id'] = ident
    rows.append((ident, family, q))
    return q


def transport_cases(rows):
    """Run each process refusal alone, outside the ordinary response stream."""
    selected = list(rows)
    for field in ('transactions', 'id', 'job', 'epoch', 'budget'):
        ident = 'resolver-transport-' + ('inventory' if field == 'transactions' else field)
        q = _variant(selected, 'resolver-single-positive', ident, 'resolver-transport')
        if field == 'transactions':
            q['resolver'][field] = []
        elif field == 'id':
            q['resolver'][field] = ident + '-foreign'
        else:
            q['resolver'][field] = str(int(q['resolver'][field]) + 1)
    for original, label in [('resolver-forward-reference', 'missing'), ('resolver-mixed-v5-v7-v6', 'not-v7'),
                            ('resolver-other-epoch', 'epoch')]:
        q = _variant(selected, original, 'shielded-prepare-' + label, 'shielded-preparation')
        q['interpreted'] = []

    def evidence(label):
        return _variant(selected, 'resolver-shielded-finish', 'shielded-decode-' + label,
                        'shielded-decoding')['interpreted']
    evidence('cardinality').pop()
    evidence('foreign-echo')[1]['request']['scope']['ordinal'] = '1'
    evidence('nonboolean')[0]['calls'][0]['accepted'] = 0
    evidence('short-message')[0]['calls'][-1]['args']['message'] = '00'
    for label in ('orchard-identity-epk', 'orchard-noncanonical-nf', 'sapling-identity-epk'):
        original = 'resolver-' + label
        q = _variant(selected, original, 'shielded-decode-' + label + '-empty', 'shielded-decoding')
        q['interpreted'] = []
        if label.endswith('-epk'):
            q = _variant(selected, original, 'shielded-decode-' + label + '-rejected', 'shielded-decoding')
            answer, = q['interpreted']
            orchard = label.startswith('orchard')
            q['interpreted'] = [dict(request=answer['request'], failure=dict(
                kind='invalid', code='identity' if orchard else 'small-order',
                site='actions.epk' if orchard else 'outputs.epk', index=0, detail='identity epk'))]
    return selected[len(rows):]
