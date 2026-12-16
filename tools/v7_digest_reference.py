"""Independent ZIP 248 digest oracle over bounded original bytes.

Envelope and payload framing reuse the existing independent V7 readers; all
message construction, personalization, selection and BLAKE2b are local here.
The ZIP source pin is fe4349d6a619e05226c261a9b2517c86a5fe18bf.
"""
import hashlib

import v7_reference as outer
import v7_transparent_reference as transparent
import v7_shielded_reference as shielded

CS = outer.compact


def H(person, message):
    if isinstance(person, str):
        person = person.encode('ascii')
    assert len(person) == 16
    return hashlib.blake2b(message, digest_size=32, person=person).digest()


def field(x):
    return bytes.fromhex(x[2])


def signed(n):
    return int(n).to_bytes(8, 'little', signed=True)


def le(n, size):
    return int(n).to_bytes(size, 'little')


def record(x):
    info = field(x['info'])
    return CS(len(info)) + info + field(x['signature'])


def expected(request):
    return expectation(request)[0]


def expectation(request):
    """Derive the challenged batch from the independent unperturbed schedule."""
    ordinary = _ordinary(request)
    fault = request.get('fault')
    if fault is None:
        return ordinary, None
    if request['route'] != 'staged':
        raise ValueError('only the staged exchange accepts challenges')
    final = fault in ('swap', 'omit', 'extra', 'signing')
    challenge = {'fault': fault, 'batch': 'signatures' if final else 'header',
                 'cardinality': None, 'classification': 'not-applied'}
    # Preflight failures precede every exchange. Roots have no final signing
    # batch; an all-sites request with no sites has an actual empty batch.
    if ordinary['status'] != 'ok' or (final and request['op'] == 'roots'):
        return ordinary, challenge
    size = len(ordinary['signatures']) if final else 1
    challenge['cardinality'] = size
    if not size:
        return ordinary, challenge
    if fault == 'swap' and size == 1:
        challenge['classification'] = 'unchanged'
        return ordinary, challenge
    # Each selected site has a distinct signing request, so reversing two
    # or more requests changes the echo even for byte-identical payloads.
    challenge['classification'] = 'rejected'
    reason = {'transport': 'transport', 'omit': 'wrongCardinality',
              'extra': 'wrongCardinality', 'width': 'digestWidth'}.get(fault, 'requestMismatch')
    return {'id': request['id'], 'status': 'error', 'error': reason}, challenge


def _ordinary(request):
    ident = request['id']
    def error(kind, key=None):
        result = {'id': ident, 'status': 'error', 'error': kind}
        if key is not None:
            result['key'] = {'type': key[0], 'variant': key[1]}
        return result
    if request['op'] == 'index':
        n = request['index']
        return error('overflow') if n >= 65536 else {'id': ident, 'status': 'ok', 'encoding': le(n, 2).hex()}

    raw = bytes.fromhex(request['source'])
    start, limit, budget = request['start'], request['limit'], request['budget']
    if limit - start > budget:
        return error('budget')
    if start < 0 or limit < start or limit > len(raw):
        return error('envelope')
    budgets = {'perMap': str(budget), 'entries': str(budget), 'payload': str(budget),
               'totalPayload': str(budget), 'items': str(budget)}
    reader_request = {'bytes': raw.hex(), 'start': str(start), 'limit': str(limit), 'budget': budgets}
    env = outer.observe({**reader_request, 'op': 'exact', 'queries': []})
    if 'error' in env:
        return error('budget' if env['error'] == 'resourceRefused' else 'envelope')
    value = env['value']
    for role in ('effects', 'auths'):
        for typ, variant, _ in value[role]:
            key = (int(typ), int(variant))
            if key[1] != 0 or key[0] not in range(5) or (key[0] == 1 and role == 'auths'):
                return error('unsupported', key)
    # Component selectors currently require an effect counterpart for deltas
    # at known variant-0 bundle keys; unknown delta-only keys remain raw.
    t = transparent.observe(reader_request)
    s = shielded.observe(reader_request)
    if 'error' in t or 'error' in s:
        return error('budget' if t.get('error') == 'resourceRefused' or s.get('error') == 'resourceRefused' else 'payload')
    tr = t['transparent'] if t['transparent']['status'] == 'projected' else None
    pools = {int(p['type']): p for p in s['pools'] if p['status'] == 'projected'}
    # Coinbase framing is raw, not the economic Shape predicate.
    coinbase = None
    for typ, variant, body in value['effects']:
        if int(typ) == 1:
            b = bytes.fromhex(body)
            r = transparent.Reader(b, (0, len(b)))
            try:
                r.take(12)
                n, _ = r.number()
                r.feasible(n, 9)
                for _ in range(n):
                    r.number(); r.take(8)
                n, _ = r.number(); r.take(n)
                n, _ = r.number(); r.feasible(n, 2); r.take(2*n)
                if n: r.take(16)
                r.done()
                coinbase = b
            except transparent.Failure:
                return error('payload')
    branch = int(value['header'][2])
    if request['branch'] is not None and (request['branch'] == 0 or request['branch'] != branch):
        return error('branch')

    sites = []
    def add(typ, kind, index, info):
        sites.append({'type': typ, 'variant': 0, 'kind': kind, 'index': index, 'info': info.hex()})
    if tr:
        for kind, key in [('legacy', 'inputs'), ('pq', 'pqInputs')]:
            for i, x in enumerate(tr[key]): add(0, kind, i, field(x['auth']['info']))
    for typ, pool in pools.items():
        for i, sig in enumerate(pool['signatures']):
            add(typ, 'spend' if typ == 2 else 'action', i, field(sig['info']))
        add(typ, 'binding', None, field(pool['binding']['info']))

    selected, contexts = [], []
    coins = request['coins']
    if request['op'] != 'roots':
        ins = tr['inputs'] if tr else []
        pins = tr['pqInputs'] if tr else []
        if coins is None or coins['occurrence'] != request['occurrence'] or len(coins['legacy']) != len(ins) or len(coins['pq']) != len(pins):
            return error('coins')
        for xs, ys in ((ins, coins['legacy']), (pins, coins['pq'])):
            for x, y in zip(xs, ys):
                if x['hash'][2] != y['hash'] or int(x['prevoutIndex'][0]) != y['index']:
                    return error('coins')
                if not -(1 << 63) <= y['value'] < (1 << 63):
                    return error('coins')
                if xs is pins and (not 0 <= y['format'] < 256 or not 0 <= y['scheme'] < 256 or len(bytes.fromhex(y['commitment'])) != 32):
                    return error('coins')
        if request['op'] == 'all':
            selected = sites
        elif request['op'] == 'transparent-index':
            kind, index = request['kind'], request['index']
            first = next((s for s in sites if s['kind'] == kind and s['index'] == 0), None)
            if first is None or index >= request['count']:
                return error('site')
            selected = [dict(first, index=index)]
        else:
            q = request['site']
            selected = [x for x in sites if all(x[k] == q[k] for k in ('type', 'variant', 'kind', 'index'))] if q else []
            if not selected:
                return error('site')
            if request['op'] == 'demand':
                if selected[0]['kind'] != 'legacy':
                    return error('site')
                signature = bytes.fromhex(request['signature'])
                if signature and signature[-1] != 1:
                    return error('suffix')
        for site in selected:
            if site['info'] != '00': return error('metadata')
            i = site['index']
            if i is not None and i >= 65536: return error('overflow')
            kind = site['kind']
            if kind in ('legacy', 'pq'):
                # The compact component repeats the first associated pair.
                source_index = 0 if request['op'] == 'transparent-index' else i
                x = (ins if kind == 'legacy' else pins)[source_index]
                c = coins[kind][source_index]
                prev = field(x['hash']) + field(x['prevoutIndex'][1])
                seq = field(x['sequence'][1])
                if kind == 'legacy':
                    script = bytes.fromhex(c['script'])
                    context = prev + signed(c['value']) + CS(len(script)) + script + seq + le(i, 2)
                else:
                    context = (b'ZTxPqSigContext_' + prev + signed(c['value']) + bytes([c['format'], c['scheme']]) +
                               bytes.fromhex(c['commitment']) + seq + le(i, 2))
            else:
                context = b'' if i is None else le(i, 2)
            contexts.append(context)
        if request['op'] == 'transparent-index':
            return {'id': ident, 'status': 'ok', 'kind': kind, 'index': index,
                    'context': contexts[0].hex()}

    trace = []
    def digest(role, person, message, signing=None):
        p = person.encode() if isinstance(person, str) else person
        d = H(p, message)
        trace.append({'role': role, 'job': request['job'], 'occurrence': request['occurrence'], 'version': 7,
                      'signingRequest': signing, 'person': p.hex(), 'input': message.hex(), 'digest': d.hex()})
        return d
    header = digest('header', 'ZTxIdHeadersH_v7', b''.join(le(n, 4) for n in value['header']))
    deltas = digest('deltas', 'ZTxIdVPDeltaHash', b''.join(CS(int(t)) + CS(int(v)) + signed(n) for t,v,n in value['deltas']))
    effects, auths = {}, {}
    if tr:
        ins, pins = tr['inputs'], tr['pqInputs']
        outs = [x for x in tr['outputs'] if x['kind'] == 'legacy']
        pouts = [x for x in tr['outputs'] if x['kind'] == 'pq']
        def inputbytes(x): return field(x['hash']) + field(x['prevoutIndex'][1]) + field(x['sequence'][1])
        prev = digest('prevouts', 'ZTxIdPrevoutHash', b''.join(inputbytes(x)[:36] for x in ins))
        seq = digest('sequence', 'ZTxIdSequencHash', b''.join(field(x['sequence'][1]) for x in ins))
        out = digest('outputs', 'ZTxIdOutputsHash', b''.join(field(x['value'][1]) + CS(len(field(x['scriptPubKey']))) + field(x['scriptPubKey']) for x in outs))
        pqmsg = CS(len(pins)) + b''.join(inputbytes(x) for x in pins) + CS(len(pouts))
        pqmsg += b''.join(field(x['value'][1]) + field(x['format'][1]) + field(x['scheme'][1]) + field(x['commitment']) for x in pouts)
        pq = digest('pqEffects', 'ZTxIdPqTrnspHash', pqmsg)
        effects[0] = digest('transparent', 'ZTxIdTranspaH_v7', prev + seq + out + pq + (field(tr['lockTime'][1]) if tr['lockTime'] else b''))
    if coinbase is not None:
        effects[1] = digest('coinbase', 'ZTxIdCoinbasHash', coinbase)
    for typ, pool in pools.items():
        if typ == 2:
            spends, outputs = pool['spends'], pool['outputs']
            def fs(item): return [field(x) for x in item[1]]
            sp = b''
            if spends:
                sp = digest('spendCompact', 'ZTxIdSSpendCHash', b''.join(fs(x)[1] for x in spends))
                sp += digest('spendNoncompact', 'ZTxIdSSpendNH_v6', b''.join(fs(x)[0] + fs(x)[2] for x in spends))
            sp = digest('spends', 'ZTxIdSSpendsHash', sp)
            op = b''
            if outputs:
                op = digest('outputCompact', 'ZTxIdSOutC__Hash', b''.join(fs(x)[1] + fs(x)[2] + fs(x)[3][:52] for x in outputs))
                op += digest('outputMemos', 'ZTxIdSOutM__Hash', b''.join(fs(x)[3][52:564] for x in outputs))
                op += digest('outputNoncompact', 'ZTxIdSOutN__Hash', b''.join(fs(x)[0] + fs(x)[3][564:] + fs(x)[4] for x in outputs))
            op = digest('saplingOutputs', 'ZTxIdSOutputHash', op)
            effects[typ] = digest('sapling', 'ZTxIdSaplingH_v7', sp + op)
        else:
            rows = [[field(x) for x in row[1]] for row in pool['actions']]
            prefix = 'orchard' if typ == 3 else 'ironwood'
            persons = (('ZTxIdOrcActCHash','ZTxIdOrcActMHash','ZTxIdOrcActNHash','ZTxIdOrchardH_v7') if typ == 3 else
                       ('ZTxIdIrnActCH_v6','ZTxIdIrnActMH_v6','ZTxIdIrnActNH_v6','ZTxIdIronwd_Hash'))
            c = digest(prefix+'Compact', persons[0], b''.join(r[1]+r[3]+r[4]+r[5][:52] for r in rows))
            m = digest(prefix+'Memos', persons[1], b''.join(r[5][52:564] for r in rows))
            n = digest(prefix+'Noncompact', persons[2], b''.join(r[0]+r[2]+r[5][564:]+r[6] for r in rows))
            effects[typ] = digest(prefix, persons[3], c+m+n+field(pool['flags']))
    eff = digest('effects', 'ZTxIdEffBnd_Hash', b''.join(CS(int(t))+CS(int(v))+effects[int(t)] for t,v,_ in value['effects']))
    txid = digest('txid', b'ZcashTxHash_'+le(branch,4), header+deltas+eff)
    if tr and tr['auth']:
        def authrec(x):
            a = x['auth']; info, script = field(a['info']), field(a['scriptSig'])
            return CS(len(info))+info+CS(len(script))+script
        pqauth = digest('pqAuth', 'ZTxAuthPqTrnHash', b''.join(authrec(x) for x in tr['pqInputs']))
        auths[0] = digest('transparentAuth', 'ZTxAuthTransH_v7', b''.join(authrec(x) for x in tr['inputs'])+pqauth)
    for typ, pool in pools.items():
        if typ == 2:
            msg = (field(pool['anchor']) if pool['anchor'] else b'')
            msg += b''.join(field(x) for x in pool['spendProofs'])
            msg += b''.join(record(x) for x in pool['signatures'])
            msg += b''.join(field(x) for x in pool['outputProofs']) + record(pool['binding'])
            auths[typ] = digest('saplingAuth', 'ZTxAuthSapliH_v7', msg)
        else:
            msg = field(pool['anchor'])+field(pool['proof'])+b''.join(record(x) for x in pool['signatures'])+record(pool['binding'])
            auths[typ] = digest('orchardAuth' if typ == 3 else 'ironwoodAuth', 'ZTxAuthOrchaH_v7' if typ == 3 else 'ZTxAuthIrnwdHash', msg)
    amap = digest('auths', 'ZTxAuthBnd__Hash', b''.join(CS(int(t))+CS(int(v))+auths[int(t)] for t,v,_ in value['auths']))
    auth = digest('auth', b'ZTxAuthHash_'+le(branch,4), amap)
    signatures = []
    if request['op'] != 'roots':
        amounts = digest('amounts', 'ZTxTrAmountsHash', b''.join(signed(x['value']) for x in coins['legacy']))
        scripts = digest('scripts', 'ZTxTrScriptsHash', b''.join(CS(len(bytes.fromhex(x['script'])))+bytes.fromhex(x['script']) for x in coins['legacy']))
        pqspent = digest('pqSpent', 'ZTxPqSpentOutHsh', b''.join(signed(x['value'])+bytes([x['format'], x['scheme']])+bytes.fromhex(x['commitment']) for x in coins['pq']))
        kinds = {'legacy': 0, 'pq': 1, 'spend': 2, 'action': 3, 'binding': 4}
        for site, context in zip(selected, contexts):
            sn = (site['type']*5+kinds[site['kind']])*65537 + (0 if site['index'] is None else 1+site['index'])
            message = b'\0'+txid+amounts+scripts+pqspent+CS(site['type'])+CS(site['variant'])+context
            sig = digest('signature', 'ZcashSigHash_v7_', message, sn)
            signatures.append({**site, 'context': context.hex(), 'digest': sig.hex()})
    if any(len(bytes.fromhex(row['input'])) > min(budget, 16 * 1024 * 1024) for row in trace):
        return error('budget')
    return {'id': ident, 'status': 'ok', 'route': request['route'], 'job': request['job'],
            'occurrence': request['occurrence'], 'start': start, 'limit': limit, 'branch': branch,
            'contextual': request['branch'] is not None, 'reconstructed': raw[start:limit].hex(),
            'txid': txid.hex(), 'auth': auth.hex(), 'sites': sites, 'signatures': signatures, 'trace': trace}
