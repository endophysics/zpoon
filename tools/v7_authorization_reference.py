"""Independent original-byte V7 authorization inputs, not candidate plan output."""
import orchard_action_reference as action
import sapling_reference as sapling
import typed_coin_reference as coins
import v7_digest_reference as digest
import v7_shielded_reference as shielded


def inventory(request, ordinal):
    tx = request['transactions'][ordinal]
    table = {coins._point(e['coin']): e['coin'] for e in request['entries']}
    spent = []
    for previous in request['transactions'][:ordinal + 1]:
        version, txid, cb, inputs, outputs, _ = coins._frame(request, previous)
        spent = [table.pop((h, i)) for h, i, _ in inputs]
        for i, out in enumerate(outputs):
            created = {'hash': txid, 'index': str(i), **out,
                       'created': request['context']['height'], 'coinbase': cb,
                       'version': str(version), 'creator': previous['ordinal']}
            if coins._eligible(created):
                table[coins._point(created)] = created
    q = coins._digest_request(request, tx, 'all', spent)
    signing = digest.expected(q)
    if signing['status'] != 'ok':
        raise ValueError('signing: ' + signing['error'])
    messages = {(s['type'], s['kind'], s['index']): s['digest'] for s in signing['signatures']}
    source = tx['source']
    budget = {k: request['budget'] for k in ('perMap', 'entries', 'payload', 'totalPayload', 'items')}
    parsed = shielded.observe({**source, 'budget': budget})
    if 'error' in parsed:
        raise ValueError('shielded: ' + parsed['error'])
    results = []
    for pool in parsed['pools']:
        if pool['status'] != 'projected':
            continue
        typ = int(pool['type']); balance = int(pool['balance'])
        msg = lambda role, i: messages[(typ, role, i)]
        raw = lambda f: bytes.fromhex(f[2])
        he = lambda f: f[2]
        sig = lambda s, role, i: {'message': msg(role, i), 'signature': he(s['signature'])}
        calls = []
        def proof(role, index, instances, data):
            calls.append({'role': role, 'index': index, 'args': {'kind': 'proof', 'instances': instances, 'proof': data}, 'accepted': True})
        def signature(role, index, key, value):
            calls.append({'role': role, 'index': index, 'args': {'kind': 'signature', 'key': key, **value}, 'accepted': True})
        binding = sig(pool['binding'], 'binding', None)
        if typ == 2:
            anchor = he(pool['anchor']) if pool['anchor'] else None
            spends, outputs = [], []
            for i, row in enumerate(pool['spends']):
                cv, nf, rk = map(he, row[1]); p = he(pool['spendProofs'][i]); a = sig(pool['signatures'][i], 'spend', i)
                spends.append({'cv': cv, 'nf': nf, 'rk': rk, 'proof': p, 'auth': a})
                proof('spendProof', i, [sapling.spend_inputs(bytes.fromhex(cv), bytes.fromhex(rk), bytes.fromhex(anchor), bytes.fromhex(nf))], p)
                signature('spendSignature', i, rk, a)
            for i, row in enumerate(pool['outputs']):
                cv, cmu, epk = map(he, row[1][:3]); p = he(pool['outputProofs'][i])
                outputs.append({'cv': cv, 'cmu': cmu, 'epk': epk, 'proof': p})
                proof('outputProof', i, [sapling.output_inputs(bytes.fromhex(cv), bytes.fromhex(cmu), bytes.fromhex(epk))], p)
            key = sapling.binding_key([sapling.point(bytes.fromhex(x['cv'])) for x in spends],
                                      [sapling.point(bytes.fromhex(x['cv'])) for x in outputs], balance)
            bundle = {'balance': balance, 'anchor': anchor, 'spends': spends, 'outputs': outputs, 'binding': binding}
            name, revision = 'sapling', 'Sapling'
        else:
            flags = int(he(pool['flags']), 16); anchor = he(pool['anchor']); av = action._base(bytes.fromhex(anchor), 'anchor')
            instances, commitments, actions = [], [], []
            for i, row in enumerate(pool['actions']):
                cv, nf, rk, cmx, epk = map(he, row[1][:5])
                point = action._point(bytes.fromhex(cv), 'cv', identity=True); commitments.append(point)
                r = action._point(bytes.fromhex(rk), 'rk'); action._point(bytes.fromhex(epk), 'epk')
                fields = (av, *(point or (0, 0)), action._base(bytes.fromhex(nf), 'nf'), *r,
                          action._base(bytes.fromhex(cmx), 'cmx'), flags & 1, (flags >> 1) & 1, 1 - ((flags >> 2) & 1))
                instances.append([action._field_hex(x) for x in fields])
                actions.append({'cv': cv, 'nf': nf, 'rk': rk, 'cmx': cmx, 'epk': epk, 'auth': sig(pool['signatures'][i], 'action', i)})
            p = he(pool['proof']); proof('aggregateProof', None, instances, p)
            for i, item in enumerate(actions): signature('actionSignature', i, item['rk'], item['auth'])
            key = action.binding_key(commitments, balance)
            bundle = {'balance': balance, 'anchor': anchor, 'flags': flags, 'actions': actions, 'proof': p, 'binding': binding}
            name, revision = ('orchard' if typ == 3 else 'ironwood'), 'PostNu6_3'
        signature('binding', None, key, binding)
        results.append({'pool': name, 'revision': revision, 'bundle': bundle, 'calls': calls})
    return results
