"""Bounded V5/V6/V7 source, Zebra codec identities and explicit epoch checks.

V5 originals come from the pinned historical Zebra block fixtures, not a claim
about current network admission. V6 uses deterministic nonproduction transparent
wire witnesses. Independent readers and ZIP 244/229 trees supply expectations;
NU8 uses the separately authored ZIP 248 envelope, transparent and digest readers.
The modern Zebra codec delegates to librustzcash, so its parser and hashes share
that SDK. Epoch checks reconstruct Zebra's private consensus version/branch rules;
no height lookup, script, proof, state, fee or admission verification is performed.
Input/output arrays are ordered native transparent encodings; shielded pool counts
and exact full serialized bytes bind the remaining field inventory. Txid and auth
are in internal byte order, not Zebra's reversed display order.
"""
from __future__ import annotations

import v5_cases
import v6_reference
import zip244_reference
import zip229_reference

BRANCHES = {"canopy": 0xe9ff75a6, "nu5": 0xc2d6d0b4, "nu6": 0xc8e71055,
            "nu61": 0x4dec4df0, "nu62": 0x5437f330, "nu63": 0x37a5165b,
            "nu7": 0x77190ad9, "nu8": 0x42e13092}
ORDER = tuple(BRANCHES)


def _input(source, start, limit, exact, epoch):
    return {"source": source.hex(), "start": start, "limit": limit, "exact": exact, "epoch": epoch}


def _legacy(source, start, limit, exact, epoch, version):
    reader = v5_cases.parse_v5 if version == 5 else v6_reference.parse_v6
    digest = zip244_reference if version == 5 else zip229_reference
    view = reader(source, start, limit)
    stop = view['stop']
    if exact and stop != limit:
        return {'status': 'refused', 'stage': 'trailing', 'stop': stop}
    tx = digest.parse(source, start, limit)
    trans, sap = view['transparent'], view['sapling']
    obs = {'source': source.hex(), 'start': start, 'limit': limit, 'stop': stop,
           'serialized': source[start:stop].hex(), 'version': version,
           'group': view['groupId']['value'], 'branch': view['branchId']['value'],
           'lock_time': view['lockTime']['value'], 'expiry_height': view['expiryHeight']['value'],
           'inputs': [x['wireHex'] for x in trans['inputs']],
           'outputs': [x['wireHex'] for x in trans['outputs']],
           'sapling_spends': sap['spendCount']['value'], 'sapling_outputs': sap['outputCount']['value'],
           'sapling_nullifiers': [x['nullifier']['wireHex'] for x in sap['spends']],
           'sapling_commitments': [x['cmu']['wireHex'] for x in sap['outputs']],
           'orchard_actions': view['orchard']['actionCount']['value'],
           'ironwood_actions': 0 if version == 5 else view['ironwood']['actionCount']['value'],
           'orchard_inventory': [{'nullifier':x['nullifier']['wireHex'], 'commitment':x['cmx']['wireHex']}
                                 for x in view['orchard']['actions']],
           'ironwood_inventory': [] if version == 5 else [
               {'nullifier':x['nullifier']['wireHex'], 'commitment':x['cmx']['wireHex']}
               for x in view['ironwood']['actions']],
           'pq_inputs': 0, 'pq_outputs': 0, 'pq_input_inventory': [], 'pq_output_inventory': [],
           'txid': digest.txid_tree(tx)['digest'], 'auth': digest.authorization_tree(tx)['digest'],
           'epoch': epoch, 'expected_branch': BRANCHES[epoch], 'admission': 'not_checked'}
    return _context(obs)


def _context(obs):
    ordinal = ORDER.index(obs['epoch'])
    if ordinal < {5: 1, 6: 5, 7: 7}[obs['version']]:
        return {'status': 'refused', 'stage': 'context_version', 'observation': obs}
    if obs['branch'] != obs['expected_branch']:
        return {'status': 'refused', 'stage': 'context_branch', 'observation': obs}
    return {'status': 'ok', 'observation': obs}


def cases(root):
    """Historical-source V5 and source-authored NU6.3 V6, usable on main."""
    fixtures = {x['id']: x for x in v5_cases.cases(root)}
    original = fixtures['v5-original-testnet-all-bundles']
    source = original['raw']
    start, stop = original['input']['start'], original['input']['limit']
    def row(ident, src, a, b, exact, epoch, version):
        return (ident, _input(src, a, b, exact, epoch), _legacy(src, a, b, exact, epoch, version))
    yield row('v5-original-all-pools', source, start, stop, True, 'nu5', 5)
    script = original['expected']['source']['transparent']['inputs'][0]['scriptSig']['location']
    assert script[0] < script[1]
    changed = bytearray(source)
    changed[script[0]] ^= 1
    yield row('v5-changed-authorization', bytes(changed), start, stop, True, 'nu5', 5)
    short = source[start:stop-1]
    yield ('v5-truncated', _input(short, 0, len(short), True, 'nu5'), {'status':'refused','stage':'codec'})
    yield row('v5-version-before-nu5', source, start, stop, True, 'canopy', 5)
    yield row('v5-adjacent-branch', source, start, stop, True, 'nu6', 5)
    padded = b'\x11\x22' + source[start:stop] + b'\x33'
    yield row('v5-bounded-prefix', padded, 2, len(padded), False, 'nu5', 5)
    yield row('v5-trailing-exact', padded, 2, len(padded), True, 'nu5', 5)
    yield row('v5-continuation', source, start, stop, True, 'nu5', 5)

    raw = v6_reference.v6_bytes(lock_time=7, expiry_height=123,
        inputs=[v6_reference._input(1), v6_reference._input(2)],
        outputs=[v6_reference._output(3), v6_reference._output(4)])
    yield row('v6-transparent-ordered', raw, 0, len(raw), True, 'nu63', 6)
    v6_view = v6_reference.parse_v6(raw, 0, len(raw))
    changed = bytearray(raw)
    changed[v6_view['transparent']['inputs'][0]['scriptSig']['location'][0]] ^= 1
    yield row('v6-changed-authorization', bytes(changed), 0, len(changed), True, 'nu63', 6)
    changed = bytearray(raw)
    changed[v6_view['transparent']['outputs'][0]['value']['location'][0]] ^= 1
    yield row('v6-changed-effect', bytes(changed), 0, len(changed), True, 'nu63', 6)
    sapling = fixtures['v5-original-mainnet-sapling']
    a, b = sapling['input']['start'], sapling['input']['limit']
    base = sapling['raw'][a:b]
    converted = (bytes.fromhex('0600008098b684d8') +
                 BRANCHES['nu63'].to_bytes(4, 'little') + base[12:] + bytes(1))
    yield row('v6-original-sapling-reframed', converted, 0, len(converted), True, 'nu63', 6)
    yield row('v6-before-activation', raw, 0, len(raw), True, 'nu62', 6)
    yield row('v6-adjacent-branch', raw, 0, len(raw), True, 'nu7', 6)
    bad = raw[:8] + BRANCHES['nu62'].to_bytes(4, 'little') + raw[12:]
    yield ('v6-wire-preactivation-branch', _input(bad, 0, len(bad), True, 'nu62'), {'status':'refused','stage':'codec'})
    yield ('v6-truncated', _input(raw, 0, len(raw)-1, True, 'nu63'), {'status':'refused','stage':'codec'})
    yield row('v6-continuation', raw, 0, len(raw), True, 'nu63', 6)


def _v7(source, start, limit, exact, epoch):
    import v7_reference as outer
    import v7_transparent_reference as transparent
    import v7_digest_reference as digest
    budget = {k: '200000' for k in ('perMap', 'entries', 'payload', 'totalPayload', 'items')}
    req = {'bytes':source.hex(), 'start':str(start), 'limit':str(limit), 'budget':budget}
    env = outer.observe({**req, 'op':'prefix', 'queries':[]})
    stop = int(env['stop'])
    if exact and stop != limit:
        return {'status':'refused', 'stage':'trailing', 'stop':stop}
    req['limit'] = str(stop)
    t = transparent.observe(req)['transparent']
    dr = digest.expected({'id':'root', 'job':17, 'occurrence':23, 'source':source.hex(),
        'start':start, 'limit':stop, 'branch':None, 'budget':200000, 'op':'roots',
        'route':'pure', 'coins':None, 'site':None, 'signature':None, 'fault':None})
    assert dr['status'] == 'ok', dr
    inputs, outputs, pq_in, pq_out = [], [], [], []
    lock = 0
    if t['status'] == 'projected':
        for item in t['inputs']:
            script = bytes.fromhex(item['auth']['scriptSig'][2])
            inputs.append(item['hash'][2] + item['prevoutIndex'][1][2] + outer.compact(len(script)).hex() + script.hex() + item['sequence'][1][2])
        for item in t['outputs']:
            if item['kind'] == 'legacy':
                script = bytes.fromhex(item['scriptPubKey'][2])
                outputs.append(item['value'][1][2] + outer.compact(len(script)).hex() + script.hex())
            else:
                pq_out.append({'value':int(item['value'][0]), 'format':int(item['format'][0]),
                               'scheme':int(item['scheme'][0]), 'commitment':item['commitment'][2]})
        pq_in = [{'hash':x['hash'][2], 'index':int(x['prevoutIndex'][0]),
                  'sequence':int(x['sequence'][0]), 'script':x['auth']['scriptSig'][2]}
                 for x in t['pqInputs']]
        lock = int(t['lockTime'][0]) if t['lockTime'] else 0
    header = list(map(int, env['value']['header']))
    obs = {'source':source.hex(), 'start':start, 'limit':limit, 'stop':stop,
           'serialized':source[start:stop].hex(), 'version':7, 'group':header[1], 'branch':header[2],
           'lock_time':lock, 'expiry_height':header[3], 'inputs':inputs, 'outputs':outputs,
           'sapling_spends':0, 'sapling_outputs':0, 'sapling_nullifiers':[], 'sapling_commitments':[],
           'orchard_actions':0, 'ironwood_actions':0, 'orchard_inventory':[], 'ironwood_inventory':[],
           'pq_inputs':len(pq_in), 'pq_outputs':len(pq_out), 'pq_input_inventory':pq_in,
           'pq_output_inventory':pq_out, 'txid':dr['txid'], 'auth':dr['auth'],
           'epoch':epoch, 'expected_branch':BRANCHES[epoch], 'admission':'not_checked'}
    return _context(obs)


def nu8_cases(root):
    """Experimental V7 and modern activation checks, imported only on NU8."""
    from modern_history import activation_coinbase
    original = activation_coinbase(root)
    yield ('configured-activation-coinbase', _input(original, 0, len(original), True, 'nu8'),
           _legacy(original, 0, len(original), True, 'nu8', 6))
    import v7_digest_cases
    fixtures = {request['id']: request for _, request in v7_digest_cases.cases()}
    def nu8(raw):
        return raw[:8] + BRANCHES['nu8'].to_bytes(4, 'little') + raw[12:]
    raw = nu8(bytes.fromhex(fixtures['legacy-all']['source']))
    empty = nu8(bytes.fromhex(fixtures['empty-roots']['source']))
    def row(ident, src, start, limit, exact, epoch):
        return (ident, _input(src,start,limit,exact,epoch), _v7(src,start,limit,exact,epoch))
    yield row('v7-transparent-ordered', raw, 0, len(raw), True, 'nu8')
    pq = nu8(bytes.fromhex(fixtures['pq-all']['source']))
    yield row('v7-pq-transparent-ordered', pq, 0, len(pq), True, 'nu8')
    import v7_transparent_reference as transparent
    budget = {k:'200000' for k in ('perMap', 'entries', 'payload', 'totalPayload', 'items')}
    projection = transparent.observe({'bytes':raw.hex(), 'start':'0', 'limit':str(len(raw)),
                                      'budget':budget})['transparent']
    changed = bytearray(raw)
    changed[int(projection['inputs'][0]['auth']['scriptSig'][0])] ^= 1
    yield row('v7-changed-authorization', bytes(changed), 0, len(changed), True, 'nu8')
    changed = bytearray(raw)
    changed[int(projection['outputs'][0]['value'][1][0])] ^= 1
    yield row('v7-changed-effect', bytes(changed), 0, len(changed), True, 'nu8')
    yield row('v7-version-before-activation', raw, 0, len(raw), True, 'nu7')
    old = raw[:8] + BRANCHES['nu7'].to_bytes(4, 'little') + raw[12:]
    yield ('v7-wire-preactivation-branch', _input(old,0,len(old),True,'nu7'), {'status':'refused','stage':'codec'})
    yield ('v7-truncated', _input(raw,0,len(raw)-1,True,'nu8'), {'status':'refused','stage':'codec'})
    padded = b'\x44' + raw + b'\x55'
    yield row('v7-bounded-prefix', padded, 1, len(padded), False, 'nu8')
    yield row('v7-trailing-exact', padded, 1, len(padded), True, 'nu8')
    yield row('v7-empty-nonadmission', empty, 0, len(empty), True, 'nu8')
    yield row('v7-continuation', raw, 0, len(raw), True, 'nu8')
    for version in (5, 6):
        raw_old = (v6_reference.v5_empty(3) if version == 5 else v6_reference.v6_bytes(lock_time=3, expiry_height=4))
        raw_old = raw_old[:8] + BRANCHES['nu8'].to_bytes(4,'little') + raw_old[12:]
        yield ('v%d-nu8-branch' % version, _input(raw_old,0,len(raw_old),True,'nu8'),
               _legacy(raw_old,0,len(raw_old),True,'nu8',version))
