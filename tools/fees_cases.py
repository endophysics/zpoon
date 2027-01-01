"""Independent, deterministic witnesses for fees and voluntary NSM removals.

These are source-component and arithmetic models, not accepted NU8 blocks.
A separate fixture pins each input and expected result, including case identity.
"""
from __future__ import annotations

import json
from copy import deepcopy
from pathlib import Path

from observations import canonical_hash
import fees_reference as ref
import v7_reference as wire
import v7_shielded_cases as shielded
import v7_transparent_cases as transparent
import v6_reference as legacy

FIXTURE = Path(__file__).resolve().parents[1] / 'fixtures/fees-requests.json'
HEADER = ['2147483655', '2273813280', '933566043', '0']
MAX = ref.MAX_MONEY


def cb(height=100, subsidy=10, deposits=((0, 2),), data=b'', signals=(), digest=None):
    out = height.to_bytes(4, 'little') + subsidy.to_bytes(8, 'little') + wire.compact(len(deposits))
    out += b''.join(wire.compact(k) + v.to_bytes(8, 'little') for k, v in deposits)
    out += wire.compact(len(data)) + data + wire.compact(len(signals))
    out += b''.join(bytes(s) for s in signals)
    if signals:
        out += bytes(16) if digest is None else digest
    return out


def source(deltas=(), effects=(), auths=()):
    def entries(xs):
        return [[str(t), str(v), str(b) if isinstance(b, int) else b.hex()] for t, v, b in xs]
    value = {'header': HEADER, 'deltas': entries(deltas), 'effects': entries(effects), 'auths': entries(auths)}
    raw = wire.encode(value)
    return {'bytes': raw.hex(), 'start': '0', 'limit': str(len(raw))}


def unchecked(deltas=(), effects=(), auths=()):
    out = bytearray().join(int(x).to_bytes(4, 'little') for x in HEADER)
    for role, entries in enumerate((deltas, effects, auths)):
        out += wire.compact(len(entries))
        for t, variant, body in entries:
            out += wire.compact(t) + wire.compact(variant)
            out += body.to_bytes(8, 'little', signed=True) if role == 0 else wire.compact(len(body)) + body
    return {'bytes': out.hex(), 'start': '0', 'limit': str(len(out))}


def cases(include_models=False):
    rows = []
    def add(ident, family, request, expected):
        rows.append({'id': ident, 'family': family, 'request': request, 'expected': expected})
    def dec(ident, family, src, expected):
        request = {'mode': 'declared', 'source': src}
        if 'error' in expected:
            error = expected['error']
            stage = ('framing' if error.startswith('envelope ') else
                     'registry' if error in ('unavailable bundle', 'forbidden bundle map', 'missing effect') else
                     'fee' if error == 'fee sign or amount' else
                     'removal' if error == 'removal sign or amount' else 'balance')
            result = {'error': stage}
        else:
            size = int(src['limit']) - int(src['start'])
            budget = {k: str(size) for k in ('perMap', 'entries', 'payload', 'totalPayload')}
            parsed = wire.observe({**src, 'op': 'exact', 'queries': [], 'budget': budget})
            spans = parsed['maps'][0]['records']
            deltas = [[str(t), '0', str(amount), *record['span']]
                      for (t, amount), record in zip(expected['deltas'].items(), spans)]
            result = {'scope':'declared-only', 'request':request, 'coinbase':expected['coinbase'],
                      'deltas':deltas, 'fee':str(expected['fee']), 'voluntary':str(expected['removal'])}
        add(ident, family, request, result)
    def ok(coinbase=False, fee=0, removal=0, deltas=None):
        return {'coinbase': coinbase, 'fee': fee, 'removal': removal, 'deltas': deltas or {}}
    def err(message): return {'error': message}
    effect = [(4, 0, b'\x00')]
    auth = [(4, 0, b'\x00')]
    dec('omitted-zero', 'zero-sign', source(), ok())
    dec('ordinary-fee', 'zero-sign', source([(4,0,1),(5,0,-1)], effect, auth), ok(fee=1,deltas={4:1,5:-1}))
    dec('ordinary-positive-fee', 'zero-sign', source([(4,0,-1),(5,0,1)], effect, auth), err('fee sign or amount'))
    dec('ordinary-positive-removal', 'zero-sign', source([(4,0,-1),(6,0,1)], effect, auth), err('removal sign or amount'))
    cbe = [(1,0,cb())]
    dec('coinbase-omitted-delta', 'coinbase-identity', source(effects=cbe), ok(True))
    dec('coinbase-negative-fee', 'zero-sign', source([(1,0,1),(5,0,-1)], cbe), err('fee sign or amount'))
    dec('coinbase-positive-removal', 'zero-sign', source([(1,0,-1),(6,0,1)], cbe), err('removal sign or amount'))
    dec('delta-only-coinbase', 'coinbase-identity', source([(1,0,1)]), err('missing effect'))
    dec('coinbase-empty-auth', 'permissions', source(effects=cbe, auths=[(1,0,b'')]), err('forbidden bundle map'))
    dec('coinbase-fee-limit', 'amount', source([(4,0,-MAX),(5,0,MAX)], cbe+effect, auth),
        ok(True,fee=MAX,deltas={4:-MAX,5:MAX}))
    dec('coinbase-fee-excess', 'amount', source([(4,0,-MAX-1),(5,0,MAX+1)], cbe+effect, auth),
        err('fee sign or amount'))
    dec('physical-zero', 'framing', unchecked([(5,0,0)]), err('envelope nonCanonical'))
    dec('duplicate-map', 'framing', unchecked([(5,0,-1),(5,0,1)]), err('envelope nonCanonical'))
    dec('descending-map', 'framing', unchecked([(6,0,-1),(5,0,1)]), err('envelope nonCanonical'))
    dec('variant-mismatch', 'framing', unchecked([(4,0,1)],[(4,1,b'')]), err('envelope nonCanonical'))
    bad = source(); badraw = bytes.fromhex(bad['bytes']); raw = badraw[:16] + b'\xfd\x00\x00' + badraw[17:]
    dec('nonminimal-count', 'framing', {'bytes':raw.hex(),'start':'0','limit':str(len(raw))}, err('envelope nonCanonical'))
    for typ, name in ((5,'fee'),(6,'removal')):
        dec(name+'-empty-effect', 'permissions', source(effects=[(typ,0,b'')]), err('forbidden bundle map'))
        dec(name+'-empty-auth', 'permissions', source(effects=[(typ,0,b'')], auths=[(typ,0,b'')]), err('forbidden bundle map'))
    dec('full-width-alias', 'permissions', source([(261,0,-1)]), err('unavailable bundle'))
    dec('unknown-balanced', 'permissions', source([(5,0,-1),(256,0,1)]), err('unavailable bundle'))
    dec('missing-shielded-effect', 'permissions', source([(4,0,1),(5,0,-1)]), err('missing effect'))
    dec('unbalanced-positive', 'balance', source([(4,0,2),(5,0,-1)],effect,auth), err('transaction balance'))
    dec('unbalanced-negative', 'balance', source([(4,0,1),(5,0,-2)],effect,auth), err('transaction balance'))
    for n, label in ((MAX,'limit'), (MAX+1,'excess'), (1<<63,'int64-min')):
        # Signed positive counterpart cannot encode 2^63, so two other deltas balance it.
        ds = [(2,0,min(n,(1<<63)-1))] + ([(3,0,1)] if n == 1<<63 else []) + [(5,0,-n)]
        es = [(t,0,b'\x00') for t,_,_ in ds if t < 5]
        au = list(es)
        dec('fee-'+label, 'amount', source(ds,es,au), ok(fee=n,deltas={t:b for t,_,b in ds}) if n == MAX else err('fee sign or amount'))
        ds[-1] = (6,0,-n)
        dec('removal-'+label, 'amount', source(ds,es,au), ok(removal=n,deltas={t:b for t,_,b in ds}) if n == MAX else err('removal sign or amount'))
    # Full-map arithmetic has no MAX_MONEY prefix bound; shielded flow ranges
    # and other inherited amount checks remain separate.
    dec('map-prefix-over-money', 'balance', source([(2,0,MAX),(3,0,MAX),(4,0,-MAX),(5,0,-MAX)],[(2,0,b''),(3,0,b''),(4,0,b'')],[(2,0,b''),(3,0,b''),(4,0,b'')]), ok(fee=MAX,deltas={2:MAX,3:MAX,4:-MAX,5:-MAX}))
    # Frozen arithmetic outputs are not generated from the reference.
    def arithmetic(ident, family, args, expected):
        add(ident, family, {'kind':'arithmetic', **args}, expected)
    arithmetic('witness-a','witness', {'fees':[1,1,1], 'removals':[1,0,0,11], 'parent':100, 'additional':0, 'scheduled':10, 'deposits':2}, {'gross':3,'mandatory':1,'miner':2,'voluntary':12,'subsidy':10,'coinbaseDelta':7,'reserve':113})
    arithmetic('witness-b','witness', {'fees':[10], 'removals':[0], 'parent':0, 'additional':0, 'scheduled':1, 'deposits':0}, {'gross':10,'mandatory':6,'miner':4,'voluntary':0,'subsidy':1,'coinbaseDelta':-5,'reserve':6})
    for n in range(10):
        # Literals fix the independent aggregate-rounding table.
        c = [0,0,1,1,2,3,3,4,4,5][n]
        arithmetic('round-'+str(n), 'rounding', {'fees':[n], 'removals':[7], 'parent':20, 'additional':0, 'scheduled':10, 'deposits':0}, {'gross':n,'mandatory':c,'miner':n-c,'voluntary':7,'subsidy':10,'coinbaseDelta':10-c,'reserve':27+c})
    arithmetic('aggregate-not-individual', 'rounding', {'fees':[1,1], 'removals':[0], 'parent':0, 'additional':0, 'scheduled':10, 'deposits':0}, {'gross':2,'mandatory':1,'miner':1,'voluntary':0,'subsidy':10,'coinbaseDelta':9,'reserve':1})
    arithmetic('reserve-exact', 'reserve', {'fees':[0], 'removals':[1], 'parent':MAX-1, 'additional':0, 'scheduled':1, 'deposits':0}, {'gross':0,'mandatory':0,'miner':0,'voluntary':1,'subsidy':1,'coinbaseDelta':1,'reserve':MAX})
    arithmetic('reserve-excess', 'reserve', {'fees':[0], 'removals':[2], 'parent':MAX-1, 'additional':0, 'scheduled':1, 'deposits':0}, err('result range'))
    for n in range(12):
        fee, removal = n, 2*n+1
        dec('generated-'+str(n), 'generated', source([(4,0,fee+removal)] + ([(5,0,-fee)] if fee else []) + [(6,0,-removal)], effect, auth), ok(fee=fee,removal=removal,deltas={4:fee+removal, **({5:-fee} if fee else {}),6:-removal}))
    return rows if include_models else [row for row in rows if row['request'].get('mode') == 'declared'] + bound_cases()


def bound_cases():
    """Byte-backed conditional accounting witness and targeted fault partners."""
    context = {'profile':'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e',
               'revision':'fe4349d6a619e05226c261a9b2517c86a5fe18bf',
               'activation':'500', 'maxSubsidy':'120', 'parentId':'11'*32,
               'parent':'499', 'height':'500'}

    def tx(deltas, *, coinbase=False, height=500, subsidy=10, deposits=((0,2),), flags=3, payload=None):
        effect, auth = shielded.orchard(1, seed=70, flags=flags)
        extra = [('1','0',(cb(height, subsidy, deposits) if payload is None else payload).hex())] if coinbase else []
        raw = shielded.envelope(pairs=[(4,0,effect,auth)], deltas=[(t,0,n) for t,n in deltas],
                                extra_effects=extra)
        return {'bytes':raw.hex(), 'start':'0', 'limit':str(len(raw))}

    sources = [
        tx([(1,7),(4,-9),(5,3),(6,-1)], coinbase=True, flags=2),
        tx([(4,1),(5,-1)]), tx([(4,1),(5,-1)]),
        tx([(4,12),(5,-1),(6,-11)])]
    base = {'mode':'bound', 'context':context,
            'balances':['0','0','0','0','100','0','0'], 'reserve':'100',
            'funding':{'cut':deepcopy(context), 'subsidy':'10',
                       'deposits':[['0','2']], 'mechanisms':'fees-and-fields-only'},
            'transactions':[{'ordinal':str(i),'source':s,'previous':[]} for i,s in enumerate(sources)]}

    def maps(src):
        n = int(src['limit']) - int(src['start'])
        parsed = wire.observe({**src, 'op':'exact','queries':[],
                               'budget':{k:str(n) for k in ('perMap','entries','payload','totalPayload')}})
        return parsed
    parsed = [maps(s) for s in sources]
    def delta_list(value):
        return [[*item, *record['span']] for item,record in
                zip(value['value']['deltas'],value['maps'][0]['records'])]
    effect_record = parsed[0]['maps'][1]['records'][0]
    values = [(0,1,0,9,109), (1,0,1,0,108), (1,0,1,0,107), (1,11,12,0,95)]
    trace = []
    for i, (fee, removal, release, deposit, after) in enumerate(values):
        trace.append({'ordinal':str(i), 'version':'7', 'coinbase':i == 0,
                      'fee':str(fee), 'voluntary':str(removal), 'deltas':delta_list(parsed[i]),
                      'flows':[['0','0'],['0','0'],['0','0'],['0','0'],[str(release),str(deposit)]],
                      'grossIn':str(release), 'grossOut':str(deposit),
                      'after':['0','0','0','0',str(after)],
                      'economics':({'height':'500','subsidy':'10','deposits':[['0','2']],
                                    'span':effect_record['payloadSpan']} if i == 0 else None)})
    success = {'scope':'conditional-accounting', 'request':base,
               'obligations':['parent-and-resolutions','funding-and-other-mechanisms',
                              'authorization-and-digests','block-framing-and-acceptance'],
               'rows':trace, 'grossFees':'3','voluntary':'12','coinbaseVoluntary':'1',
               'mandatory':'1','miner':'2','scheduled':'10','additional':'0','subsidy':'10',
               'deposits':'2','afterPayout':'100','afterFees':'101','childReserve':'113',
               'physicalDelta':'-5','issuedDelta':'-3','reserveDelta':'13',
               'balances':['0','0','0','0','95','2','0']}
    # Change only the first ordinary source. The unmodified witness must
    # immediately follow the four refusals in the same fee probe batch.
    rows = []
    for name, effect, auth in (
        ('legacy-output', transparent.payload(outs=[transparent.legacy(0, b'\x6a')]), None),
        ('pq-output', transparent.payload(pouts=[transparent.pq(0)]), None),
        ('pq-input', transparent.payload(pins=[transparent.inp(9)]), transparent.record()),
        ('mixed-inputs', transparent.payload(ins=[transparent.inp(3)], pins=[transparent.inp(4)]),
         transparent.record() + transparent.record()),
    ):
        value = deepcopy(parsed[1]['value'])
        value['effects'].insert(0, ['0', '0', effect.hex()])
        if auth is not None:
            value['auths'].insert(0, ['0', '0', auth.hex()])
        raw = wire.encode(value)
        request = deepcopy(base)
        request['transactions'][1]['source'] = {'bytes': raw.hex(), 'start': '0', 'limit': str(len(raw))}
        rows.append({'id': 'bound-transparent-' + name, 'family': 'transparent-body',
                     'request': request, 'expected': {'error': 'transparent'}})
    rows.append({'id':'bound-witness-a','family':'witness-byte','request':base,'expected':success})
    def fault(name, family, mutate, error):
        request = deepcopy(base)
        mutate(request)
        rows.append({'id':name,'family':family,'request':request,'expected':{'error':error}})
    fault('bound-empty','shape',lambda x:x.update(transactions=[]),'shape')
    fault('bound-ordinal','occurrence',lambda x:x['transactions'][1].update(ordinal='2'),'ordinal')
    def move_coinbase(request):
        txs = request['transactions']
        txs[0], txs[1] = txs[1], txs[0]
        txs[0]['ordinal'], txs[1]['ordinal'] = '0', '1'
    fault('bound-coinbase-nonfirst','shape',move_coinbase,'shape')
    fault('bound-missing-coinbase','shape',lambda x:x['transactions'][0].update(source=sources[1]),'shape')
    fault('bound-multiple-coinbase','shape',lambda x:x['transactions'][1].update(source=sources[0]),'shape')
    fault('bound-opposite-imbalances','balance',
          lambda x:(x['transactions'][1].update(source=tx([(4,2),(5,-1)])),
                    x['transactions'][2].update(source=tx([(5,-1)]))),
          'balance')
    fault('transport-reserve','transport',lambda x:x.update(reserve=str(1<<63)),'transport')
    fault('transport-amount','transport',lambda x:x['balances'].__setitem__(1,'-0'),'transport')
    fault('transport-ordinal','transport',lambda x:x['transactions'][0].update(ordinal='00'),'transport')
    fault('transport-cut','transport',lambda x:x['context'].update(parentId='00'*31),'transport')
    fault('transport-extra','transport',lambda x:x.update(fees='3'),'transport')
    fault('transport-wide-id','transport',lambda x:x['funding'].update(deposits=[[str(1<<64),'2']]),'transport')
    fault('bound-overflow-height','context',lambda x:x['context'].update(parent='4294967295',height='4294967296'),'unresolvedCandidate')
    fault('bound-inactive-before','context',lambda x:x['context'].update(activation='501'),'inactive')
    fault('bound-max-subsidy','context',lambda x:x['context'].update(maxSubsidy=str(MAX+1)),'invalidDeployment')
    fault('bound-negative-parent','reserve',lambda x:x.update(reserve='-1'),'reserve')
    fault('bound-omitted-occurrence','occurrence',lambda x:x['transactions'].pop(2),'ordinal')
    fault('bound-duplicate-ordinal','occurrence',lambda x:x['transactions'][2].update(ordinal='1'),'ordinal')
    fault('bound-v7-previous','occurrence',
          lambda x:x['transactions'][1].update(previous=[{'txid':'00'*32,'index':'0','value':'0','script':'','created':'1'}]),
          'previous')
    fault('bound-stale-parent','context',lambda x:x['funding']['cut'].update(parentId='22'*32),'context')
    fault('bound-missing-funding','context',lambda x:x.update(funding=None),'context')
    fault('bound-wrong-profile','context',lambda x:x['context'].update(profile='00'*32),'context')
    fault('bound-wrong-height','context',lambda x:x['context'].update(height='501'),'unresolvedCandidate')
    fault('bound-wrong-subsidy','funding',lambda x:x['funding'].update(subsidy='11'),'funding')
    fault('bound-same-total-deposits','funding',lambda x:x['funding'].update(deposits=[['1','2']]),'funding')
    fault('bound-wrong-collection','collection',
          lambda x:x['transactions'][0].update(source=tx([(1,7),(4,-10),(5,4),(6,-1)],coinbase=True,flags=2)),
          'collection')
    fault('bound-double-mandatory','coinbase',
          lambda x:x['transactions'][0].update(source=tx([(1,6),(4,-8),(5,3),(6,-1)],coinbase=True,flags=2)),
          'coinbaseDelta')
    fault('bound-double-voluntary','coinbase',
          lambda x:x['transactions'][0].update(source=tx([(1,5),(4,-6),(5,3),(6,-2)],coinbase=True,flags=2)),
          'coinbaseDelta')
    fault('bound-wrong-cb-subsidy','funding',
          lambda x:x['transactions'][0].update(source=tx([(1,7),(4,-9),(5,3),(6,-1)],coinbase=True,subsidy=11,flags=2)),
          'funding')
    fault('bound-invalid-cb-payload','coinbase',
          lambda x:x['transactions'][0].update(source=tx([(1,7),(4,-9),(5,3),(6,-1)],
                                                        coinbase=True,flags=2,payload=b'')),
          'coinbasePayload')
    fault('bound-wrong-cb-height','funding',
          lambda x:x['transactions'][0].update(source=tx([(1,7),(4,-9),(5,3),(6,-1)],coinbase=True,height=501,flags=2)),
          'funding')
    fault('bound-transparent-unresolved','scope',
          lambda x:x['transactions'][1].update(source=source([(0,0,1),(5,0,-1)],[(0,0,b'')])),
          'transparent')
    fault('bound-excess-reserve','reserve',lambda x:x.update(reserve=str(MAX)),'reserve')
    fault('bound-invalid-pool','pools',lambda x:x['balances'].__setitem__(4,'0'),'pools')
    fault('bound-pool-individual-over','pools',lambda x:x['balances'].__setitem__(0,str(MAX+1)),'pools')
    fault('bound-pool-total-over','pools',
          lambda x:x.update(balances=[str(MAX),'1','0','0','100','0','0']),'pools')
    fault('bound-invalid-deployment','context',lambda x:x['context'].update(activation='480'),'invalidDeployment')
    fault('bound-inactive','context',lambda x:x['context'].update(activation=None),'inactive')
    fault('bound-unresolved-mechanism','context',lambda x:x['funding'].update(mechanisms='other'),'context')
    fault('bound-direction-output','direction',
          lambda x:x['transactions'][0].update(source=tx([(1,7),(4,-9),(5,3),(6,-1)],coinbase=True,flags=0)),
          'direction')
    fault('bound-direction-input','direction',
          lambda x:x['transactions'][1].update(source=tx([(4,1),(5,-1)],flags=2)),
          'direction')
    fault('bound-reserve-one-over','reserve',lambda x:x.update(reserve=str(MAX-12)),'reserve')
    def reordered(request):
        txs = request['transactions']
        txs[1],txs[3] = txs[3],txs[1]
        for i, t in enumerate(txs):
            t['ordinal'] = str(i)
    ordered = deepcopy(base)
    reordered(ordered)
    ordered_expected = ref.observe(ordered)
    if ordered_expected.get('grossFees') != '3':
        raise ValueError('reordered occurrence arithmetic differs')
    rows.append({'id':'bound-reordered-occurrences','family':'occurrence','request':ordered,'expected':ordered_expected})

    exact = deepcopy(base)
    exact['reserve'] = str(MAX-13)
    exact_expected = ref.observe(exact)
    if exact_expected.get('childReserve') != str(MAX):
        raise ValueError('exact reserve boundary differs')
    rows.append({'id':'bound-reserve-exact','family':'reserve','request':exact,'expected':exact_expected})

    # Source-bound coinbase payload grammar pairs.  These preserve every outer
    # accounting delta and differ only in original effect-payload bytes.
    healthy_payloads = [
        ('cb-data-94', cb(500,10,((0,2),),data=bytes(94))),
        ('cb-poll-absent', cb(500,10,((0,2),))),
        ('cb-poll-present', cb(500,10,((0,2),),signals=((1,2),(3,4)),digest=bytes(range(16)))),
    ]
    for name,payload in healthy_payloads:
        changed = deepcopy(base)
        changed['transactions'][0]['source'] = tx([(1,7),(4,-9),(5,3),(6,-1)],
                                                   coinbase=True,flags=2,payload=payload)
        expected = ref.observe(changed)
        if expected.get('scope') != 'conditional-accounting':
            raise ValueError(name + ' unexpectedly rejected')
        rows.append({'id':name,'family':'coinbase-tail','request':changed,'expected':expected})
    for name,payload in [
        ('cb-data-95',cb(500,10,((0,2),),data=bytes(95))),
        ('cb-poll-missing',cb(500,10,((0,2),),signals=((1,2),))[:-16]),
        ('cb-poll-unexpected',cb(500,10,((0,2),))+bytes(16)),
        ('cb-signals-duplicate',cb(500,10,((0,2),),signals=((1,2),(1,3)))),
        ('cb-signals-descending',cb(500,10,((0,2),),signals=((2,2),(1,3)))),
        ('cb-deposits-duplicate',cb(500,10,((0,1),(0,1)))),
        ('cb-deposits-descending',cb(500,10,((1,1),(0,1)))),
        ('cb-deposit-zero',cb(500,10,((0,0),))),
        ('cb-deposit-exceeds-subsidy',cb(500,10,((0,11),))),
        ('cb-deposit-over-max',cb(500,MAX,((0,MAX+1),))),
        ('cb-deposit-unassigned',cb(500,10,((2,2),))),
        ('cb-deposit-noncanonical-count',cb(500,10,((0,2),))[:12]+b'\xfd\x01\x00'+cb(500,10,((0,2),))[13:]),
    ]:
        fault(name,'coinbase-payload',
              lambda x,payload=payload:x['transactions'][0].update(source=tx(
                  [(1,7),(4,-9),(5,3),(6,-1)],coinbase=True,flags=2,payload=payload)),
              'coinbasePayload')
    assigned = deepcopy(base)
    assigned['funding']['deposits'] = [['1','2']]
    assigned['transactions'][0]['source'] = tx([(1,7),(4,-9),(5,3),(6,-1)],coinbase=True,
                                                deposits=((1,2),),flags=2)
    assigned_expected = ref.observe(assigned)
    if assigned_expected.get('scope') != 'conditional-accounting':
        raise ValueError('assigned lockbox witness rejected')
    rows.append({'id':'cb-assigned-lockbox-one','family':'coinbase-payload','request':assigned,'expected':assigned_expected})

    # ZIP 219 forbids negative Sapling balances and coinbase Sapling outputs
    # even when the declared deltas sum to zero.
    sap_e,sap_a = shielded.sapling(1,1)
    raw = shielded.envelope(pairs=[(2,0,sap_e,sap_a),(4,0,*shielded.orchard(1))],
                            deltas=[(2,0,-1),(4,0,2),(5,0,-1)])
    sap_source = {'bytes':raw.hex(),'start':'0','limit':str(len(raw))}
    fault('bound-zip219-negative','zip219',lambda x:x['transactions'][1].update(source=sap_source),'zip219')
    sap_e,sap_a = shielded.sapling(0,1)
    raw = shielded.envelope(pairs=[(2,0,sap_e,sap_a),(4,0,*shielded.orchard(1,flags=2))],
                            deltas=[(1,0,7),(4,0,-9),(5,0,3),(6,0,-1)],
                            extra_effects=[('1','0',cb(500,10,((0,2),)).hex())])
    sap_cb = {'bytes':raw.hex(),'start':'0','limit':str(len(raw))}
    fault('bound-zip219-coinbase-output','zip219',lambda x:x['transactions'][0].update(source=sap_cb),'zip219')
    sap_e,sap_a = shielded.sapling(1,1)
    raw = shielded.envelope(pairs=[(2,0,sap_e,sap_a),(3,0,*shielded.orchard(1)),
                                   (4,0,*shielded.orchard(1,seed=160))],
                            deltas=[(2,0,MAX),(3,0,MAX),(4,0,-MAX),(5,0,-MAX)])
    overgross = {'bytes':raw.hex(),'start':'0','limit':str(len(raw))}
    # Its exact map is balanced. Together with the other ordinary rows,
    # the explicit fees exceed the independent block reserve limit.
    fault('bound-balanced-prefix-overgross','gross',
          lambda x:x['transactions'][1].update(source=overgross),'reserve')
    # The deltas balance and the Ironwood output is well formed, but the
    # transparent effect still lacks a source projection.
    raw = shielded.envelope(pairs=[(4,0,*shielded.orchard(1,flags=2))],
                            deltas=[(0,0,-1),(1,0,7),(4,0,-8),(5,0,3),(6,0,-1)],
                            extra_effects=[('0','0',''),('1','0',cb(500,10,((0,2),)).hex())])
    transparent_cb = {'bytes':raw.hex(),'start':'0','limit':str(len(raw))}
    fault('bound-transparent-balanced-bypass','scope',
          lambda x:x['transactions'][0].update(source=transparent_cb),'transparent')

    b = deepcopy(base)
    b['context']['maxSubsidy'] = '12'
    b['funding'].update(cut=deepcopy(b['context']), subsidy='1', deposits=[])
    bsrc = [tx([(1,-5),(4,-5),(5,10)],coinbase=True,subsidy=1,deposits=(),flags=2),
            tx([(4,10),(5,-10)])]
    b['transactions'] = [{'ordinal':str(i),'source':s,'previous':[]} for i,s in enumerate(bsrc)]
    b_expected = ref.observe(b)
    if {k:b_expected.get(k) for k in ('grossFees','mandatory','miner','voluntary','subsidy','childReserve')} != {
            'grossFees':'10','mandatory':'6','miner':'4','voluntary':'0','subsidy':'1','childReserve':'106'}:
        raise ValueError('negative coinbase witness arithmetic differs')
    rows.append({'id':'bound-witness-b','family':'witness-byte','request':b,'expected':b_expected})

    def cursor(raw):
        return {'bytes':raw.hex(), 'start':'0', 'limit':str(len(raw))}
    cb_input = bytes(32) + bytes.fromhex('ffffffff0302f401ffffffff')
    output = (12).to_bytes(8,'little',signed=True) + b'\x00'
    cb_raw = legacy.v6_bytes(inputs=[cb_input],outputs=[output])
    def ordinary(version, tag):
        raw = legacy.v6_bytes(inputs=[legacy._input(tag)])
        if version == 5:
            raw = bytes.fromhex('050000800a27a726') + raw[8:-1]
        prev = {'txid':legacy._input(tag)[:32].hex(),
                'index':str(int.from_bytes(legacy._input(tag)[32:36],'little')),
                'value':'1','script':'','created':'499'}
        return cursor(raw), [prev]
    mix = deepcopy(base)
    mix['balances'] = ['10','0','0','0','100','0','0']
    mix['funding']['deposits'] = []
    v5,p5 = ordinary(5,3)
    v6,p6 = ordinary(6,4)
    mix['transactions'] = [
        {'ordinal':'0','source':cursor(cb_raw),'previous':[]},
        {'ordinal':'1','source':v5,'previous':p5},
        {'ordinal':'2','source':v6,'previous':p6},
        {'ordinal':'3','source':sources[3],'previous':[]}]
    mix_expected = ref.observe(mix)
    if {k:mix_expected.get(k) for k in ('grossFees','mandatory','voluntary','coinbaseVoluntary','childReserve','issuedDelta')} != {
            'grossFees':'3','mandatory':'1','voluntary':'11','coinbaseVoluntary':'0','childReserve':'112','issuedDelta':'-2'}:
        raise ValueError('mixed legacy witness arithmetic differs')
    rows.append({'id':'bound-legacy-mixed','family':'mixed-byte','request':mix,'expected':mix_expected})
    witness_a = deepcopy(mix)
    witness_a['transactions'][0]['source'] = sources[0]
    witness_a['funding']['deposits'] = [['0','2']]
    a_expected = ref.observe(witness_a)
    if {k:a_expected.get(k) for k in ('grossFees','mandatory','miner','voluntary','coinbaseVoluntary',
                                       'subsidy','childReserve','physicalDelta','issuedDelta')} != {
            'grossFees':'3','mandatory':'1','miner':'2','voluntary':'12','coinbaseVoluntary':'1',
            'subsidy':'10','childReserve':'113','physicalDelta':'-5','issuedDelta':'-3'}:
        raise ValueError('mixed witness A arithmetic differs')
    rows.append({'id':'bound-mixed-witness-a','family':'witness-byte','request':witness_a,'expected':a_expected})
    two = deepcopy(mix)
    two_raw = legacy.v6_bytes(inputs=[legacy._input(3),legacy._input(4)])
    two['transactions'] = [
        {'ordinal':'0','source':cursor(cb_raw),'previous':[]},
        {'ordinal':'1','source':cursor(two_raw),'previous':p5+p6},
        {'ordinal':'2','source':sources[3],'previous':[]}]
    two_expected = ref.observe(two)
    if two_expected.get('grossFees') != '3':
        raise ValueError('two-input legacy witness rejected')
    rows.append({'id':'mixed-two-input-ordered','family':'mixed-occurrence','request':two,'expected':two_expected})
    swap = deepcopy(two)
    swap['transactions'][1]['previous'].reverse()
    rows.append({'id':'mixed-two-input-swapped','family':'mixed-occurrence','request':swap,'expected':{'error':'previous'}})
    def changed_case(name, original, mutate, reason):
        request = deepcopy(original)
        mutate(request)
        rows.append({'id':name, 'family':'checked-stages', 'request':request, 'expected':{'error':reason}})
    changed_case('transport-prev-index', two,
                 lambda x:x['transactions'][1]['previous'][0].update(index=str(1<<32)), 'transport')
    changed_case('mixed-bad-operand', two, lambda x:(
        x['transactions'][1]['previous'][0].update(value='-1'),
        x['transactions'][1]['previous'][1].update(value='3')), 'legacyAmounts')
    changed_case('legacy-underclaim', mix, lambda x:x['transactions'][0].update(
        source=cursor(legacy.v6_bytes(inputs=[cb_input],outputs=[(11).to_bytes(8,'little')+b'\0']))), 'legacyClaim')
    changed_case('legacy-overclaim', mix, lambda x:x['transactions'][0].update(
        source=cursor(legacy.v6_bytes(inputs=[cb_input],outputs=[(13).to_bytes(8,'little')+b'\0']))), 'legacyClaim')
    changed_case('bound-final-issued-over', mix, lambda x:(
        x.update(balances=[str(MAX-100),'0','0','0','100','0','0']),
        x['transactions'][3].update(source=sources[1])), 'pools')
    # The probe displays parent-plus-prefix for diagnostics. Only the signed
    # changes and installed child are checked; the temporary M+9 is permitted.
    high = deepcopy(success)
    high['request']['balances'][4] = str(MAX)
    for row, delta in zip(high['rows'], (9, 8, 7, -5), strict=True):
        row['after'][4] = str(MAX + delta)
    high['balances'][4] = str(MAX - 5)
    rows.append({'id':'bound-prefix-over', 'family':'checked-stages',
                 'request':high['request'], 'expected':high})
    changed_case('bound-aggregate-over', mix, lambda x:x['transactions'][1]['previous'][0].update(
        value=str(MAX)), 'reserve')
    changed_case('bound-subsidy-self-reference', base, lambda x:(
        x['funding'].update(subsidy='11'),
        x['transactions'][0].update(source=tx([(1,8),(4,-10),(5,3),(6,-1)],coinbase=True,subsidy=11,flags=2))),
        'funding')
    # A nonzero byte offset and two equal-size transactions with the same fee
    # do not authorize a replacement at either occurrence.
    guarded = deepcopy(witness_a)
    for item in guarded['transactions']:
        s = item['source']
        s.update(bytes='aabb'+s['bytes']+'ee', start='2', limit=str(2+int(s['limit'])))
    rows.append({'id':'mixed-guarded-spans','family':'mixed-occurrence','request':guarded,
                 'expected':ref.observe(guarded)})
    distinct = deepcopy(base)
    distinct['transactions'][1]['source']['bytes'] = distinct['transactions'][1]['source']['bytes'][:24] + '01000000' + distinct['transactions'][1]['source']['bytes'][32:]
    rows.append({'id':'same-size-same-fee','family':'occurrence','request':distinct,
                 'expected':ref.observe(distinct)})

    zero_d1 = deepcopy(b)
    zero_d1['context']['maxSubsidy'] = '120'
    zero_d1['funding'].update(cut=deepcopy(zero_d1['context']),subsidy='10',deposits=[['0','4']])
    zero_d1['transactions'][0]['source'] = tx([(4,-10),(5,10)],coinbase=True,subsidy=10,
                                               deposits=((0,4),),flags=2)
    zero_expected = ref.observe(zero_d1)
    if zero_expected.get('scope') != 'conditional-accounting':
        raise ValueError('omitted coinbase contribution rejected')
    rows.append({'id':'bound-omitted-coinbase-delta','family':'coinbase-identity',
                 'request':zero_d1,'expected':zero_expected})
    for name, changes, total, cbtotal in [
        ('bound-coinbase-removal-only',[(0,[(1,7),(4,-9),(5,3),(6,-1)]),
                                       (3,[(4,1),(5,-1)])], '1','1'),
        ('bound-ordinary-removal-only',[(0,[(1,7),(4,-10),(5,3)])], '11','0'),
    ]:
        changed = deepcopy(base)
        for index,deltas in changes:
            changed['transactions'][index]['source'] = tx(deltas,coinbase=index==0,flags=2 if index==0 else 3)
        expected = ref.observe(changed)
        if (expected.get('voluntary'),expected.get('coinbaseVoluntary')) != (total,cbtotal):
            raise ValueError(name + ' inventory differs')
        rows.append({'id':name,'family':'voluntary-byte','request':changed,'expected':expected})
    # Deterministic full byte-backed pairs at each fee remainder. Expected
    # accounting scalars are the frozen, independently calculated table.
    table = [0,0,1,1,2,3,3,4,4,5]
    for n, mandatory in enumerate(table):
        generated = deepcopy(base)
        d1 = 8-mandatory
        out = d1+n-1
        cb_deltas = ([(1,d1)] if d1 else []) + [(4,-out)] + ([(5,n)] if n else []) + [(6,-1)]
        ordinary_deltas = [(4,n+2)] + ([(5,-n)] if n else []) + [(6,-2)]
        generated['transactions'] = [
            {'ordinal':'0','source':tx(cb_deltas,coinbase=True,flags=2),'previous':[]},
            {'ordinal':'1','source':tx(ordinary_deltas),'previous':[]}]
        expected = ref.observe(generated)
        if {k:expected.get(k) for k in ('grossFees','mandatory','miner','voluntary','childReserve')} != {
                'grossFees':str(n),'mandatory':str(mandatory),'miner':str(n-mandatory),
                'voluntary':'3','childReserve':str(103+mandatory)}:
            raise ValueError('generated aggregate rounding differs')
        rows.append({'id':f'bound-round-{n}','family':'rounding-byte','request':generated,'expected':expected})
    for height, parent, additional in ((599,100,0),(600,100,1),(601,100,1),(600,0,0)):
        timing = deepcopy(base)
        timing['context']['parent'] = str(height-1)
        timing['context']['height'] = str(height)
        timing['funding']['cut'] = deepcopy(timing['context'])
        timing['funding']['subsidy'] = str(10+additional)
        timing['reserve'] = str(parent)
        timing['transactions'][0]['source'] = tx(
            [(1,7+additional),(4,-9-additional),(5,3),(6,-1)],
            coinbase=True,height=height,subsidy=10+additional,flags=2)
        expected = ref.observe(timing)
        if (expected.get('additional'),expected.get('childReserve')) != (
                str(additional),str(parent-additional+13)):
            raise ValueError('parent-only reissuance differs')
        rows.append({'id':f'bound-reissue-{height}-parent-{parent}',
                     'family':'reserve-timing-byte','request':timing,'expected':expected})
    huge = deepcopy(base)
    huge['context'].update(parent='599',height='600')
    huge['funding'].update(cut=deepcopy(huge['context']),subsidy='11')
    huge['balances'][4] = '2000000'
    huge['transactions'][0]['source'] = tx([(1,8),(4,-10),(5,3),(6,-1)],
                                          coinbase=True,height=600,subsidy=11,flags=2)
    huge['transactions'][3]['source'] = tx([(4,1000001),(5,-1),(6,-1000000)])
    huge_expected = ref.observe(huge)
    if (huge_expected.get('additional'),huge_expected.get('childReserve')) != ('1','1000101'):
        raise ValueError('current removal affected same-block payout')
    rows.append({'id':'bound-reissue-huge-current','family':'reserve-timing-byte','request':huge,'expected':huge_expected})
    later = deepcopy(huge)
    later['context'].update(parent='600',height='601')
    later['funding']['cut'] = deepcopy(later['context'])
    later['reserve'] = huge_expected['childReserve']
    later_additional = 803
    later['funding']['subsidy'] = str(10+later_additional)
    later['transactions'][0]['source'] = tx([(1,7+later_additional),(4,-9-later_additional),(5,3),(6,-1)],
                                            coinbase=True,height=601,subsidy=10+later_additional,flags=2)
    later_expected = ref.observe(later)
    if later_expected.get('additional') != str(later_additional):
        raise ValueError('prior removal did not affect next payout')
    rows.append({'id':'bound-reissue-huge-next','family':'reserve-timing-byte','request':later,'expected':later_expected})
    for name, mutate, reason in [
        ('mixed-previous-swap',lambda x:x['transactions'][1].update(previous=deepcopy(p6)),'previous'),
        ('mixed-previous-future',lambda x:x['transactions'][1]['previous'][0].update(created='500'),'previous'),
        ('mixed-previous-negative',lambda x:x['transactions'][1]['previous'][0].update(value='-1'),'legacyAmounts'),
    ]:
        changed = deepcopy(mix)
        mutate(changed)
        rows.append({'id':name,'family':'mixed-occurrence','request':changed,'expected':{'error':reason}})
    # The other pool funds the fee and supplies both global directions.
    # Within each pair, the only changed byte is the target's flags.
    for pool, flags in ((3, (0, 2)), (4, (0, 2, 4, 6))):
        other = 7 - pool
        for flag in flags:
            subject = 'orchard' if pool == 3 else 'ironwood'
            pairs = [(k, 0, *shielded.orchard(1, seed=100 if k == 3 else 160,
                                              flags=flag if k == pool else 3)) for k in (3, 4)]
            req = deepcopy(base)
            req['transactions'][1]['source'] = cursor(shielded.envelope(
                pairs=pairs, deltas=[(other, 0, 1), (5, 0, -1)]))
            if other == 3:
                req['balances'][3] = '100'
            expected = {'error': 'direction'}
            if flag in (2, 6):
                expected = ref.observe(req)
                if [expected.get(k) for k in ('grossFees', 'voluntary', 'mandatory', 'childReserve')] != [
                        '3', '12', '1', '113']:
                    raise ValueError('enabled bundle changed witness arithmetic')
            rows.append({'id': f'{subject}-zero-flags-{flag}', 'family': 'bundle-direction',
                         'request': req, 'expected': expected})
    for label, amount in (('over', '11'), ('negative', '-1')):
        fault('funding-expected-' + label, 'funding-stage',
              lambda q: q['funding'].update(deposits=[['0', amount]]), 'funding')
    fault('reserve-before-funding', 'funding-stage',
          lambda q: (q.update(reserve=str(MAX)), q['funding'].update(deposits=[['0', '-1']])), 'reserve')
    rows.extend(_legacy_coinbases(mix, mix_expected, cb_input, output))
    rows.extend(_transport_cases(base, mix))
    return rows


def _legacy_coinbases(mix, expected, cb_input, output):
    def source_for(version, **options):
        raw = legacy.v6_bytes(inputs=[cb_input], outputs=[output], **options)
        if version == 5:
            # Same counted sections through Orchard, no Ironwood section.
            raw = bytes.fromhex('050000800a27a726') + raw[8:-1]
        return {'bytes': raw.hex(), 'start': '0', 'limit': str(len(raw))}

    def pair(name, version, src, rejection=None):
        request = deepcopy(mix)
        request['transactions'][0]['source'] = src
        if rejection:
            result = {'error': rejection}
        else:
            # Zero shielded amounts leave the original transparent claim intact.
            result = deepcopy(expected)
            result['request'] = request
            result['rows'][0]['version'] = str(version)
        return {'id': name, 'family': 'legacy-coinbase', 'request': request, 'expected': result}

    for version in (5, 6):
        for pool in (('orchard',) if version == 5 else ('orchard', 'ironwood')):
            for flag in (2, 3):
                src = source_for(version, **{pool + '_actions': [legacy._action(71)], pool + '_flags': flag})
                yield pair(f'v{version}-cb-{pool}-{flag}', version, src, 'previous' if flag == 3 else None)
        yield pair(f'v{version}-cb-no-spends', version, source_for(version))
        spend = source_for(version, spends=[legacy._spend(7)], sapling_anchor=bytes(32),
                           spend_proofs=[bytes(192)], spend_signatures=[bytes(64)], sapling_binding=bytes(64))
        yield pair(f'v{version}-cb-sapling-spend', version, spend, 'previous')
        # The standalone legacy adapter does not apply the active ZIP 219 overlay.
        out = source_for(version, sapling_outputs=[legacy._sapling_output(9)],
                         output_proofs=[bytes(192)], sapling_binding=bytes(64))
        yield pair(f'v{version}-cb-sapling-output', version, out, 'zip219')
        for kind, src in (('output', out), ('spend', spend)):
            req = {'mode': 'legacy', 'source': src, 'height': '500', 'previous': []}
            fields = expected['rows'][0]
            result = {'scope': 'legacy-observation', 'request': req, 'version': str(version),
                      **{k: fields[k] for k in ('coinbase', 'fee', 'flows', 'grossIn', 'grossOut')}}
            yield {'id': f'legacy-v{version}-sapling-{kind}', 'family': 'legacy-adapter', 'request': req,
                   'expected': result if kind == 'output' else {'error': 'previous'}}


def _transport_cases(base, mix):
    def bad(name, request):
        return {'id': 'transport-' + name, 'family': 'nested-transport', 'request': request,
                'expected': {'error': 'transport'}}

    for name, change in (
        ('extra-cuts', lambda q: (q['context'].update(unexpected=True),
                                  q['funding']['cut'].update(unexpected=True))),
        ('extra-funding', lambda q: q['funding'].update(unexpected=True)),
        ('extra-occurrence', lambda q: q['transactions'][1].update(unexpected=True)),
        ('extra-cursor', lambda q: q['transactions'][1]['source'].update(unexpected=True)),
        ('missing-revision', lambda q: q['context'].pop('revision')),
        ('funding-cut-only', lambda q: q['funding']['cut'].update(unexpected=True)),
        ('cut-array', lambda q: q.update(context=[])),
        ('cut-label', lambda q: q['context'].update(profile=False)),
        ('cut-revision', lambda q: q['funding']['cut'].update(revision=None)),
        ('activation-number', lambda q: q['context'].update(activation=500)),
        ('balance-string', lambda q: q.update(balances='0000000')),
        ('balance-count', lambda q: q['balances'].pop()),
        ('funding-list', lambda q: q.update(funding=[])),
        ('mechanisms-null', lambda q: q['funding'].update(mechanisms=None)),
        ('deposit-map', lambda q: q['funding'].update(deposits={})),
        ('pair-string', lambda q: q['funding'].update(deposits=['02'])),
        ('pair-object', lambda q: q['funding'].update(deposits=[{'0': 0, '2': 2}])),
        ('empty-pair', lambda q: q['funding'].update(deposits=[[]])),
        ('short-pair', lambda q: q['funding'].update(deposits=[['0']])),
        ('long-pair', lambda q: q['funding'].update(deposits=[['0', '2', '3']])),
        ('deposit-key', lambda q: q['funding'].update(deposits=[['00', '2']])),
        ('deposit-sign', lambda q: q['funding'].update(deposits=[['0', '-0']])),
        ('deposit-overflow', lambda q: q['funding'].update(deposits=[['0', str(1 << 63)]])),
        ('transactions-object', lambda q: q.update(transactions={})),
        ('occurrence-null', lambda q: q['transactions'].__setitem__(1, None)),
        ('cursor-array', lambda q: q['transactions'][1].update(source=[])),
        ('previous-object', lambda q: q['transactions'][1].update(previous={})),
        ('unsupported-mode', lambda q: q.update(mode='proposal')),
        ('mode-array', lambda q: q.update(mode=[])),
    ):
        request = deepcopy(base)
        change(request)
        yield bad(name, request)
    for name, change in (
        ('extra-previous', lambda p: p.update(unexpected=True)),
        ('missing-script', lambda p: p.pop('script')),
        ('created-overflow', lambda p: p.update(created=str(1 << 32))),
        ('value-underflow', lambda p: p.update(value=str(-(1 << 63) - 1))),
        ('script-case', lambda p: p.update(script='AB')),
        ('txid-length', lambda p: p.update(txid='00')),
    ):
        request = deepcopy(mix)
        change(request['transactions'][1]['previous'][0])
        yield bad(name, request)
    source = mix['transactions'][1]['source']
    yield bad('previous-list-entry', {'mode': 'legacy', 'height': '500', 'source': source, 'previous': [[]]})
    yield bad('legacy-height', {'mode': 'legacy', 'height': str(1 << 32), 'source': source, 'previous': []})
    yield bad('declared-extra', {'mode': 'declared', 'source': source, 'height': '500'})
    yield bad('decimal-limit', {'mode': 'declared', 'source': dict(source, limit=str(1 << 64))})
    yield bad('short-hex', {'mode': 'declared', 'source': dict(source, bytes='a')})
    yield bad('root-array', [])
    yield bad('root-null', None)


def model_cases():
    return [row for row in cases(True) if row['request'].get('kind') == 'arithmetic']


def observed(row):
    req = row['request']
    try:
        return ref.accounting(**{k:v for k,v in req.items() if k != 'kind'})
    except ref.Invalid as exc:
        return {'error':str(exc)}


def inventory(rows):
    return [{'id':row['id'], 'family':row['family'], 'hash':canonical_hash(row['request']),
             'expectedHash':canonical_hash(row['expected'])} for row in rows]


def validate_inventory(rows):
    manifest = json.loads(FIXTURE.read_text())
    actual, models = inventory(rows), model_cases()
    if (len({item['id'] for item in actual}) != len(actual) or actual != manifest['requests']
            or inventory(models) != manifest['models']):
        raise ValueError('fees corpus inventory mismatch')
    for row in rows:
        if ref.observe(row['request']) != row['expected']:
            raise ValueError('reference mismatch: ' + row['id'])
    for row in models:
        if observed(row) != row['expected']:
            raise ValueError('arithmetic mismatch: ' + row['id'])
    return {item['id']: item['hash'] for item in actual}
