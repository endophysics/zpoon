"""Deterministic source-backed typed-coin requests and separating controls."""
from copy import deepcopy

import fees_cases
import sprout_cases
import v7_digest_reference as digest
import v7_transparent_cases as tr
import v6_reference as legacy
import v7_reference as wire
import typed_coin_reference as ref


def _source(raw):
    return {'bytes':raw.hex(), 'start':'0', 'limit':str(len(raw))}


def _coin(seed=9, value=20, *, kind='legacy', created=300, coinbase=False, version=5):
    c = {'hash':tr.data(seed,32).hex(),'index':'0','kind':kind,'value':str(value),
         'created':str(created),'coinbase':coinbase,'version':str(version),'creator':None}
    if kind == 'legacy': c['script']='51'
    else: c.update(format='0',scheme='1',commitment=tr.data(seed+20,32).hex())
    return c


def _sprout_origin(version, coinbase=False):
    # Source-format witness, not a claim that this transaction was mined.
    # A raw number >= 2 selects the unflagged effective-V2 JoinSplit layout.
    previous = bytes(32) + b'\xff'*4 if coinbase else b'\x11'*32 + bytes(4)
    script = b'\x51\x00' if coinbase else b''  # OP_1 commits to height 1.
    raw = (version.to_bytes(4, 'little') + b'\x01' + previous +
           bytes([len(script)]) + script + b'\xff'*4 + b'\x01' +
           tr.legacy(20, b'\x51') + bytes(4) + b'\x00')
    parsed = sprout_cases._parse_transaction(raw, 0, overwinter=False)
    if parsed['stop'] != len(raw):
        raise ValueError('incomplete historical creator interval')
    projection = parsed['projection']
    source_input, = projection['inputs']
    coinbase = source_input['prevHash'] == '00'*32 and source_input['index'] == 0xffffffff
    output, = projection['outputs']
    return raw, {'hash':bytes.fromhex(projection['hash'])[::-1].hex(), 'index':'0',
                 'kind':'legacy', 'value':str(output['value']), 'script':output['scriptPubKey'],
                 'created':'1', 'coinbase':coinbase, 'version':str(projection['version']),
                 'creator':None}


def _input(c):
    return bytes.fromhex(c['hash'])+int(c['index']).to_bytes(4,'little')+b'\xff'*4


def _entry(c): return {'key':{'hash':c['hash'],'index':c['index']},'coin':deepcopy(c)}


def _old(version, coin, value=20, script=b'\x51'):
    inp = _input(coin)[:36] + b'\x00' + b'\xff'*4
    raw = legacy.v6_bytes(inputs=[inp], outputs=[tr.legacy(value,script)])
    if version == 5:
        raw = bytes.fromhex('050000800a27a726') + raw[8:-1]
    return _source(raw)


def _tx(ins=(), outs=(), pins=(), pouts=(), *, delta=0, coinbase=False, fee=0, removal=0, auth=None):
    body=tr.payload(ins,outs,pins,pouts)
    effects=[('1','0',fees_cases.cb(500,10,((0,2),)).hex())] if coinbase else []
    deltas=[]
    if coinbase: deltas.append(('1','0','8'))
    if fee: deltas.append(('5','0',str(fee if coinbase else -fee)))
    if removal: deltas.append(('6','0',str(-removal)))
    if auth is None and (ins or pins): auth=tr.record()*(len(ins)+len(pins))
    raw=tr.envelope(body,auth,delta if delta else None,extra_effects=effects,extra_deltas=deltas)
    return _source(raw)


def _request():
    base=deepcopy(next(x['request'] for x in fees_cases.bound_cases() if x['id']=='bound-witness-a'))
    base.pop('mode'); base.update(id='healthy-continuation',epoch='933566043',job='17',budget='200000',entries=[])
    base['context']['activation']='481'; base['funding']['cut']['activation']='481'
    base['balances']=['100','0','0','0','100','0','0']
    cb=_tx(outs=[tr.legacy(8,b'\x51')],delta=-8,coinbase=True)
    base['transactions']=[{'ordinal':'0','source':cb,'selection':None}]
    return base


def _add(q, source, selection=None):
    q['transactions'].append({'ordinal':str(len(q['transactions'])),'source':source,'selection':selection})


def _txid(q, source, ordinal):
    tx={'ordinal':str(ordinal),'source':source,'selection':None}
    return digest.expected(ref._digest_request(q,tx,'roots'))['txid']


def cases():
    rows=[]
    def add(family, ident, q):
        q=deepcopy(q); q['id']=ident; rows.append((family,q))
    base=_request(); add('failure-continuation','healthy-continuation',base)
    c=_coin(); q=deepcopy(base); q['entries']=[_entry(c)]
    source=_tx(ins=[_input(c)],outs=[tr.legacy(20,b'\x51')]); _add(q,source)
    add('digest-coupling','digest-coupled',q)
    add('digest-coupling','digest-retagged',q)
    changed=deepcopy(q); changed['entries'][0]['coin']['script']='52'; add('digest-coupling','digest-changed-script',changed)
    changed=deepcopy(q); changed['entries'][0]['coin']['value']='21'; add('digest-coupling','digest-changed-value',changed)
    site={'type':0,'variant':0,'kind':'legacy','index':0}
    selected=deepcopy(q); selected['transactions'][1]['selection']=site; add('signing','selected-site',selected)
    selected=deepcopy(q); selected['transactions'][1]['selection']={**site,'index':1}; add('signing','missing-site',selected)
    selected=deepcopy(q); selected['transactions'][1]['selection']={**site,'signature':'02'}; add('signing','bad-suffix',selected)
    selected=deepcopy(q); selected['transactions'][1]['source']=_tx(ins=[_input(c)],outs=[tr.legacy(20,b'\x51')],auth=tr.record(b'\x01'))
    add('signing','unsupported-metadata',selected)
    large=deepcopy(q); large['entries'][0]['coin']['value']='1000000'; large['transactions'][1]['source']=_tx(ins=[_input(c)],outs=[tr.legacy(999999,b'\x51')],delta=1,fee=1)
    # Coinbase collection must include the fee, and subsidy delta accounts for mandatory rounding.
    large['transactions'][0]['source']=_tx(outs=[tr.legacy(9,b'\x51')],delta=-9,coinbase=True,fee=1)
    large['balances'][0]='2000000'; add('amounts','gross-small-net',large)
    rounded=deepcopy(base); ca=_coin(45,10); cb=_coin(46,10)
    rounded['entries']=[_entry(ca),_entry(cb)]
    # Two unit fees collect one mandatory unit only after aggregation.
    cb_payload=fees_cases.cb(500,10,((0,2),))
    cb_effect=tr.payload(outs=[tr.legacy(9,b'\x51')])
    rounded['transactions'][0]['source']=_source(tr.envelope(cb_effect,delta=-9,
        extra_effects=[('1','0',cb_payload.hex())],extra_deltas=[('1','0','7'),('5','0','2')]))
    _add(rounded,_tx(ins=[_input(ca)],outs=[tr.legacy(9,b'\x51')],delta=1,fee=1))
    _add(rounded,_tx(ins=[_input(cb)],outs=[tr.legacy(9,b'\x52')],delta=1,fee=1))
    add('accounting','aggregate-fee-rounding',rounded)
    overflow=deepcopy(base); la=_coin(42,ref.MAX); pa=_coin(43,ref.MAX,kind='pq',created=499,version=7)
    overflow['entries']=[_entry(la),_entry(pa)]
    _add(overflow,_tx(ins=[_input(la)],pins=[_input(pa)],
                      outs=[tr.legacy(ref.MAX,b'\x51')],pouts=[tr.pq(ref.MAX)]))
    add('amounts','gross-overflow-cancelled-net',overflow)
    bad=deepcopy(q); bad['transactions'][1]['source']=_tx(ins=[_input(c)],outs=[tr.legacy(19,b'\x51')]); add('accounting','delta-mismatch',bad)
    bad=deepcopy(q); bad['entries']=[]; add('parent','missing',bad)
    bad=deepcopy(q); bad['entries'][0]['key']['index']='1'; add('parent','key-mismatch',bad)
    bad=deepcopy(q); bad['entries'][0]['coin']['created']='500'; add('parent','same-height-parent',bad)
    bad=deepcopy(q); bad['entries'][0]['coin']['creator']='0'; add('parent','fabricated-creator',bad)
    bad=deepcopy(q); bad['entries'][0]['coin']['version']='0'; add('parent','invalid-version',bad)
    bad=deepcopy(q); bad['entries'][0]['coin']['version']='7'; bad['entries'][0]['coin']['created']='480'; add('parent','v7-origin-before-activation',bad)
    bad=deepcopy(q); bad['transactions'][1]['source']=_tx(ins=[bytes(32)+b'\xff'*8],outs=[tr.legacy(20,b'\x51')]); add('consumption','null-input',bad)
    same=deepcopy(q); same['transactions'][1]['source']=_tx(ins=[_input(c)],outs=[tr.legacy(10,b'\x51'),tr.legacy(10,b'\x51')])
    add('identity','equal-output-distinct-indices',same)
    for version in (1,4,5,6,7):
        x=deepcopy(q); x['entries'][0]['coin']['version']=str(version)
        if version==7: x['entries'][0]['coin']['created']='499'
        add('parent','origin-version-'+str(version),x)
    pq=_coin(12,20,kind='pq',created=499,version=7); p=deepcopy(base); p['entries']=[_entry(pq)]
    _add(p,_tx(pins=[_input(pq)],pouts=[tr.pq(20)])); add('pq','pq-parent-spend',p)
    bad=deepcopy(p); bad['entries'][0]['coin']['scheme']='2'; add('parent','parent-unknown-scheme',bad)
    bad=deepcopy(p); bad['entries'][0]['coin']['version']='6'; add('parent','parent-pq-old-version',bad)
    wrong=deepcopy(p); wrong['transactions'][1]['source']=_tx(ins=[_input(pq)],outs=[tr.legacy(20,b'\x51')]); add('kind','wrong-kind',wrong)
    both=deepcopy(p); both['transactions'][1]['source']=_tx(ins=[_input(pq)],pins=[_input(pq)],outs=[tr.legacy(20,b'\x51')]); add('kind','cross-kind-repeat',both)
    dup=deepcopy(q); dup['transactions'][1]['source']=_tx(ins=[_input(c),_input(c)],outs=[tr.legacy(20,b'\x51')]); add('consumption','repeat-in-transaction',dup)
    dup=deepcopy(q); _add(dup,_tx(ins=[_input(c)],outs=[tr.legacy(20,b'\x52')])); add('consumption','repeat-across-transactions',dup)
    chain=deepcopy(q); ident=_txid(chain,source,1); child={'hash':ident,'index':'0'}
    _add(chain,_tx(ins=[_input(child)],outs=[tr.legacy(20,b'\x52')])); add('dependencies','two-level-chain',chain)
    forward=deepcopy(chain); forward['transactions'][1],forward['transactions'][2]=forward['transactions'][2],forward['transactions'][1]
    for i,t in enumerate(forward['transactions']): t['ordinal']=str(i)
    add('dependencies','forward-reference',forward)
    index=deepcopy(base); index['entries']=[_entry(c)]
    creator=_tx(ins=[_input(c)],outs=[tr.legacy(2,b'\x6a'),tr.legacy(8,b'\x51')],pouts=[tr.pq(10)])
    _add(index,creator); ident=_txid(index,creator,1)
    pq_child={'hash':ident,'index':'2'}
    _add(index,_tx(pins=[_input(pq_child)],pouts=[tr.pq(10,seed=50)]))
    add('index-retention','skipped-opreturn-before-pq',index)
    for height, label in ((401,'before'),(400,'at')):
        m=deepcopy(q); m['entries'][0]['coin'].update(coinbase=True,created=str(height))
        m['transactions'][1]['source']=_tx(ins=[_input(c)],outs=[],delta=20,removal=20)
        add('maturity','maturity-'+label,m)
    m=deepcopy(q); m['entries'][0]['coin'].update(coinbase=True,created='400'); add('coinbase','coinbase-spend-outputs',m)
    m=deepcopy(chain); m['transactions'][2]['source']=_tx(ins=[_input(child)],outs=[tr.legacy(19,b'\x51')]); add('failure-continuation','failed-prefix',m)
    duplicate=deepcopy(q); _add(duplicate,source); add('identity','duplicate-txid',duplicate)
    for version in (5,6):
        mixed=deepcopy(base); mixed['entries']=[_entry(c)]
        old=_old(version,c); _add(mixed,old)
        old_id=ref._frame(mixed,mixed['transactions'][1])[1]
        old_out={'hash':old_id,'index':'0'}
        modern=_tx(ins=[_input(old_out)],outs=[tr.legacy(20,b'\x52')])
        _add(mixed,modern)
        modern_out={'hash':_txid(mixed,modern,2),'index':'0'}
        _add(mixed,_old(version,modern_out,script=b'\x53'))
        add('mixed-dependencies','mixed-chain-v'+str(version),mixed)
    mixed_all=deepcopy(base); mixed_all['entries']=[_entry(c)]
    old=_old(5,c); _add(mixed_all,old)
    modern=_tx(ins=[_input({'hash':ref._frame(mixed_all,mixed_all['transactions'][1])[1],'index':'0'})],
               outs=[tr.legacy(20,b'\x52')])
    _add(mixed_all,modern)
    _add(mixed_all,_old(6,{'hash':_txid(mixed_all,modern,2),'index':'0'},script=b'\x53'))
    add('mixed-dependencies','mixed-v5-v7-v6',mixed_all)
    paying=deepcopy(rounded)
    paying['transactions'][1]['source']=_old(5,ca,9)
    paying['transactions'][2]['source']=_old(6,cb,9)
    add('accounting','mixed-legacy-fee-collection',paying)
    repeated=deepcopy(q)
    repeated['entries'].append(_entry(c))
    add('parent','duplicate-parent-key',repeated)
    split=deepcopy(p)
    disguised=deepcopy(c); disguised['hash']=pq['hash']
    split['entries'].append(_entry(disguised))
    add('kind','split-kind-parent-key',split)
    fabricated=deepcopy(q)
    fabricated['entries'][0]['coin']['created']='501'
    add('parent','future-parent',fabricated)
    old=deepcopy(q)
    old['transactions'][1]['source']=_old(6,c)
    old['transactions'][1]['selection']=site
    add('signing','legacy-selection-refused',old)
    for version in (5,6):
        old=deepcopy(q)
        s=_old(version,c)
        s['bytes']='abcd'+s['bytes']+'ff'
        s['start']='2'; s['limit']=str(int(s['limit'])+2)
        old['transactions'][1]['source']=s
        add('sources','bounded-v'+str(version),old)
        s['limit']=str(int(s['limit'])+1)
        add('sources','trailing-v'+str(version),old)
    wrong=deepcopy(base); wrong['entries']=[_entry(c)]
    producer=_tx(ins=[_input(c)],pouts=[tr.pq(20)])
    _add(wrong,producer); _add(wrong,_old(5,{'hash':_txid(wrong,producer,1),'index':'0'}))
    add('kind','legacy-consumes-created-pq',wrong)
    overw=deepcopy(base); ident=_txid(overw,overw['transactions'][0]['source'],0)
    retained=_coin(21,3); retained['hash']=ident; overw['entries']=[_entry(retained)]; add('identity','parent-overwrite',overw)
    after=deepcopy(base); other=_coin(30,20)
    later=_tx(ins=[_input(other)],outs=[tr.legacy(20,b'\x52')])
    collision=_coin(31,20); collision['hash']=_txid(after,later,2)
    after['entries']=[_entry(collision),_entry(other)]
    _add(after,_tx(ins=[_input(collision)],outs=[tr.legacy(20,b'\x51')]))
    _add(after,later); add('identity','parent-overwrite-after-spend',after)
    cbpq=deepcopy(base)
    cbpq['transactions'][0]['source']=_tx(outs=[tr.legacy(4,b'\x51')],pouts=[tr.pq(4)],delta=-8,coinbase=True)
    add('coinbase','coinbase-pq-creation',cbpq)
    same=deepcopy(cbpq); coin={'hash':_txid(same,same['transactions'][0]['source'],0),'index':'1'}
    _add(same,_tx(pins=[_input(coin)],pouts=[tr.pq(4)])); add('coinbase','same-block-coinbase-spend',same)
    for amount,label in ((0,'zero'),(ref.MAX,'maximum')):
        amount_case=deepcopy(base); cc=_coin(41,amount); amount_case['entries']=[_entry(cc)]
        amount_case['balances']=[str(ref.MAX-10),'0','0','0','0','0','0']
        _add(amount_case,_tx(ins=[_input(cc)],outs=[tr.legacy(amount,b'\x51')]))
        add('amounts','amount-'+label,amount_case)
    for label, output in [('negative',tr.legacy(-1)),('over-money',tr.pq(ref.MAX+1)),
                          ('unknown-format',tr.pq(20,fmt=1)),('unknown-scheme',tr.pq(20,scheme=2))]:
        x=deepcopy(q)
        x['transactions'][1]['source']=_tx(ins=[_input(c)],outs=[output] if label == 'negative' else (),
                                           pouts=() if label == 'negative' else [output])
        add('output-policy','output-'+label,x)
    shield=deepcopy(next(x['request'] for x in fees_cases.bound_cases() if x['id']=='bound-witness-b'))
    shield.pop('mode'); shield.update(id='',epoch='933566043',job='17',budget='200000',entries=[])
    shield['context']['activation']='481'; shield['funding']['cut']['activation']='481'
    shield['transactions']=[{'ordinal':x['ordinal'],'source':x['source'],'selection':None} for x in shield['transactions']]
    add('accounting','shielded-only',shield)
    coupled=deepcopy(shield); coupled['entries']=[_entry(c)]; coupled['balances'][0]='20'
    src=coupled['transactions'][1]['source']; size=int(src['limit'])
    budget={k:str(size) for k in ('perMap','entries','payload','totalPayload')}
    parsed=wire.observe({**src,'op':'exact','queries':[],'budget':budget})['value']
    parsed['effects'].insert(0,['0','0',tr.payload(ins=[_input(c)],outs=[tr.legacy(20,b'\x51')]).hex()])
    parsed['auths'].insert(0,['0','0',tr.record().hex()])
    coupled['transactions'][1]['source']=_source(wire.encode(parsed))
    coupled['transactions'][1]['selection']={'type':4,'variant':0,'kind':'binding','index':None}
    add('digest-coupling','shielded-site-transparent-input',coupled)
    changed=deepcopy(coupled); changed['entries'][0]['coin']['script']='52'
    add('digest-coupling','shielded-site-changed-script',changed)
    both=deepcopy(base); pq2=_coin(12,10,kind='pq',created=499,version=7); unrelated=_coin(48,7)
    both['entries']=[_entry(c),_entry(pq2),_entry(unrelated)]
    _add(both,_tx(ins=[_input(c)],pins=[_input(pq2)],outs=[tr.legacy(15,b'\x51')],pouts=[tr.pq(15)]))
    add('digest-coupling','mixed-kinds-gross',both)
    changed=deepcopy(both); changed['entries'][1]['coin']['commitment']='ab'*32
    add('digest-coupling','mixed-kinds-changed-commitment',changed)
    for version in (5,6):
        oldcb=deepcopy(base); oldcb['funding']['deposits']=[]
        dummy=bytes(32)+bytes.fromhex('ffffffff0302f401ffffffff')
        raw=legacy.v6_bytes(inputs=[dummy],outputs=[tr.legacy(10,b'\x51')])
        if version==5: raw=bytes.fromhex('050000800a27a726')+raw[8:-1]
        oldcb['transactions'][0]['source']=_source(raw)
        add('coinbase','legacy-coinbase-v'+str(version),oldcb)
    for name,key,value in [('epoch-zero','epoch','0'),('budget-small','budget','1')]:
        x=deepcopy(q); x[key]=value; add('capability',name,x)
    inactive=deepcopy(q); inactive['context']['activation']='501'; inactive['funding']['cut']['activation']='501'
    add('capability','preactivation',inactive)
    unsupported=deepcopy(q)
    unsupported['transactions'][1]['source']=_source(tr.envelope(tr.payload(ins=[_input(c)],outs=[tr.legacy(20,b'\x51')]),tr.record(),variant=1))
    add('capability','unknown-variant',unsupported)
    malformed=deepcopy(q); malformed['entries'][0]['coin']['value']='-0'; add('transport','noncanonical-amount',malformed)
    trailing=deepcopy(q); s=trailing['transactions'][1]['source']; s['bytes']+='00'; s['limit']=str(int(s['limit'])+1); add('sources','trailing-source',trailing)
    bounded=deepcopy(q); s=bounded['transactions'][1]['source']; s['bytes']='abcd'+s['bytes']+'ff'; s['start']='2'; s['limit']=str(int(s['limit'])+2); add('sources','bounded-source',bounded)

    # A fresh request must be able to consume the same original parent entry
    # after a preceding request failed after staging that consumption.
    failed=deepcopy(chain)
    failed['transactions'][2]['source']=_tx(ins=[_input({'hash':'ff'*32,'index':'1'})],outs=[tr.legacy(20,b'\x51')])
    add('failure-continuation','staged-failure',failed)
    replacement=deepcopy(q); add('failure-continuation','same-parent-replacement',replacement)

    for version in (5,6,7):
        branch=deepcopy(q)
        if version != 7: branch['transactions'][1]['source']=_old(version,c)
        source_hex=branch['transactions'][1]['source']['bytes']
        branch['transactions'][1]['source']['bytes']=source_hex[:16]+'01000000'+source_hex[24:]
        add('sources','wrong-branch-v'+str(version),branch)

    demand=deepcopy(q); demand['transactions'][1]['selection']={**site,'signature':'01'}
    add('signing','successful-demand',demand)
    exact=deepcopy(q); exact['budget']='2000000'; add('capability','budget-at-limit',exact)
    exact=deepcopy(q); exact['budget']='2000001'; add('capability','budget-over-limit',exact)

    activation=deepcopy(cbpq)
    activation['context']['activation']='500'; activation['funding']['cut']['activation']='500'
    add('coinbase','pq-at-activation',activation)

    # Height 600 allows an imported V7 coin both after activation and mature.
    mature=deepcopy(base)
    mature['context'].update(parent='599',height='600')
    mature['funding']['cut']=deepcopy(mature['context']); mature['funding']['subsidy']='11'
    mature['transactions'][0]['source']=_source(tr.envelope(
        tr.payload(outs=[tr.legacy(9,b'\x51')]),delta=-9,
        extra_effects=[('1','0',fees_cases.cb(600,11,((0,2),)).hex())],
        extra_deltas=[('1','0','9')]))
    pqcb=_coin(60,20,kind='pq',created=500,coinbase=True,version=7)
    mature['entries']=[_entry(pqcb)]
    _add(mature,_tx(pins=[_input(pqcb)],delta=20,removal=20))
    add('maturity','pq-coinbase-maturity-at',mature)
    before=deepcopy(mature); before['entries'][0]['coin']['created']='501'
    add('maturity','pq-coinbase-maturity-before',before)
    restricted=deepcopy(mature)
    restricted['transactions'][1]['source']=_tx(pins=[_input(pqcb)],pouts=[tr.pq(20)])
    add('coinbase','pq-coinbase-pq-output-restricted',restricted)

    scripts=deepcopy(base); scripts['entries']=[_entry(c)]
    pqbody=tr.pq(10); pqbody=pqbody[:10]+b'\x6a'+pqbody[11:]
    _add(scripts,_tx(ins=[_input(c)],outs=[tr.legacy(2,b'\x51'*10001),
        tr.legacy(8,b'\x51\x6a')],pouts=[pqbody]))
    add('index-retention','large-and-embedded-opreturn-before-pq',scripts)

    malformed_pq=deepcopy(p); malformed_pq['entries'][0]['coin']['commitment']='ab'*31
    add('transport','malformed-pq-commitment',malformed_pq)

    inherited=deepcopy(shield); add('accounting','negative-coinbase-contribution',inherited)
    reissue=deepcopy(next(x['request'] for x in fees_cases.bound_cases()
                         if x['id']=='bound-reissue-600-parent-100'))
    reissue.pop('mode'); reissue.update(id='',epoch='933566043',job='17',budget='200000',entries=[])
    reissue['context']['activation']='481'; reissue['funding']['cut']['activation']='481'
    reissue['transactions']=[{'ordinal':x['ordinal'],'source':x['source'],'selection':None}
                             for x in reissue['transactions']]
    src=reissue['transactions'][1]['source']; src['bytes']=src['bytes'][:24]+'01000000'+src['bytes'][32:]
    add('accounting','positive-parent-reissuance',reissue)

    old_over=deepcopy(base); a=_coin(62,ref.MAX); b=_coin(63,ref.MAX)
    old_over['entries']=[_entry(a),_entry(b)]
    old_inputs=[_input(x)[:36]+b'\x00'+b'\xff'*4 for x in (a,b)]
    _add(old_over,_source(legacy.v6_bytes(inputs=old_inputs,outputs=[tr.legacy(ref.MAX,b'\x51')])))
    add('amounts','legacy-checked-sum-overflow',old_over)

    amount_change=deepcopy(coupled); amount_change['entries'][0]['coin']['value']='21'
    src=amount_change['transactions'][1]['source']; size=int(src['limit'])
    budget={k:str(size) for k in ('perMap','entries','payload','totalPayload')}
    parsed=wire.observe({**src,'op':'exact','queries':[],'budget':budget})['value']
    parsed['deltas']=[['0','0','1'],['4','0','9'],['5','0','-10']]
    amount_change['transactions'][1]['source']=_source(wire.encode(parsed))
    add('digest-coupling','shielded-site-changed-amount',amount_change)
    for field, value, label in [('profile','00'*32,'profile'),('parentId','ff'*32,'tip'),
                                ('height','501','height')]:
        bad=deepcopy(q); bad['funding']['cut'][field]=value
        add('accounting','different-funding-'+label,bad)
    bad=deepcopy(q); bad['funding']['deposits']=[['0','3']]
    add('accounting','different-deposits',bad)
    bad=deepcopy(q); bad['transactions'][1]['ordinal']='0'
    add('sources','repeated-occurrence',bad)
    bad=deepcopy(q); bad['transactions'][0]['source']=_tx(ins=[_input(c)],outs=[tr.legacy(8,b'\x51')],delta=-8,coinbase=True)
    add('coinbase','coinbase-with-input',bad)
    bad=deepcopy(mature); bad['transactions'][1]['source']=_tx(pins=[_input(pqcb)],outs=[tr.legacy(20)])
    add('coinbase','pq-coinbase-legacy-output-restricted',bad)
    for version in (5,6):
        bad=deepcopy(p); bad['transactions'][1]['source']=_old(version,pq)
        add('kind','v'+str(version)+'-wrong-parent-kind',bad)
        # Exercise the configured historical exception, not the V7 spend rule.
        old=deepcopy(q); old['entries'][0]['coin'].update(coinbase=True,created='400')
        old['transactions'][1]['source']=_old(version,c)
        add('coinbase','v'+str(version)+'-configured-unshielded-spend',old)
    # Supplied states use source-format Sprout transactions, not authenticated
    # chain histories. All historical positive creators are unflagged at 1.
    for raw_version in (2, 3, 7, 0x7ffffffe):
        for coinbase in (False, True):
            _, origin = _sprout_origin(raw_version, coinbase)
            tag = 'sprout-raw-'+str(raw_version) + ('-coinbase' if coinbase else '')
            retained = deepcopy(base); retained['entries'] = [_entry(origin)]
            add('historical-alias-retained', tag+'-retained', retained)
            for consumer in (5, 6, 7):
                spent = deepcopy(retained)
                if consumer == 7:
                    source = (_tx(ins=[_input(origin)], delta=20, removal=20) if coinbase
                              else _tx(ins=[_input(origin)], outs=[tr.legacy(20,b'\x51')]))
                else:
                    source = _old(consumer, origin)
                _add(spent, source)
                add('historical-alias-spent', tag+'-spent-v'+str(consumer), spent)
            if coinbase:
                restricted = deepcopy(spent)
                restricted['transactions'][1]['source'] = _tx(
                    ins=[_input(origin)], outs=[tr.legacy(20,b'\x51')])
                add('historical-alias-policy', tag+'-outputs-v7', restricted)

    # These are deliberately supplied-state controls, not historical creator
    # claims. Height 2 is Overwinter, and height 481 is the selected NU8 cut.
    _, origin = _sprout_origin(7)
    for height, label in ((2,'overwinter'), (480,'before-nu8'), (481,'at-nu8')):
        for consume in (False, True):
            x = deepcopy(base); coin = deepcopy(origin); coin['created'] = str(height)
            x['entries'] = [_entry(coin)]
            if consume: _add(x, _tx(ins=[_input(coin)], outs=[tr.legacy(20,b'\x51')]))
            add('origin-boundary', 'raw-7-'+label+('-spent' if consume else '-retained'), x)
    for height, label in ((1,'sprout'), (480,'before-nu8'), (481,'at-nu8')):
        coin = _coin(77,20,kind='pq',created=height,version=7)
        for consume in (False, True):
            x = deepcopy(base); x['entries'] = [_entry(coin)]
            if consume: _add(x,_tx(pins=[_input(coin)],pouts=[tr.pq(20)]))
            add('origin-pq', 'pq-origin-'+label+('-spent' if consume else '-retained'), x)
    return rows
