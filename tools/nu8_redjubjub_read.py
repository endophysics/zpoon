#!/usr/bin/env python3
"""Verify the captured NU8 Sapling authorization subset without native binaries."""
import argparse
from copy import deepcopy
from functools import lru_cache
from hashlib import blake2b, file_digest, sha256
import json
from pathlib import Path
import sys

# Supports the isolated, bundle-local `python3 -I -S -B` command.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import sapling_reference as sapling
import typed_coin_reference as coins
import v7_authorization_reference as v7
import v7_block_reference as block
import zip244_reference as v5
import zip229_reference as v6

PRODUCER = 'd67480abe422223f941893b9543cf6312365eb56'
ISSUER = 'f2b8ec9d0cf6eb5cde1f89d8819e68c3804a7b6d558eddb972eb2870dc018394'
PINS = {'h600': '9f19a2f41112f040a6ae4420fffb78b8c5b5af8e45f0394837581074bfd15735',
        'h601': 'f6f2124ecd4e811599414650685cef2cdce518b0bf8ad5f24034bfba4eba19cc',
        'h602': '3e8d4f9c5aeed5f01a10b10e3931517aa30db9f12139cbc619f05edd98de69bb',
        'h603': '79bc43f3cffdf8f39abe7361bab7c51c5665cd79511cbaefb2c679bbac647098',
        'h603-v7': '3d3964140154c6916029145abfb8a25184eed53480cd2c974351d970b9fa4597',
        'h603-bad-sapling': '6d20c7885a9cea2f8dbaec1111cdc11066b759b90c372020cd3180701e6e5851',
        'h603-v6': '9d1f46a534ed16c2db876b3852c871f498e99645c0215f67ad6409051fe3e73f',
        'h604-zero': '5ce85f0a143dd1535d27bfc8d1426d1a062dd667559f31737593b3b0b2df496e',
        'h604-swapped': '540b7377a070c76a56082a89936e5f08fac97037cf12d2676acdce90c41ef928'}
BASES = {'spendSignature':'30b5f2aaad325630bcdddbce4d67656d05fd1cc2d037bb5375b6e96d9e01a1d7',
         'binding':'8b6a0b38b9faae3c3b803b47b0f146ad50ab221e6e2afbe6dbde45cba9d381ed'}
SCENARIO = (
    ('h600', 'h600', 'ok', '', 0), ('h601','h601','ok','',0), ('h602','h602','ok','',0),
    ('earlier-signature','h603-bad-sapling','rejected','shielded input',1),
    ('h603-v7','h603-v7','ok','',2), ('replace-v5','h603','ok','',2), ('replace-v6','h603-v6','ok','',2),
    ('foreign-positive','h604-zero','provider','shielded: association',0),
    ('foreign-negative','h604-swapped','provider','shielded: association',0),
    ('swapped','h604-swapped','rejected','shielded input',1),
    ('omitted-spend','h604-zero','provider','shielded: RedJubjub association',0),
    ('omitted-binding','h604-zero','provider','shielded: RedJubjub association',0),
    ('coordinate-substitute','h604-zero','provider','shielded: RedJubjub association',0),
    ('late-disagreement','h604-zero','provider','shielded: RedJubjub disagreement',3),
    ('healthy','h604-zero','ok','',3),
)


def require(h, message):
    if not h:
        raise ValueError(message)


def exact(a, b, message):
    require(type(a) is type(b),message)
    if isinstance(b,dict):
        require(a.keys()==b.keys(),message)
        for k in b:
            exact(a[k],b[k],message)
    elif isinstance(b,(list,tuple)):
        require(len(a)==len(b),message)
        for x,y in zip(a,b):
            exact(x,y,message)
    else:
        require(a==b,message)


def load(p):
    return json.loads(p.read_bytes())


def lines(p):
    return [json.loads(row) for row in p.read_bytes().splitlines()]


def info(p):
    with p.open('rb') as f:
        return {'sha256':file_digest(f,'sha256').hexdigest(),'bytes':p.stat().st_size}


def seal(root):
    return {f.relative_to(root).as_posix():info(f) for f in sorted(root.rglob('*'))
            if f.is_file() and f != root/'index.json'}


def tip(raw):
    return sha256(sha256(raw[:1487]).digest()).digest()[::-1].hex()


@lru_cache(maxsize=32)
def occurrences(raw):
    parsed = block.expected({'id':'sapling-detached','job':1,'sourceHex':raw.hex(),
                             'start':0,'limit':len(raw),'countBudget':100,'budget':2000000,'framingOnly':True})
    exact(parsed['status'],'ok','invalid block framing')
    return parsed['occurrences']


def independent(owner, raw):
    txs = [bytes.fromhex(t['rawHex']) for t in occurrences(raw)]
    ix = owner['transaction']
    tx = txs[ix]
    exact(owner['original'],tx.hex(),'echo original does not match the physical transaction ordinal')
    version = int.from_bytes(tx[:4],'little') & 0x7fffffff
    exact(owner['version'],version,'transaction version')
    if version == 7:
        req = {'id':'sapling-detached','job':'1','budget':'2000000','epoch':str(0x42e13092),
               'context':{'height':owner['cut']['height']},
               'entries':[{'coin':c} for c in owner['spent']],
               'transactions':[{'ordinal':str(i),'selection':None,
                   'source':{'bytes':t.hex(),'start':'0','limit':str(len(t))}} for i,t in enumerate(txs)]}
        p, = [p for p in v7.inventory(req,ix) if p['pool']=='sapling']
        return p['bundle'], p['calls']
    ref = v5 if version == 5 else v6
    t = ref.parse(tx)
    prev = [{'value':int(c['value']),'scriptPubKey':c['script']} for c in owner['spent']]
    msg = ref.signature_tree(t,{'target':'shielded','inputIndex':None,'hashType':None,'previousOutputs':prev})['digest']
    spends = [{'cv':s.cv.hex(),'nf':s.nullifier.hex(),'rk':s.rk.hex(),'proof':s.proof.hex(),
               'auth':{'message':msg,'signature':s.spend_auth_sig.hex()}} for s in t.sapling_spends]
    outputs = [{'cv':s.cv.hex(),'cmu':s.cmu.hex(),'epk':s.ephemeral_key.hex(),'proof':s.proof.hex()} for s in t.sapling_outputs]
    return ({'anchor':t.sapling_anchor.hex() if t.sapling_anchor else None,'spends':spends,'outputs':outputs,
             'balance':int.from_bytes(t.sapling_value_balance,'little',signed=True),
             'binding':{'message':msg,'signature':t.sapling_binding_sig.hex()}},None)


@lru_cache(maxsize=256)
def verify(role, key, message, signature):
    sig,k,m = map(bytes.fromhex,(signature,key,message))
    if len(sig) != 64:
        return False
    s = int.from_bytes(sig[32:],'little')
    if s >= sapling.R:
        return False
    try:
        r, vk, base = map(sapling.point,(sig[:32],k,bytes.fromhex(BASES[role])))
    except sapling.ReferenceError:
        return False
    c = int.from_bytes(blake2b(sig[:32]+k+m,person=b'Zcash_RedJubjubH').digest(),'little') % sapling.R
    residual = sapling.add(sapling.add(r,sapling.scale(vk,c)),sapling.scale(base,-s))
    return sapling.scale(residual,8) == sapling.IDENTITY


def sapling_calls(b):
    def proof(role,i,row,p):
        return {'role':role,'index':i,'accepted':True,'args':{'kind':'proof','instances':[row],'proof':p}}
    def signature(role,i,key,auth):
        return {'role':role,'index':i,'accepted':verify(role,key,auth['message'],auth['signature']),
                'args':{'kind':'signature','key':key,**auth}}
    a = bytes.fromhex(b['anchor']) if b['anchor'] is not None else None
    calls = []
    for i,s in enumerate(b['spends']):
        row = sapling.spend_inputs(bytes.fromhex(s['cv']),bytes.fromhex(s['rk']),a,bytes.fromhex(s['nf']))
        calls.extend([proof('spendProof',i,row,s['proof']),signature('spendSignature',i,s['rk'],s['auth'])])
    for i,o in enumerate(b['outputs']):
        row = sapling.output_inputs(*[bytes.fromhex(o[k]) for k in ('cv','cmu','epk')])
        calls.append(proof('outputProof',i,row,o['proof']))
    keys = [[sapling.point(bytes.fromhex(r['cv'])) for r in b[k]] for k in ('spends','outputs')]
    key = sapling.binding_key(*keys,b['balance'])
    calls.append(signature('binding',None,key,b['binding']))
    return key,calls


def native_records(folder):
    result = {}
    for path in (folder/'native').glob('*.request'):
        req = load(path)
        owner = req.get('scope',{}).get('owner')
        if owner is None:  # Recovery has its own existing owner and source consumer.
            continue
        response = load(path.with_suffix('.response'))
        exact(response['request'],req,'native pre-call request and owner echo')
        key = (owner['session'],owner['generation'],owner['jobIndex'])
        require(key not in result,'duplicate native job owner')
        sent = path.with_suffix('.transmitted')
        result[key] = (req,response,load(sent) if sent.exists() else response)
    return result


def source_reads(attempt, raw, native, expected_rows=None, fault=None, frozen=None):
    assoc = attempt['scope']
    exact((assoc['fingerprint'],assoc['block']), (sha256(raw).hexdigest(),tip(raw)),
          'original block fingerprint/identity')
    prefix = (assoc['session'],assoc['generation'])
    actual = []
    expected = []
    for n,pair in enumerate(attempt.get('shielded',[])):
        q,p = pair['request'],pair['response']
        live,orig,forwarded = native[(*prefix,n)]
        exact((q,p),(live,forwarded),'trace is not the actual native exchange')
        owner = q['scope']['owner']
        exact((owner['block'],owner['fingerprint'],owner['session'],owner['generation'],owner['jobIndex']),
              (assoc['block'],assoc['fingerprint'],*prefix,n),'complete scheduled owner')
        resolution = attempt['resolution']
        exact(owner['spent'],resolution['rows'][owner['transaction']]['spent'],'same resolver context')
        if q['pool'] != 'sapling':
            continue
        if frozen is not None:
            exact(owner['spent'],frozen['scope']['resolved'],'independently frozen consumed transparent coins')
            if frozen['scope']['case'] == 'h604-zero':
                exact(q['scope']['delta'],None,'present zero-balance bundle should have no serialized delta')
        bundle, independent_rows = independent(owner,raw)
        exact(q['bundle'],bundle,'source-derived Sapling rows or messages differ')
        key,calls = sapling_calls(bundle)
        if independent_rows is not None:
            exact([{**x,'accepted':True} for x in calls],independent_rows,'independent V7 call order or operands')
        exact((orig['derived'],orig['calls']),(key,calls),'actual native proof rows, keys or signature bits differ')
        if frozen is not None:
            exact(q['bundle'],frozen['bundle'],'pre-frozen original Sapling invocation')
        if fault == 'foreign':
            foreign = deepcopy(q)
            foreign_coin = foreign['scope']['owner']['spent'][0]
            foreign_coin['value'] = str(int(foreign_coin['value'])+1)
            exact(p,{**orig,'request':foreign},'missing foreign-owner control at the terminal frame')
            continue
        if fault in ('omitted-spend','omitted-binding','coordinate-substitute'):
            altered = deepcopy(orig)
            if fault == 'omitted-spend':
                altered['calls'].pop(1)
            elif fault == 'omitted-binding':
                altered['calls'].pop()
            else:
                row = altered['calls'][0]['args']['instances'][0]
                row[:2] = row[2:4]
            exact(p,altered,'control is not the intended association failure')
            continue
        if fault == 'late-disagreement':
            changed = deepcopy(orig)
            changed['calls'][-1]['accepted'] = False
            exact(p,changed,'changed call was not the late Binding decision')
        else:
            exact(p,orig,'unexpected mutation of native answer')
        for c,r in zip(calls,p['calls'],strict=True):
            if c['args']['kind'] != 'signature':
                continue
            actual.append(c)
            expected.append({'job':n,'transaction':owner['transaction'],'version':owner['version'],
                'variant':0 if owner['version']==7 else None,'role':c['role'],'index':c['index'],
                **{k:c['args'][k] for k in ('key','message','signature')},
                'accepted':c['accepted'],'native':r['accepted']})
            if not (c['accepted'] and r['accepted']):
                break
    exact(attempt.get('redjubjub'),expected,'skipped, injected, misbound or reordered local signature operation')
    if expected_rows is not None:
        exact(len(actual),expected_rows,'wrong number of actual invocations')
    return actual


def selected_state(state,block_raw,expected):
    h = state['historical']['snapshot'][0]['state']
    exact(h['tip'],tip(block_raw),'wrong installed original block')
    exact(h['history'],{k:v for k,v in expected['history'].items() if k != 'peaks'},'wrong installed MMR image')
    exact(h['nsmValueBalance'],expected['economy']['reserve'],'wrong installed reserve')
    for pool, tree in expected['pools'].items():
        exact(h[pool+'Root'],bytes.fromhex(tree['root'])[::-1].hex(),'changed installed '+pool+' root')
        exact(h[pool+'Frontier'],tree['frontier'],'changed installed '+pool+' frontier')
        exact(h[pool+'LeafCount'],tree['count'],'changed installed '+pool+' count')


def verify_run(root):
    raws = {f.stem:f.read_bytes() for f in (root/'cases').glob('*.raw')}
    for name,pin in PINS.items():
        exact(sha256(raws[name]).hexdigest(),pin,name+' original identity')
    exact(info(root/'cases/issuer-index.json')['sha256'],ISSUER,'foreign issuer manifest')
    frozen = {r['scope']['case']:r for r in lines(root/'cases/issuer-native.requests.jsonl')}
    frozen_responses = {r['request']['scope']['case']:r for r in lines(root/'cases/issuer-native.replies.jsonl')}
    for name,q in frozen.items():
        exact(q['scope']['rawSha256'],PINS[name],'frozen issuer original identity')
        key,calls = sapling_calls(q['bundle'])
        exact(frozen_responses[name], {'request':q,'derived':key,'calls':calls}, 'issuer individual decisions')
    fresh = frozen['h604-zero']['bundle']
    exact((fresh['balance'],len(fresh['spends']),len(fresh['outputs'])),(0,2,2),'missing present zero-net Sapling')
    distinct = [r['auth']['message'] for r in fresh['spends']]+[fresh['binding']['message']]
    exact(len(set(distinct)),3,'distinct V7 spend and binding messages')
    outcomes = {}
    for mode in ('serial','parallel'):
        folder = root/mode
        native = native_records(folder)
        steps = lines(folder/'requests.jsonl')
        init,*replies = lines(folder/'stdout.jsonl')
        exact((init['status'],init['height']),('initialized',599),'initial replay cut')
        exact(load(folder/'identity.json')['sourceRevision'],PRODUCER,'runtime source identity')
        previous = init
        outcomes[mode] = []
        for (name,original,status,reason,count),q,response in zip(SCENARIO,steps,replies,strict=True):
            raw = raws[original]
            exact(bytes.fromhex(q['blocks'][0]['sourceHex']),raw,'command original source')
            exact((q['session'],q['generation']),(previous['session'],previous['generation']),'command owner')
            exact((response['status'],response['reason']),(status,reason),name+' outcome')
            attempt, = response['attempts']
            fault = ('foreign' if name.startswith('foreign-') else name)
            issued = source_reads(attempt,raw,native,count,fault,frozen.get(original))
            if status != 'ok':
                exact(response['observed'],previous['observed'],'refusal changed the complete published child')
                exact(response['progress'],0,'refusal published progress')
            else:
                exact(response['observed']['historical']['snapshot'][0]['state']['tip'],tip(raw),'installed source')
            if name == 'earlier-signature':
                require(not issued[0]['accepted'],'earlier signature falsity was not exercised')
                prefix=(attempt['scope']['session'],attempt['scope']['generation'])
                exact((*prefix,1) in native,mode=='parallel','later speculative provider call')
                if mode == 'parallel':
                    exact([(r['slot'],r['status']) for r in attempt['parallel']['tasks']
                           if r['family']=='shielded'],[(0,'received'),(1,'provider')], 'later provider failure not observed')
            if name == 'h603-v7':
                exact(len(attempt['redpallas']),3,'mixed Orchard individual checks not reached')
            if name == 'h602':
                require(attempt['redpallas'],'Ironwood individual checks missing')
                require(any(event['operation']=='verify' and event['accepted']
                    for site in attempt['transparent']['pq'] for event in site['events']),
                    'no accepted Bonsai callback in the combined route')
            outcomes[mode].append((response['observed'],attempt['redjubjub']))
            previous = response
    exact(outcomes['serial'],outcomes['parallel'],'serial/parallel complete child or signature inventory differs')
    final,_ = outcomes['parallel'][-1]
    expected = load(root/'cases/issuer-h604-zero.json')
    selected_state(final,raws['h604-zero'],expected)
    selection = root/'selection'
    exact(load(selection/'identity.json')['sourceRevision'],PRODUCER,'selector source identity')
    sel = lines(selection/'replies.jsonl')
    one,two = [r for r in sel if r['status']=='published']
    exact((one['height'],one['progress'],two['height'],two['progress']),(603,4,604,2),'genuine non-tip selected replacement')
    exact((one['state'],two['state']),(outcomes['parallel'][4][0],final),'selection complete child differs from acceptance')
    n = native_records(selection)
    for at,name,count in ((one['attempts'][-1],'h603-v7',2),(two['attempts'][0],'h603-v6',2),
                          (two['attempts'][1],'h604-zero',3)):
        source_reads(at,raws[name],n,count,frozen=frozen.get(name))
    print('NU8 Sapling: genuine serial/parallel V5, V6 and V7; exact local/native inventories; unchanged refusals and authentic H604 selection')
    return raws,outcomes['parallel']


def tree_trace(attempt, pool, *, local=False):
    for row in attempt[pool]:
        if local:
            exact(row.get('source'),'local-sinsemilla','local Action compression was not observed')
        q = row['request']
        scope = attempt['scope']
        exact((q['job'],q['parent'],q['candidate'],q['rawSha256']),
              (attempt['treeJob'],attempt['parent'],scope['block'],scope['fingerprint']),
              'tree operation belongs to another attempt')
        for r in row['replies']:
            exact(r['request'],q,'tree result belongs to another request')
        yield ({k:v for k,v in q.items() if k!='job'},
               [{k:v for k,v in r.items() if k!='request'} for r in row['replies']])


def attempt_origin(attempt, raw, owner, received):
    session,generation = owner
    exact(attempt['scope'],{'block':tip(raw),'fingerprint':sha256(raw).hexdigest(),
                            'session':session,'generation':generation},'attempt original and owner')
    exact(attempt['generation'],generation,'attempt generation')
    exact(attempt['receivedAt'],received,'attempt original receive time')
    exact(attempt['parent'],raw[4:36][::-1].hex(),'attempt physical parent')


def translate_request(request, origin, target):
    """Translate only ephemeral coordinates in the same scheduled native use."""
    scope = request['scope']
    owner = scope['owner']
    g = origin[1]
    t,h = target
    exact((owner['session'],owner['generation']),origin,'original native job owner')
    job = scope['job']
    exact(job,str(g) if isinstance(job,str) else g,'original native job generation')
    return {**request,'scope':{**scope,'job':str(h) if isinstance(job,str) else h,
            'owner':{**owner,'session':t,'generation':h}}}


def translate_reply(reply, origin, target):
    return {**reply,'request':translate_request(reply['request'],origin,target)}


def translate_resolution(resolution, origin, target):
    s,g = origin
    t,h = target
    r = deepcopy(resolution)
    exact(r['id'],f'{s}:{g}','original resolver owner')
    r['id'] = f'{t}:{h}'
    for row in r['rows']:
        if (signing := row.get('signing')) is not None:
            exact((signing['id'],signing['job']),(f'{s}:{g}',g),'original signing owner')
            signing.update(id=f'{t}:{h}',job=h)
            for record in signing['trace']:
                exact(record['job'],g,'original signing trace owner')
                record['job'] = h
    return r


def verify_original_context(attempt, raw, parent):
    from nu8_acceptance_scripts import check_scripts
    from nu8_acceptance_stages import check_resolution, original_tx, projection

    a = attempt
    owner = a['scope']
    session,generation = owner['session'],owner['generation']
    height = a['height']
    profile = parent['historical']['profile']['profileSha256']
    exact(a['profile'],profile,'selected checked predecessor profile')
    cut = {'profile':profile,'parentId':raw[4:36].hex(),'parent':str(height-1),'height':str(height),
           'activation':'600','maxSubsidy':'1250000000','revision':'fe4349d6a619e05226c261a9b2517c86a5fe18bf'}
    q = {'id':f'{session}:{generation}','epoch':str(projection.BRANCH),'job':str(generation),'budget':'2000000'}
    parsed = projection._parsed(raw)
    original = parsed['occurrences']
    _,resolved,_,_ = projection._project_transactions(parent['entries'],parsed,height)
    label = f'H{height} original'
    rows = check_resolution(label,a['resolution'],parent,cut,original,resolved,raw,q,(0,0))
    frames = [coins._frame(q,original_tx(o,i)) for i,o in enumerate(original)]
    check_scripts(label,label,a,original,frames,rows,broad=True)


def verify_selected_attempt(attempt, ref, raw, owner, received, parent, native, old_native, seen, *,
                            count, fault=None, frozen=None):
    attempt_origin(attempt,raw,owner,received)
    scope = ref['scope']
    origin = (scope['session'],scope['generation'])
    attempt_origin(ref,raw,origin,received)
    exact(attempt['transparent']['legacy'],ref['transparent']['legacy'],'selected legacy authorization callbacks')
    exact(attempt['transparent']['pq'],ref['transparent']['pq'],'selected Bonsai authorization callbacks')
    verify_original_context(attempt,raw,parent)
    exact(attempt['equihash'],{'request':{'job':owner[1],'n':200,'k':9,'raw':raw[:1487].hex()},'valid':True},
          'selected header admission exchange')
    exact(attempt['resolution'],translate_resolution(ref['resolution'],origin,owner),
          'selected original resolved and signing context')
    for key in ('height','profile','revision','status','reason','stages','deferred','charges',
                'old','fdldf','history','recovery','redjubjub','redpallas'):
        exact(attempt.get(key),ref.get(key),'selected attempt '+key)
    exact(attempt['actionMode'],'local-sinsemilla','selected local tree mode')
    exact(attempt['treeJob']-owner[1],ref['treeJob']-origin[1],'selected tree job generation')
    exact(list(tree_trace(attempt,'action',local=True)),list(tree_trace(ref,'action')),'concrete Action compression')
    exact(list(tree_trace(attempt,'sapling')),list(tree_trace(ref,'sapling')),'selected Sapling tree operations')
    source_reads(attempt,raw,native,count,fault,frozen)
    exact(attempt['shielded'],[
        {'request':translate_request(pair['request'],origin,owner),
         'response':translate_reply(pair['response'],origin,owner)}
        for pair in ref['shielded']], 'selected full shielded receipt identity')
    expected_tasks = [r for r in ref['parallel']['tasks'] if r['family']=='shielded']
    actual_tasks = [r for r in attempt['parallel']['tasks'] if r['family']=='shielded']
    task = lambda r: (r['slot'],r['occurrence'],r['input'],r['status'],r['operations'],r['speculative'])
    exact(list(map(task,actual_tasks)),list(map(task,expected_tasks)),'selected shielded dispatch and join')
    for r in expected_tasks:
        slot = r['slot']
        q,p,f = old_native[(*origin,slot)]
        expected = (translate_request(q,origin,owner),translate_reply(p,origin,owner),
                    translate_reply(f,origin,owner))
        key = (*owner,slot)
        exact(native.get(key),expected,'selected full native exchange including speculation')
        require(key not in seen,'duplicate selected native job')
        seen.add(key)


SELECTED_STEPS = ('h600','h601','h602','earlier-signature','h603-v7','replace-v6','late-disagreement','healthy')
SELECTED_PUBLICATIONS = (('h603-v7',603,4),('h604-zero',604,2))


def verify_selected_acceptance(root, old, raws, baseline, frozen):
    old_init,*existing = lines(old/'parallel/stdout.jsonl')
    old_by_name = {s[0]:row for s,row in zip(SCENARIO,existing,strict=True)}
    folder = root/'parallel'
    init,*current = lines(folder/'stdout.jsonl')
    session = init['session']
    exact(init,{**old_init,'session':session},'selected initial cut and full state')
    specs = {s[0]:s for s in SCENARIO}
    native = native_records(folder)
    old_native = native_records(old/'parallel')
    seen = set()
    prior = init
    parents = {init['observed']['historical']['snapshot'][0]['state']['tip']:init['observed']}
    for name,q,row in zip(SELECTED_STEPS,lines(folder/'requests.jsonl'),current,strict=True):
        _,original,status,reason,count = specs[name]
        ref = old_by_name[name]
        raw = raws[original]
        generation = prior['generation']
        detach = prior['issued'][:1] if name=='replace-v6' else []
        original_block, = q['blocks']
        exact(q,{'op':'switch','session':session,'generation':generation,'detach':detach,
                 'blocks':[{'receivedAt':ref['attempts'][0]['receivedAt'],'sourceHex':raw.hex()}]},
              'selected original command and continuation')
        exact((row['status'],row['reason']),(status,reason),'selected runtime outcome '+name)
        progress = int(status=='ok')
        exact(row['progress'],progress,'selected acceptance progress '+name)
        exact((row['session'],row['generation'],row['height']),
              (session,generation+1,ref['height']),'selected runtime publication owner '+name)
        exact(row['issued'],[generation]+prior['issued'][len(detach):] if progress else prior['issued'],
              'selected acceptance retained state identities '+name)
        exact(row['observed'],ref['observed'],'selected runtime complete child '+name)
        if not progress:
            exact(row['observed'],prior['observed'],'selected refusal changed the complete published child')
        attempt, = row['attempts']
        old_attempt, = ref['attempts']
        verify_selected_attempt(attempt,old_attempt,raw,(session,generation),original_block['receivedAt'],
                                parents[raw[4:36][::-1].hex()],native,old_native,seen,
                                count=count,fault=name,frozen=frozen.get(original))
        if progress:
            parents[tip(raw)] = row['observed']
        prior = row
    exact(set(native),seen,'unassociated selected acceptance native jobs')
    exact(prior['observed'],baseline[-1][0],'selected healthy continuation')
    return parents


def verify_selected_history(root, old, raws, parents, frozen):
    selected = root/'selection'
    original = old/'selection'
    native = native_records(selected)
    old_native = native_records(original)
    seen = set()
    replies = lines(selected/'replies.jsonl')
    refs = lines(original/'replies.jsonl')
    initial,*ref_tail = refs
    first,*tail = replies
    session = first['owner'][0]
    origin_session = initial['owner'][0]

    def owner(o):
        expected,*rest = o
        exact(expected,origin_session,'reference selection session')
        return [session,*rest]

    def decision(r):
        return {k:v for k,v in r.items() if k!='attempts'}

    def translated_decision(r):
        issued = r['issued']
        ticket = r['ticket']
        return decision(r) | {
            'owner':owner(r['owner']),
            'ticket':None if ticket is None else {**ticket,'owner':owner(ticket['owner'])},
            'issued':None if issued is None else [[rank,*owner([s,g]),received]
                                                for rank,s,g,received in issued]}

    exact(decision(first),translated_decision(initial),'selected retained activation cut')
    exact(first['attempts'],[],'unexpected initial selection attempt')
    by_tip = {tip(raw):name for name,raw in raws.items()}
    generation = first['owner'][1]
    retained = first['state']
    prior = first
    published = []
    for q,r,old_q,ref in zip(lines(selected/'requests.jsonl'),tail,
                             lines(original/'requests.jsonl'),ref_tail,strict=True):
        expect_q = {**old_q,'owner':owner(old_q['owner'])}
        if 'ticket' in old_q:
            expect_q['ticket'] = owner(old_q['ticket'])
        exact(q,expect_q,'selected request, ticket or original source')
        exact(q['owner'],prior['owner'],'selected command does not own the last retained revision')
        exact(r['progress'],ref['progress'],'selected history progress')
        exact(decision(r),translated_decision(ref),'selected history response and publication effects')
        if r['status'] != 'published':
            head = lambda x: (x['tip'],x['height'],x['work'])
            exact(head(r),head(prior),'retained or refused selection changed the published head')
            if r['state'] is not None:
                exact(r['state'],retained,'retained or refused selection changed the published child')
            exact(r['progress'],0,'nonpublication counted progress')
        else:
            retained = r['state']
            published.append(r)
        for at,prev in zip(r['attempts'],ref['attempts'],strict=True):
            block_name = by_tip[prev['scope']['block']]
            raw = raws[block_name]
            count = len(prev['redjubjub'])
            received = q['block']['receivedAt'] if q['op']=='check' else prev['receivedAt']
            if q['op']=='check':
                exact(q['block']['sourceHex'],raw.hex(),'retained attempt original command bytes')
            verify_selected_attempt(at,prev,raw,(session,generation),received,parents[raw[4:36][::-1].hex()],
                                    native,old_native,seen,count=count,frozen=frozen.get(block_name))
            generation += 1
        exact(r['owner'][1],generation,'selection did not carry forward the next generation')
        prior = r
    exact(set(native),seen,'unassociated selected history native jobs')
    exact([(r['height'],r['progress'],r['state']) for r in published],
          [(height,progress,parents[tip(raws[name])]) for name,height,progress in SELECTED_PUBLICATIONS],
          'selected too few publications or wrong non-tip continuation')


def verify_selected(root, old, revision, raws, baseline):
    frozen = {r['scope']['case']:r for r in lines(root/'cases/issuer-native.requests.jsonl')}
    exact(frozen,{r['scope']['case']:r for r in lines(old/'cases/issuer-native.requests.jsonl')},
          'selected independent issuer inputs changed')
    parents = verify_selected_acceptance(root,old,raws,baseline,frozen)
    verify_selected_history(root,old,raws,parents,frozen)
    for p in (root/'parallel/identity.json', root/'selection/identity.json'):
        actor = load(p)
        exact(actor['sourceRevision'],revision,'integrated producer revision')
        require({'--local-sinsemilla','--local-redjubjub','--local-bonsai'}.issubset(actor['command']),
                'missing integrated caller flags')
    print('Selected NU8: complete attempts, transparent callbacks, native receipts, refusal and publication effects agree with the original routes')


def verify_components(root):
    from nu8_redjubjub_components import compare_sdk
    import v7_digest_reference
    inputs = [r.split('\t') for r in (root/'sdk.stdin').read_text().splitlines()]
    expected = [[name, str(verify('spendSignature' if role=='spend' else role,key,msg,sig)).lower()]
                for name,role,key,msg,sig in inputs]
    positives = {'original-v7-spend0','original-v7-spend1','original-v7-bindingNone','binding-only-v7',
                 'original/output-only/binding','spend/cofactored','binding/cofactored'}
    negatives = {'foreign-site-message','scalar-at-r','scalar-above-r','wrong-spend-role','wrong-binding-role',
                 'malformed-R','malformed-key','wrong-balance-sign','missing-output-cv'}
    exact({name for name,bit in expected if bit=='true'},positives,'positive component roster')
    exact({name for name,bit in expected if bit=='false'},negatives,'negative component roster')
    exact(len(inputs),len(positives)+len(negatives),'unexpected component cardinality')
    compare_sdk((root/'sdk.stdout').read_bytes(),inputs,expected)
    output = [r.split('\t') for r in (root/'lean.stdout').read_text().splitlines()]
    exact(output[:len(expected)],expected,'actual interpreted Lean component verdicts')
    exact([r[0] for r in output[len(expected):]],
          ['mutant/subgroup-only/mixed','mutant/uncofactored/spend/cofactored','mutant/value-base/binding/positive',
           'mutant/uncofactored/binding/cofactored'], 'separating rule mutations')
    require(all(actual!=mutant for _,actual,mutant in output[len(expected):]),'non-separating rule mutation')
    component = load(root/'output-component.json')
    q,r = component['positive'],component['native']
    raw = bytes.fromhex(q['scope']['source'])
    source = {'bytes':raw.hex(),'start':'0','limit':str(len(raw))}
    query = {'id':'output-only-zone','job':'1','budget':'2000000','epoch':str(0x42e13092),
             'context':{'height':'604'},'entries':[],
             'transactions':[{'ordinal':'0','source':source,'selection':None}]}
    plan, = v7.inventory(query,0)
    exact(q['bundle'],plan['bundle'],'V7 component binding message or public input differs from its original')
    key,calls = sapling_calls(q['bundle'])
    exact(r,{'request':q,'derived':key,'calls':calls},'binding-only native exact calls')
    exact([(c['role'],c['index'],c['accepted']) for c in calls],
          [('outputProof',0,True),('outputProof',1,True),('binding',None,True)],
          'genuine binding-only component shape')
    metadata = v7_digest_reference.expected(component['negativeMetadata'])
    exact(metadata,component['referenceRefusal'],'changed metadata refusal')
    exact((metadata['status'],metadata['error']),('error','metadata'),'changed metadata reached authorization')
    print('Component-only: 16 SDK/Lean individual calls, four separating rules, and genuine output-only V7 native proofs and Binding')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('capture',type=Path)
    p.add_argument('--seal',action='store_true')
    p.add_argument('--unsealed',action='store_true',help='producer development only; never verifies an index')
    p.add_argument('--selected',nargs=2,metavar=('CAPTURE','REVISION'))
    p.add_argument('--components',type=Path)
    a = p.parse_args()
    root = a.capture.resolve()
    roots = [root]
    if a.selected:
        roots.append(Path(a.selected[0]).resolve())
    if a.components:
        roots.append(a.components.resolve())
    for directory in roots:
        if a.seal:
            (directory/'index.json').write_text(json.dumps(seal(directory),sort_keys=True,separators=(',',':'))+'\n')
        if not a.unsealed:
            exact(load(directory/'index.json'),seal(directory),'capture has unsealed, missing or changed contents')
    raws,baseline = verify_run(root)
    if a.selected:
        selected,revision = a.selected
        verify_selected(Path(selected),root,revision,raws,baseline)
    if a.components:
        verify_components(a.components)


if __name__ == '__main__':
    main()
