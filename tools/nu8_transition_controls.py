"""Perturbation controls call the ordinary detached consumer, not a second decision table."""
from copy import deepcopy
from pathlib import Path
import shutil
import tempfile

import nu8_transition as t
import nu8_acceptance_projection as projection
import nu8_transition_compare as compare
import nu8_transition_reader as reader
import nu8_transition_state as state
import observations
from review_transport import digest, load, require
from nu8_acceptance_exact import exact


def reseal(folder, key, value, consume):
    """Regenerate the response, its enclosing process receipt and file inventory.
    The actual consumer must still reject the *semantics* of a coherent exchange."""
    lane = next(x for x in t.ALL if any(k==key for k,_ in x.sequence()))
    run = load(folder/(lane.name+'.run.json'))
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/(key+'.json')
        path.write_bytes(t.wire(value))
        request = load(folder/(key+'.request.json'))
        run['records'][key] = dict(request=observations.canonical_hash(request),response=digest(path))
        receipt = Path(tmp)/(lane.name+'.run.json')
        receipt.write_bytes(t.wire(run))
        seal = {p.name:digest(p) for p in (receipt,path)}
        exact(load(receipt)['records'][key],dict(response=seal[path.name],request=observations.canonical_hash(request)),
              'changed mutant association')
        return consume(load(path))


def state_controls(root, challenge):
    left,right = t.folder(root,False),t.folder(root,True)
    def pair(name):
        return tuple(load(p/(name+'.json'))['observed'] for p in (left,right))
    def table(observation):
        return {(r['hash'],r['index']):r for r in observation['footprint']['utxos']}
    def inject(label, name, key, value):
        candidate,ref = pair(name)
        state.compare(candidate,ref)
        row = table(ref)[key]
        require(row['value'] is None and row['expected'] is None, label+' not a required absence')
        row['value'] = value
        challenge(label,'installed footprint UTXO',lambda:state.compare(candidate,ref))
    spent = ('55eb6ea7e78d0ecb95a30eb63111952d5577d148aa090833090454e7804c7472',0)
    original = table(pair('expired-07-h600')[1])[spent]['value']
    exact([original['created'],original['payload']['value']],[482,2170138],'H482 countermodel')
    inject('retained H482 spent coin','expired-09-h601',spent,original)
    rejected = load(right/'isolates-06-h603-spent-pq-distinct.json')
    tx = rejected['identity']['transactions'][1]
    key = (projection._display(tx['txid']),0)
    inject('installed rejected-only PQ spender output','isolates-06-h603-spent-pq-distinct',key,
           dict(hash=key[0],index=0,version=7,created=603,coinbase=False,creator=None,
                payload=dict(kind='legacy',value=999985,scriptPubKey='52')))
    for name in ('expired-17-invalidate','fork-01-invalidate'):
        before = pair('expired-16-h603' if name.startswith('expired') else 'fork-00-a600-original')[1]
        after = pair(name)[1]
        restored = pair('expired-18-reconsider' if name.startswith('expired') else 'fork-02-reconsider')[1]
        exact(restored,before,'reapplied installed values')
        removed = table(after)
        key,value = next((k,r['value']) for k,r in table(before).items() if r['value'] and removed[k]['value'] is None)
        inject('detached-only output '+name,name,key,value)
        if name.startswith('expired'):
            candidate,mutant = pair(name)
            for family in ('anchors','nullifiers'):
                for pool in (1,2):
                    installed = before['footprint'][family][pool]
                    actual = mutant['footprint'][family][pool]
                    k = next(k for k in actual if not actual[k] and installed[k])
                    actual[k] = True
                    challenge(f'detached-only {family} {pool}', 'membership', lambda:state.compare(candidate,mutant))
                    actual[k] = False
    for name in ('isolates-06-h603-spent-pq-distinct','expired-17-invalidate','fork-02-reconsider'):
        candidate,ref = pair(name)
        done = state.adversarial_controls(candidate,ref)
        require({'retained-spent','lost-unrelated-survivor','wrong-installed-work'} <= set(done),
                'missing state mutation: '+name)
        yield name,done


def query_controls(root, report, transcript, domains):
    """Reseal complete reference sessions, including boot, before ordinary lane replay."""
    sapling = '1ee5363b6aaaa01a1506fcd46afe4d415ea9488643300f1816e5af7f07c06cf6'
    orchard = '3aa0c97a6d331dbe2462b077b5931baf7a7025e5ac10b6c8b804f216c478925f'
    spent = '0c20d2153ef01c6bf289629ddacbbf0cd11cd4fcfb7652e4ec36e596ab5e2565'
    lanes = [x for x in t.ALL if x.origin == 'h599' and x.name not in t.UNPAIRED]
    healthy = {r['scenario']:r for r in report['observations']}
    right = t.folder(root,True)
    builds = {'base':load(root/'Proofs/Build.json'),'reference':load(root/'Proofs/Reference/closure.json')}
    def roots(fp):
        for pool,key in ((1,sapling),(2,orchard)):
            exact(fp['anchors'][pool].pop(key),False,'reviewed rejected-only root')
    def coin(fp):
        row, = [r for r in fp['utxos'] if (r['hash'],r['index']) == (spent,0)]
        exact(row,dict(hash=spent,index=0,value=None,expected=None,exclusion=None,spent=True,
                       probeSpent=False,probeCreated=False),'reviewed historical spend')
        fp['utxos'].remove(row)
        return row
    def swapped(fp):
        roots(fp)
        for pool,key in ((1,orchard),(2,sapling)):
            require(key not in fp['anchors'][pool],'wrong-pool control collision')
            fp['anchors'][pool][key] = False
    def substitute(fp):
        row = coin(fp)
        row['hash'] = 'ff'*32
        require(not any(r['hash']==row['hash'] for r in fp['utxos']),'substitute control collision')
        fp['utxos'].append(row)
    def replace_orchard(fp):
        answers = fp['anchors'][2]
        exact(answers.pop(orchard),False,'reviewed Orchard absence')
        require('00'*32 not in answers,'Orchard control collision')
        answers['00'*32] = False
    def duplicate(fp):
        fp['utxos'].append(fp['utxos'][-1])
    def unresolved(fp):
        roots(fp)
        fp['unresolvedAnchorProbes'] = owners
    def wrong_type(fp):
        fp['anchors'][1][sapling] = 0

    plan = healthy['expired']['queries']
    owners = sorted(r['rawSha256'] for r in plan['probes'] if r['roots']['sapling']==sapling)
    require(owners and owners==sorted(r['rawSha256'] for r in plan['probes'] if r['roots']['orchard']==orchard),
            'derived rejected root origins')
    results = {'witnesses':{'sapling':sapling,'orchard':orchard,'spent':spent+':0','unresolved':owners}}
    single = [next(x for x in lanes if x.name=='competing')]
    for label,change,reason,scope in (
            ('omit derived roots',roots,'sapling anchor query domain',lanes),
            ('omit historical spend',coin,'transparent query domain',lanes),
            ('swap pools',swapped,'sapling anchor query domain',single),
            ('replace derived Orchard root',replace_orchard,'orchard anchor query domain',single),
            ('replace historical spend',substitute,'transparent query domain',single),
            ('duplicate outpoint',duplicate,'duplicate footprint outpoint',single),
            ('forge unresolved parent',unresolved,'unresolved candidate anchor roots',single),
            ('integer absence',wrong_type,'incorrect installed sapling anchor membership',single)):
        with tempfile.TemporaryDirectory() as tmp:
            workspace = Path(tmp)
            # Original candidate, requests, profiles and fixtures are read-only.
            # Only the reference replies and their enclosing receipts change.
            for name in ('Campaign','Prefix-complete','MixedFixtures'):
                (workspace/name).symlink_to((root/name).resolve(),target_is_directory=True)
            folder = t.folder(workspace,True)
            folder.mkdir(parents=True)
            seals,errors = {},{}
            count = 0
            for lane in scope:
                exact(healthy[lane.name]['status'],'passed','healthy query control')
                file = lane.name+'.run.json'
                run = load(right/file)
                shutil.copyfile(right/(lane.name+'.stderr'),folder/(lane.name+'.stderr'))
                for key,_ in lane.sequence():
                    request = key+'.request.json'
                    shutil.copyfile(right/request,folder/request)
                    response = key+'.json'
                    value = load(right/response)
                    change(value['observed']['footprint'])
                    (folder/response).write_bytes(t.wire(value))
                    run['records'][key] = dict(request=observations.canonical_hash(load(folder/request)),
                                               response=digest(folder/response))
                    count += 1
                (folder/file).write_bytes(t.wire(run))
                seals[lane.name] = digest(folder/file)
            exact(count,64 if scope is lanes else 2,'joint omission inventory')
            for lane in scope:
                try:
                    reader.run_lane(workspace,lane,builds,transcript,{},set(),domains)
                except ValueError as error:
                    exact(str(error),reason,label+' incidental failure: '+str(error)[:160])
                    errors[lane.name] = str(error)
                else:
                    raise ValueError('surviving query mutation: '+label+' '+lane.name)
            results[label] = dict(changedResponses=count,receiptSha256=seals,rejected=errors)
    return results


def controls(root, report, transcript, domains):
    seen = {}
    def challenge(name, expected, fn):
        try:
            fn()
        except (ValueError, KeyError) as error:
            require(expected in str(error),name+': incidental failure '+str(error)[:150])
            seen[name] = expected
        else:
            raise ValueError('surviving evidence mutation: '+name)

    lane = t.LANES[0]
    left, right = t.folder(root,False), t.folder(root,True)
    closure = load(root / 'Proofs/Reference/closure.json')
    programs = load(root / 'Proofs/Build.json')['programs']
    run = load(right / 'expired.run.json')
    def identity(record):
        reader.validate_run(lane,record,programs,closure,True)
    identity(run)
    challenge('failed exit marked executed','unqualified process outcome',lambda:identity(dict(run,exit=1)))
    candidate_run = load(left/'expired.run.json')
    reader.validate_run(lane,candidate_run,programs,closure,False)
    challenge('stale candidate worker','wrong worker',
              lambda:reader.validate_run(lane,dict(candidate_run,binary=programs['controls']),programs,closure,False))
    challenge('mislabeled supplied-state route','wrong admission route',
              lambda:reader.validate_run(lane,dict(candidate_run,path='test-control'),programs,closure,False))
    for key, change in [('candidate as reference',{'binary':programs['worker']}),
                        ('component helper labeled commit',{'argv':['component-observer']}),
                        ('trusted state commit only',{'path':'Request::CommitSemanticallyVerifiedBlock'}),
                        ('stale binary',{'binary':dict(run['binary'],sha256='0'*64)})]:
        challenge(key,'foreign production verifier',lambda:identity(dict(run,**change)))
    required = reader.required()
    seen['historic-resealed-H601'] = reader.regression.resealed_control(root)
    seen['installed-state-returns'] = dict(state_controls(root,challenge))
    seen['required-query-domain'] = query_controls(root,report,transcript,domains)
    challenge('checkpoint upgraded to full','incompatible history origin',lambda:reader.origin(lane,reader.FULL))
    supplied = next(x for x in t.ALL if x.name == 'supplied')
    challenge('supplied replaces configured','incompatible history origin',lambda:reader.origin(supplied,reader.CHECKPOINT))
    records = report['observations']
    isolating = next(x for x in t.ALL if x.name=='isolates')
    sample = next(x['observations'] for x in records if x['scenario']=='isolates')
    for case,stage,reason in [('h603-duplicate-nullifiers','transaction','CoinbaseOutputsNotDecryptable'),
                              (t.spent_pq.NAME,'transaction','PqInputSpendsLegacyCoin')]:
        changed = [dict(x,stage=stage,reached=reason) if x['case']==case else x for x in sample]
        challenge('early substitute '+case,'incorrect reached distinction',lambda:reader.coverage(isolating,changed))
    replaced = [dict(x,case=t.C) if x['case']==t.B else x for x in sample]
    challenge('substitute mandatory block','substituted mandatory case',lambda:reader.coverage(isolating,replaced))
    with tempfile.TemporaryDirectory() as temp:
        def coverage(rows):
            observations.write_report(Path(temp)/'report.json',required,rows)
        challenge('missing funded competitor','one result for every required lane',
                  lambda:coverage([r for r in records if r['scenario']!='funded-competitor']))
        challenge('same count duplicate instead of positive','one result for every required lane',
                  lambda:coverage(records[:-1]+[records[0]]))
    boot = load(right / 'expired-boot.json')
    original = t.configured(root,lane)
    wrong = deepcopy(boot)
    wrong['parameters']['nsmSeed'] += 1
    challenge('changed reserve seed','nsmSeed',lambda:compare.prefix(original,wrong))
    wrong = deepcopy(boot)
    wrong['parameters']['powDisabled'] = True
    challenge('skipped PoW configuration','powDisabled',lambda:compare.prefix(original,wrong))
    wrong = deepcopy(boot)
    wrong['parameters']['schedule']['nu8']['height'] += 1
    challenge('effective activation drift','upgrade schedule',lambda:compare.prefix(original,wrong))
    wrong = deepcopy(boot)
    wrong['prefix'][106]['result']['events'].remove('equihash')
    challenge('skipped Equihash','production stage: equihash',lambda:compare.prefix(original,wrong))
    wrong = deepcopy(boot)
    wrong['prefix'][106]['route'] = 'checkpoint'
    challenge('hidden checkpoint','original prefix H106',lambda:compare.prefix(original,wrong))
    keys = {c:k for k,c in lane.sequence()}
    accepted = load(right / (keys[t.A]+'.json'))
    candidate = load(left / (keys[t.A]+'.json'))
    previous = load(left / 'expired-boot.json')
    wrong = deepcopy(accepted)
    del wrong['observed']['pools']['fdldf']
    challenge('missing lockbox','fdldf',lambda:state.compare(candidate['observed'],wrong['observed']))
    wrong = deepcopy(accepted)
    wrong['observed']['entries'][0]['payload']['value'] += 1
    challenge('changed surviving coin','typed UTXOs',lambda:state.compare(candidate['observed'],wrong['observed']))
    wrong = deepcopy(accepted)
    wrong['observed']['history']['peaks'][0]['entry'] = '00'
    challenge('substituted history frontier','history peaks',lambda:state.compare(candidate['observed'],wrong['observed']))
    frame = t.frame(root,lane,t.A)
    def positive(receipt):
        compare.transition(frame,previous['observed'],candidate,receipt,True)
    positive(accepted)
    wrong = deepcopy(accepted)
    wrong['receivedAt'] += 1
    challenge('changed verification time','uncommitted production response',lambda:positive(wrong))
    wrong = deepcopy(accepted)
    wrong['events'].remove('equihash')
    challenge('positive without verification','production stage: equihash',lambda:positive(wrong))
    wrong = deepcopy(accepted)
    wrong['identity']['transactions'][0]['auth'] = '00'*32
    challenge('same txid changed authorization','reference ordered transaction',lambda:positive(wrong))
    wrong = deepcopy(accepted)
    wrong['events'].pop()
    challenge('forged commit success','production stage: committed',lambda:positive(wrong))
    alternate = load(right / 'competing-00-h600-competing.json')
    challenge('other accepted block','reference ordered transaction',lambda:positive(alternate))
    wrong = deepcopy(accepted)
    wrong['observed'] = boot['observed']
    challenge('success without installation','height',lambda:state.compare(candidate['observed'],wrong['observed']))
    median = t.extras.MEDIAN
    bad = load(right / (keys[median]+'.json'))
    later = t.frame(root,lane,median)
    wrong = dict(bad,stage='codec',error='non-canonical CompactSize')
    challenge('early refusal credited to context','reference attribution',lambda:compare.refusal(median,later,boot['observed'],wrong))
    wrong = dict(bad,observed=accepted['observed'])
    challenge('publication on refusal','reference nonpublication',lambda:compare.refusal(median,later,boot['observed'],wrong))
    future = load(right / (keys[t.CLOCK]+'.json'))
    wrong = dict(future,status='rejected')
    challenge('local deferral made permanent','reference attribution',lambda:compare.refusal(t.CLOCK,t.frame(root,lane,t.CLOCK),boot['observed'],wrong))
    b = load(left/'expired-09-h601.json')
    warm = load(right/'expired-09-h601.json')
    rejected = load(right/'expired-08-h601-bad-legacy-auth.json')
    def warm_check(receipt, source=rejected):
        return compare.transition(t.frame(root,lane,t.B),candidate['observed'],b,receipt,True,[source])
    hits = warm_check(warm)['consumed']
    require(any(x.get('previousStatus')=='rejected' and x['site'][1]=='Legacy' for x in hits),
            'missing healthy rejected-sibling cache reuse')
    def without_callback(x):
        x['operations'] = [e for e in x['operations'] if e['event']!='legacy']
    for name,kind,reason in (
            ('removed current legacy message','removed','missing, unsuccessful'),
            ('foreign transaction','transaction','foreign operation owner'),
            ('different nonzero input','index','missing or surplus'),
            ('stale request callback','request','foreign operation owner'),
            ('wrong previous output context','context','missing, unsuccessful'),
            ('repeated successful input','duplicate','duplicate or surplus'),
            ('failed signature donated to sibling','failed','cache hit without successful')):
        mutant = deepcopy(warm)
        op = next(e for e in mutant['operations'] if e['event']=='legacy')
        if kind=='removed':
            without_callback(mutant)
        elif kind=='duplicate':
            mutant['operations'].append(next(e for e in mutant['operations'] if e.get('result')=='hit' and e['pool']=='Legacy'))
        elif kind=='failed':
            mutant['operations'] = [e for e in mutant['operations'] if e['occurrence']!=1]
            mutant['operations'].append({**op,'event':'cache','result':'hit'})
            del mutant['operations'][-1]['message']
        else:
            field,value = {'transaction':('occurrence',2),'index':('index',1),'request':('request',rejected['requestId']),
                           'context':('context','00'*32)}[kind]
            op[field] = value
        challenge(name,reason,lambda:reseal(right,'expired-09-h601',mutant,warm_check))
    hit = next(x for x in hits if x.get('previousStatus')=='rejected' and x['site'][1]=='Legacy')
    for field,value in [('result','failed'),('context','ff'*32),('index',1)]:
        source = deepcopy(rejected)
        event = next(e for e in source['operations'] if e['occurrence']==hit['occurrence'] and
                     e['pool']=='Legacy' and e.get('result')=='verified')
        event[field] = value
        challenge('wrong insertion '+field,'cache hit without successful',
                  lambda:reseal(right,'expired-08-h601-bad-legacy-auth',source,lambda r:warm_check(warm,r)))
    fresh = next(x for x in t.LANES if x.name == 'modern-spends')
    keys = {c:k for k,c in fresh.sequence()}
    before = load(left / (keys[t.B]+'.json'))['observed']
    pq = load(left / (keys[t.C]+'.json'))
    r = load(right / (keys[t.C]+'.json'))
    def check(receipt):
        compare.transition(t.frame(root,fresh,t.C),before,pq,receipt,True)
    check(r)
    wrong = deepcopy(r)
    wrong['events'].remove(next(e for e in wrong['events'] if e.startswith('spent ')))
    challenge('missing consumed spent','consumption missing',lambda:check(wrong))
    for label,field,value in [('callback omitted',None,None),('unsuccessful callback','accepted',False),
                              ('wrong key','key','00'*32),('wrong signature','signature','11'*32),
                              ('wrong signing context','signing','00'),('wrong message','message','00'*32)]:
        wrong = deepcopy(r)
        event = next(e for e in wrong['operations'] if e['event']=='bonsai')
        if field:
            event[field] = value
        else:
            wrong['operations'].remove(event)
        challenge(label,'missing, unsuccessful',lambda:reseal(right,keys[t.C],wrong,check))
    wrong = deepcopy(r)
    for event in wrong['operations']:
        if event['pool']=='Ironwood':
            event['pool']='Orchard'
    challenge('Ironwood dispatch credited to Orchard','missing or surplus operation site',
              lambda:reseal(right,keys[t.C],wrong,check))
    wrong = deepcopy(r)
    first,second = [e for e in wrong['operations'] if e.get('role')=='actionSignature']
    first['message'],second['message'] = second['message'],first['message']
    challenge('action messages exchanged','missing, unsuccessful',lambda:reseal(right,keys[t.C],wrong,check))
    wrong = deepcopy(r)
    for e in wrong['operations']:
        e['occurrence'] = 1-e['occurrence']
        e['txid'] = wrong['identity']['transactions'][e['occurrence']]['txid']
    challenge('swapped whole transaction receipts','missing or surplus operation site',
              lambda:reseal(right,keys[t.C],wrong,check))
    unknown = t.additional.anchor.NAME
    key = 'a500-00-'+unknown
    bad = load(right/(key+'.json'))
    wrong = dict(bad,stage='transaction',error='Halo2VerificationFailed')
    a500 = next(x for x in t.ALL if x.name=='a500')
    ref = load(right/'a500-boot.json')['observed']
    challenge('proof failure substituted for unknown anchor','reference attribution',
              lambda:reseal(right,key,wrong,lambda x:compare.refusal(unknown,t.frame(root,a500,unknown),ref,x)))
    packet, = reader.pq_packets(pq['attempts'][0],t.frame(root,fresh,t.C),programs)
    wrong = deepcopy(packet)
    wrong['request']['binding']['coin']['value'] = '0'
    native = left/(fresh.name+'.stderr')
    reader.check_pq(fresh,native,[packet])
    challenge('foreign native PQ coin','native PQ exchange',lambda:reader.check_pq(fresh,native,[wrong]))
    wrong = deepcopy(r)
    wrong['observed']['nullifiers'][3].pop()
    challenge('missing installed nullifier','ironwood nullifier keys',
              lambda:state.compare(pq['observed'],wrong['observed']))
    live = next(l for l in t.LANES if l.name == 'funded')
    labels = {c:k for k,c in live.sequence()}
    receipt = load(left/(labels[t.L2]+'.json'))
    raw = bytes.fromhex(t.frame(root,live,t.L2)['sourceHex'])
    factory = load(root/'LiveFixtures/v6/receipts.json')
    altered = deepcopy(receipt['attempts'][0])
    altered['recovery'][0]['request']['rawSha256'] = '00'*32
    challenge('wrong recovery input','unassociated block recovery',
              lambda:reader.economics.verify_authorization(t.L2,altered,raw,factory))
    wrong = load(right/(labels[t.L2]+'.json'))
    wrong['observed']['pools']['fdldf'] = 0
    challenge('lost funded lockbox','FDLDF lockbox',lambda:state.compare(receipt['observed'],wrong['observed']))
    fork = load(right/'fork-00-a600-original.json')['observed']
    lighter = load(right/'funded-02-live-h601.json')['observed']
    path = root/'Proofs/Selector'
    with (path/'replies.jsonl').open('rb') as replies:
        published = next(reader.economics.loads(line) for row,line in zip(load(path/'receipt.json')['rows'],replies)
                         if row[0]=='cross-activation')
    predecessor = load(root/'Campaign/funded-02-live-h601.json')['observed']
    challenge('selector substituted longer branch','selector publication vs installed branch',
              lambda:reader.selector.publication(published,published['state'],lighter,set(),None))
    challenge('selector retained predecessor on success','selector vs independent publication',
              lambda:reader.selector.publication(published,predecessor,fork,set(),None))
    return seen
