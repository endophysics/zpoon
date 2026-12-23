"""Read-only associations for the funded-from-genesis controller, not an acceptance implementation."""
from pathlib import Path

from nu8_economics_reconsume import BRANCH, PROFILES, digest, edge, framing, ledger, loads, recovery, require, resolution, wire


INVENTORY = Path(__file__).with_name('nu8_economics_live_inventory.json')
PROFILE = PROFILES['history']
# Independent values fixed before the campaign. Ordinary fee, removal, Ironwood
# deposit, miner entitlement (including notes), installed reserve and formats.
A,B,C,D = PRIMARY = tuple('live-h%d'%h for h in range(600,604))
X,Y = 'live-competing-h600','live-competing-h601'
CLAIM, BINDING, NOTE = 'live-h601-wrong-claim','live-h602-bad-binding','live-h602-invalid-note'
PLANS = {A:(0,0,0,83333349,23651,[7]), B:(7,0,0,83333352,23636,[5,7]),
         C:(13,2,5,83333355,23626,[6,7]), D:(0,0,0,83333349,23607,[7]),
         X:(7,0,0,83333352,23655,[5,7]), Y:(0,0,0,83333349,23636,[7])}
FAILURES = {CLAIM:(B,'legacyClaim'),BINDING:(C,'shielded authorization'),NOTE:(C,'invalid-note')}
ORIGIN = 'live-h599'
PARENTS = {A:ORIGIN,B:A,C:B,D:C,X:ORIGIN,Y:X,CLAIM:A,BINDING:B,NOTE:B}
FULL = ['admitted','prepared','planned','collected','authorized','built','constructed']
SESSIONS = {
    ORIGIN: [(A,0,[A]),(CLAIM,0,[CLAIM]),(B,0,[B]),(BINDING,0,[BINDING]),
             ('live-retry-h602',0,[C]),('live-detach-h602',1,[]),(NOTE,0,[NOTE]),(C,0,[C]),(D,0,[D]),
             ('live-detach',3,[]),('live-reapply',0,[B,C,D]),('live-rollback',4,[]),(X,0,[X]),(Y,0,[Y]),
             ('live-restore',2,list(PRIMARY))],
    'live-cold-h599': [('live-cold-h%d'%h,0,[n]) for h,n in enumerate(PRIMARY,600)] +
                      [('live-cold-competitor',4,[X,Y]),('live-cold-primary',2,list(PRIMARY))]}


def expected(name, parent):
    if name in (CLAIM,NOTE):
        return {'status':'rejected','reason':FAILURES[name][1]}
    # Binding corruption is deliberately not a monetary fault.
    fees, removal, notes, claim, child, _ = PLANS[C if name == BINDING else name]
    _, balances, reserve = ledger(parent)
    additional = (reserve * (6931680000//864) + 9999999999)//10000000000
    total = 104166666 + additional
    deferred,future = total*12//100,total*8//100
    mandatory = fees*6//10
    require((additional,deferred,future) == (19,12500002,8333334) and
            claim == total-deferred-future+fees-mandatory and child == reserve-additional+mandatory+removal,
            name+': wrong independent funding recurrence')
    balances[0] += claim - notes - fees - removal
    balances[4] += notes
    balances[5] += deferred
    balances[6] += future
    return dict(status='ok',scheduled=104166666,additional=additional,deferred=deferred,fdldf=future,
                fees=fees,mandatory=mandatory,voluntary=removal,balances=balances,reserve=child,
                recovered=[0,5] if notes else [])


def prefix(read, advances):
    state = read('LivePrefix/h599')['state']
    streams = state['profile']['consensus']['subsidy']['fundingStreams']
    direct, deferred_stream = [s for s in streams if s['endHeight'] == 636]
    recipient = bytes.fromhex('76a914'+'7b'*20+'88ac')
    require([(s['id'],s['startHeight'],s['numerator'],s['denominator']) for s in (direct,deferred_stream)] ==
            [(2,296,8,100),(3,296,12,100)] and len(direct['recipients']) == 40 and
            direct['recipients'][32:] == [direct['recipients'][32]]*8 and
            direct['recipients'][32]['scriptPubKey'] == recipient.hex(), 'foreign funded-history stream extension')
    require(len(advances) == 599, 'incomplete funded history inputs')
    before = read('h505')['state']['snapshot'][0]['state']
    require((before['height'],before['nsmValueBalance'],before['deferredValueBalance']) ==
            (505,25582,7225000034) and before['profileSha256'] == PROFILE, 'foreign historical seed observation')
    reserve, deferred, tip = 25582,7225000034,before['tip']
    for h, row in zip(range(506,600),read('prehistory'),strict=True):
        raw = bytes.fromhex(row['raw'])
        require(raw[4:36].hex() == wire(tip) and raw[140:143] == b'\xfd\x40\x05', 'prehistory predecessor mismatch')
        tip = wire(digest(bytes.fromhex(digest(raw[:1487]))))
        extra = (reserve*(6931680000//864)+9999999999)//10000000000
        reserve -= extra
        total = 104166666+extra
        credit, payment = total*12//100,total*8//100
        deferred += credit
        outputs = (b'\x02'+(total-credit-payment).to_bytes(8,'little')+b'\x01\x51'+
                   payment.to_bytes(8,'little')+b'\x19'+recipient)
        advance = loads(advances[h-1])
        require(advance['generation'] == h-1 and advance['blocks'][0]['request']['sourceHex'] == row['raw'] and
                raw[1487:1492] == bytes.fromhex('0106000080') and raw[1554:] == outputs+bytes(4),
                'historical fee-free miner or direct recipient mismatch at '+str(h))
        require((row['height'],row['tip'],row['reserve'],row['deferred']) == (h,tip,reserve,deferred),
                'historical fee-free recurrence mismatch at '+str(h))
    final = state['snapshot'][0]['state']
    require((final['tip'],final['nsmValueBalance'],final['deferredValueBalance']) == (tip,23670,8400000222)
            and state['profile']['profileSha256'] == PROFILE and state['profile']['consensus']['activations']['nu8'] == 600,
            'wrong live historical deployment or activation balance')
    return state


def verify_authorization(name, attempt, block, factory):
    row, = attempt['shielded']
    req, resp = row['request'],row['response']
    bad = name == BINDING
    tag = 'invalid-note' if name == NOTE else 'valid'
    fixture = factory['cases'][tag]
    tx = block[1488:10709]
    q = req['scope']
    require(q['source'] == tx.hex() and q['ordinal'] == 0 and q['previous'] == [] and q['job'] == attempt['generation']
            and (q['start'],q['stop']) == (1488,10709) and q['cut'] == attempt['resolution']['parent']['context']
            and q['fingerprint'] == wire(digest(block)) and q['header'] == wire(attempt['scope']['block'])
            and req == resp['request'], name+': wrong V6 native ownership, occurrence or echoed request')
    verify, decrypt = fixture['calls'][2:]
    bundle = req['bundle']
    proof = bytes.fromhex(bundle['proof'])
    require(req['pool'] == 'ironwood' and req['revision'] == 'PostNu6_3' and tx[80] == 2 and
            tx[81:1721].hex() == ''.join(decrypt['request']['actions']) and tx[1721] == bundle['flags'] == 6 and
            int.from_bytes(tx[1722:1730],'little',signed=True) == bundle['balance'] == -5 and
            tx[1730:1762].hex() == bundle['anchor'] and tx[1762] == 253 and
            int.from_bytes(tx[1763:1765],'little') == len(proof) and tx[1765:-192] == proof,
            name+': proof, Actions or Ironwood balance do not belong to coinbase')
    for i, action in enumerate(bundle['actions']):
        require(tx[81+i*820:241+i*820].hex() == ''.join(action[k] for k in ('cv','nf','rk','cmx','epk')),
                name+': Action key or commitment changed')
    message = fixture['signatureDigest']
    signatures = [a['auth'] for a in bundle['actions']]+[bundle['binding']]
    require(message == fixture['txid'] == attempt['resolution']['rows'][0]['txid'] and
            all(sig['message'] == message for sig in signatures) and
            tx[-192:].hex() == ''.join(sig['signature'] for sig in signatures), name+': wrong V6 messages or signatures')
    calls = resp['calls']
    require([c['role'] for c in calls] == ['aggregateProof','actionSignature','actionSignature','binding'] and
            [c['accepted'] for c in calls] == [True,True,True,not bad] and
            [c['args']['message'] for c in calls[1:]] == [message]*3 and
            [c['args']['signature'] for c in calls[1:]] == [sig['signature'] for sig in signatures] and
            calls[0]['args']['proof'] == bundle['proof'] and calls[-1]['args']['key'] == resp['derived'],
            name+': wrong native proof or authorization outcomes')
    if not bad:
        require(digest(tx) == fixture['sha256'] == decrypt['request']['rawSha256'] and
                verify['request']['bundle'] == bundle and dict(resp,request=verify['request']) == verify['response'],
                name+': different original authorized fixture or verification calls')
    ex, = attempt['recovery']
    require(ex['request'] == dict(decrypt['request'],rawSha256=digest(block)) and ex['exit'] == 0,
            name+': unassociated block recovery')
    if name == NOTE:
        require(ex['response'] == dict(decrypt['response'],request=ex['request']) and
                ex['response']['code'] == 'invalid-note' and ex['response']['ok'] is False,
                'missing valid-authorization invalid-note distinction')
    else:
        require(recovery([ex],block,1569,10709) == [0,5], name+': wrong recovered V6 values')


def campaign(read, historical, factory, suffix, comparisons):
    # Compare every switch to its canonical single-block observation. In
    # particular the healthy H602 retry precedes the named H602 publication.
    states = {n:read('Campaign/'+n)['observed'] for n in (ORIGIN,*PLANS)}
    require(states[ORIGIN]['historical'] == historical and states[ORIGIN]['fdldf'] == 0,
            'controller did not start at the funded historical cut')
    blocks = {n:read('Campaign/'+n+'.request')['blocks'][0] for n in PARENTS}
    raw = {n:bytes.fromhex(block['sourceHex']) for n,block in blocks.items()}
    sessions = set()
    for origin,steps in SESSIONS.items():
        prev = read('Campaign/'+origin)
        session = prev['session']
        require(session not in sessions and prev['basis'] == 'funded-history' and prev['status'] == 'initialized'
                and prev['generation'] == 0 and prev['issued'] == [] and prev['observed'] == states[ORIGIN],
                origin+': wrong initial controller')
        sessions.add(session)
        path, issued = [ORIGIN],[]
        for name,drop,attach in steps:
            request = read('Campaign/'+name+'.request')
            result = read('Campaign/'+name)
            g = prev['generation']
            reason = FAILURES[name][1] if name in FAILURES else ''
            require(request == dict(op='switch',generation=g,session=session,detach=issued[:drop],
                                    blocks=[blocks[n] for n in attach]), name+': wrong source or rollback command')
            require(result['basis'] == 'funded-history' and result['session'] == session and
                    result['generation'] == g+max(1,len(attach)) and result['reason'] == reason and
                    result['status'] == ('rejected' if reason else 'ok') and result['announced'] is None and
                    result['progress'] == (0 if reason else len(attach)), name+': wrong result or generation')
            lineage = path[:len(path)-drop]
            for i,(n,attempt) in enumerate(zip(attach,result['attempts'],strict=True)):
                require(lineage[-1] == PARENTS[n] and attempt['parent'] == ledger(states[lineage[-1]])[0]['tip'] and
                        attempt['generation'] == g+i and attempt['profile'] == PROFILE and
                        attempt['receivedAt'] == blocks[n]['receivedAt'] and attempt['height'] == 599+len(lineage) and
                        attempt['status'] == result['status'] and attempt.get('reason','') == reason,
                        name+': attempt does not own original cut')
                if n == CLAIM:
                    require(attempt['stages'] == FULL[:1] and attempt['earlySource'] == digest(raw[n]),
                            'incorrect claim failure stage or source')
                else:
                    require(attempt['stages'] == (FULL[:4] if n == BINDING else FULL[:3] if n == NOTE else FULL)
                            and attempt['scope'] == dict(session=session,generation=g+i,block=suffix[n]['headerHash'],
                                                         fingerprint=digest(raw[n])),name+': attempt stage or job mismatch')
                    if n in PLANS and name != n:
                        pair = comparisons[n]
                        resolution(name,pair['input']['request'],dict(session=session,generation=g+i),
                                   dict(attempts=[attempt],observed=states[n]),pair['expectation'],
                                   ledger(states[n])[0],raw[n],pair['spans'])
                    if n in (C,BINDING,NOTE):
                        verify_authorization(n,attempt,raw[n],factory)
                        require(attempt['recovery'] == comparisons[n]['observation']['exchanges'],
                                name+': controller and economic recovery disagree')
                lineage.append(n)
            if not reason:
                path = lineage
                issued = list(reversed(range(g,g+len(attach))))+issued[drop:]
            require(result['issued'] == issued and result['height'] == 598+len(path) and
                    result['phase'] == ('historical' if len(path)==1 else 'modern') and
                    result['observed'] == states[path[-1]], name+': partial publication or wrong replay state')
            prev = result
    for n,parent in PARENTS.items():
        pair = comparisons[n]
        q = pair['input']['request']
        spans = pair['spans']
        spec = suffix[n]
        require(q['profile'] == 'history' and q['sourceHex'] == raw[n].hex() and spec['sha256'] == digest(raw[n])
                and spec['receivedAt'] == blocks[n]['receivedAt'] and framing(n,raw[n],spans) == spec['headerHash']
                and [v for v,_ in spans] == PLANS[FAILURES[n][0] if n in FAILURES else n][-1]
                and [digest(raw[n][a:b]) for a,(_,b) in zip([1488]+[end for _,end in spans[:-1]],spans)] == spec['transactions'],
                n+': original frame or transaction hashes differ')
        want = expected(n,states[parent])
        obs = pair['observation']
        require(obs['pure'] == obs['staged'] == pair['expectation'] == want and
                obs['id'] == q['id'] == pair['input']['id'] == 'joined-'+n,n+': independent economic comparison failed')
        if n in PLANS:
            edge(n,states[parent],read('Campaign/'+n+'.request'),read('Campaign/'+n),pair,spans)
        else:
            s,balances,reserve = ledger(states[parent])
            original = comparisons[FAILURES[n][0]]['input']['request']
            require(q['balances'] == balances and q['reserve'] == reserve and q['parentTip'] == wire(s['tip']) and
                    q['entries'] == original['entries'] and q['parentRoot'] == original['parentRoot'] and
                    q['job'] == read('Campaign/'+n)['generation'] and q['height'] == s['height']+1,
                    n+': failed comparison used a different parent')
    # Only the payout or signature differs in the transactional payload. The
    # mined header and its commitments necessarily differ as well.
    pos = 1488+67
    require(int.from_bytes(raw[B][pos:pos+8],'little') == 83333352 and
            raw[CLAIM][1488:] == raw[B][1488:pos]+(83333351).to_bytes(8,'little')+raw[B][pos+8:],
            'wrong-claim control is not a one-unit V5 deficit')
    bad = bytearray(raw[C][1488:]); bad[9221-32] ^= 1
    require(raw[BINDING][1488:] == bad and raw[NOTE][10709:] == raw[C][10709:] and
            int.from_bytes(raw[C][1555:1563],'little') == 83333350, 'wrong V6 control or payout')
    return {'sessions':list(SESSIONS),'switches':sum(map(len,SESSIONS.values())),
            'formats':{n:[v for v,_ in p['spans']] for n,p in comparisons.items()},
            'published':list(PLANS),'refused':{n:r for n,(_,r) in FAILURES.items()},'recovery':[0,5]}


def verify_live(files, native, *, anchored=True):
    def data(name):
        return files['evidence/live/'+name]
    def read(name):
        return loads(data(name+'.json'))
    def check_file(name, value):
        require(digest(data(name)) == value,'live identity mismatch: '+name)
    if anchored:
        inventory = INVENTORY.read_bytes()
        require(files['source/current/tools/'+INVENTORY.name] == inventory, 'foreign live inventory')
        locked = loads(inventory)
        require(locked['sessions'] == {n:[label for label,_,_ in steps] for n,steps in SESSIONS.items()} and
                locked['economic'] == list(PARENTS), 'incomplete mandatory funded lanes')
        for path in locked['files']:
            require('evidence/'+path in files, 'missing required '+locked['files'][path]['class']+': '+path)
    identity = read('identity')
    require(identity['before'] == identity['after'] and identity['sessions'] ==
            [dict(origin=n,exit=0,stderrBytes=len(data('Campaign/'+n+'.stderr'))) for n in SESSIONS],
            'controller source, providers or exits changed')
    programs = identity['before']['programs']
    require(set(programs) == {'worker','sha','blake','native','pq','shielded'} and
            programs['worker']['name'] == 'nu8_acceptance' and all(p['excluded'] and p['bytes'] > 0 and
            len(p['sha256']) == 64 for p in programs.values()) and
            programs['shielded']['sha256'] == native['production'], 'wrong controller program inventory')
    sources = identity['before']['sources']
    shared = loads(files['evidence/lean.json'])['sourceSha256']
    for path, value in sources.items():
        overlay = 'evidence/live/overlay/'+path
        content = files[overlay] if overlay in files else files['source/current/'+path]
        require(digest(content) == value, 'effective live source mismatch: '+path)
        module = path.removeprefix('lean/').removesuffix('.lean').replace('/','.')
        if module in shared and module.startswith(('Zcash.Experimental.NU8.Economics.',
                                                   'Zcash.Experimental.NU8.Fees.', 'Zcash.Experimental.NU8.Coins.')):
            require(value == shared[module], 'different economic source in controller: '+path)
    for origin,steps in SESSIONS.items():
        pq = [loads(line) for line in data('Campaign/'+origin+'.stderr').splitlines()]
        attempts = [a for name,_,_ in steps for a in read('Campaign/'+name)['attempts']
                    if a.get('transparent',{}).get('pq')]
        for row,a in zip(pq,attempts,strict=True):
            binding = row['request']['binding']
            observation, = a['transparent']['pq']
            require(row['accepted'] is True and binding['id'] == a['resolution']['id'] and
                    binding['job'] == str(a['generation']) and binding['cut'] == a['resolution']['parent']['context']
                    and binding['binarySha256'] == programs['pq']['sha256'] and
                    binding['lockSha256'] == sources['crates/bonsai-native/Cargo.lock'] and
                    binding['occurrence'] == observation['occurrence'] == 1 and
                    binding['body'] == observation['body'] and binding['coin'] == a['resolution']['rows'][1]['spent'][0],
                    'PQ execution or outpoint association mismatch')
    modules = read('integration/inventory')
    for module, row in modules.items():
        prefix = 'lean/ethlib/' if module.startswith('EthLib.') else 'lean/'
        require(row['source'] == sources[prefix+module.replace('.','/')+'.lean'] and
                set(row['artifacts']) == {'.ir','.ir.sig','.olean','.olean.server','.olean.private'} and
                all(len(v)==64 for v in row['artifacts'].values()), 'incomplete live module: '+module)
    log = data('integration/KernelAudit.log').decode()
    for symbol in ('Economics.staged','Economics.finish','Fees.blockDeltas','Fees.settleBy','Acceptance.child'):
        require('PATH main -> Zcash.Experimental.NU8.'+symbol in log, 'missing runtime audit: '+symbol)
    for symbol in ('Acceptance.Execution.sound','Acceptance.child_writes','Acceptance.Source.conservation',
                   'Acceptance.Chain.money','Acceptance.accept_history','Acceptance.failure_retains',
                   'Economics.History.conservation','Economics.History.supply'):
        require('AXIOMS Zcash.Experimental.NU8.'+symbol+' standard allowlist only' in log,'missing proof audit: '+symbol)
    info = read('suffix')
    require(info['profile'] == PROFILE == sources['fixtures/nu8-acceptance/configured-regtest-nu8-history.json']
            and info['origin'] == 'configured-funding-from-genesis' and info['cases'].keys() == PARENTS.keys(),
            'incomplete live suffix or foreign deployment')
    check_file('h505.json','482d187cc08e6b68556f57e909838e2a6263b83a9777959f56fbb1eee19705f1')
    check_file('factory.json',info['v6Receipts'])
    tree = read('ironwood')
    require(tree['originalSha256'] == info['ironwood'], 'wrong retained Ironwood tree input')
    for n,r in zip(PRIMARY[:3],tree['blocks'],strict=True):
        state = ledger(read('Campaign/'+n)['observed'])[0]
        require(r['file'] == n+'.raw' and r['sha256'] == info['cases'][n]['sha256'] and
                r['headerHash'] == state['tip'] and r['displayRoot'] == state['ironwoodRoot'] == wire(r['child']['root']),
                'Ironwood root differs from controller installation: '+n)
    for name in ('initialize.jsonl','advance.jsonl','h599.json'):
        check_file('LivePrefix/'+name,info['prefix'][name])
    original, regenerated = read('factory'),read('factory-rerun')
    require(tree['blocks'][-1]['commitmentsWire'] == original['cases']['valid']['noteCommitments'],
            'different commitments in authorized V6 coinbase and installed history')
    require((original['height'],original['payout'],original['branch']) == (602,83333355,BRANCH) and
            dict(original,factorySha256=native['fixture-factory']) == regenerated and
            all(digest(files['source/current/'+path])==v for path,v in original['sources'].items()),
            'different fixture-generation source or fresh verification')
    economics = read('economics')
    require(economics['cases'].keys() == PARENTS.keys() and
            {r['name']:r['sha256'] for r in economics['native']} == native,'incomplete live economics or probe drift')
    history = prefix(read,data('LivePrefix/advance.jsonl').splitlines())
    result = campaign(read,history,original,info['cases'],economics['cases'])
    if anchored:
        for path, row in locked['files'].items():
            require(digest(files['evidence/'+path]) == row['sha256'],row['class']+' record changed: '+path)
    return dict(result,worker=programs['worker']['sha256'],integratedModules=len(modules),
                basis='funded-history',scope='Retained executions and source identities, not a fresh native or Lean check.')


def challenges(encode):
    def modify(name, f):
        def apply(files):
            path = 'evidence/live/'+name+'.json'
            obj = loads(files[path])
            f(obj)
            files[path] = encode(obj)
        return apply
    return [
        ('missing-v5-retry',lambda f:f.pop('evidence/live/Campaign/live-h601.json')),
        ('changed-v6-message',modify('Campaign/live-h602',lambda x:
            x['attempts'][0]['shielded'][0]['request']['bundle']['binding'].update(message='00'*32))),
        ('v6-invalid-note-publication',modify('Campaign/live-h602-invalid-note',lambda x:x['observed'].update(fdldf=0))),
        ('v5-failed-claim-published',modify('Campaign/live-h601-wrong-claim',lambda x:x['observed'].update(fdldf=0))),
        ('swapped-v6-outcomes',modify('Campaign/live-h602-bad-binding',lambda x:
            x['attempts'][0]['shielded'][0]['response']['calls'][-1].update(accepted=True))),
        ('missing-combined-history',lambda f:f.pop('evidence/live/integration/KernelAudit.log')),
        ('missing-semantic-mutant',lambda f:f.pop('evidence/paired/mutant-execution.json'))]
